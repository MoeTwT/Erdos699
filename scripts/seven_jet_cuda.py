"""Check all Taylor zeros and strict coefficient signs on an NVIDIA GPU."""

import ctypes as c
import os
import struct
import time
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
p = c.c_void_p
ref = c.byref
u32 = c.c_uint


def compile_cuda(deg, width, order, offset, shifts):
    local = HERE.parent / ".lake/nvrtc/nvidia/cuda_nvrtc/lib/libnvrtc.so.12"
    nv = c.CDLL(
        os.environ.get("NVRTC_LIB", str(local) if local.is_file() else "libnvrtc.so.12")
    )
    code = (HERE / "seven_jet.cu").read_bytes()
    prog = p()

    def call(name, *args):
        ret = getattr(nv, "nvrtc" + name)(*args)
        if ret:
            if prog.value:
                n = c.c_size_t()
                nv.nvrtcGetProgramLogSize(prog, ref(n))
                msg = c.create_string_buffer(n.value)
                nv.nvrtcGetProgramLog(prog, msg)
                raise RuntimeError(name, ret, msg.value.decode())
            raise RuntimeError(name, ret)

    call("CreateProgram", ref(prog), code, b"seven_jet.cu", 0, None, None)
    try:
        flags = [
            "--gpu-architecture=compute_80",
            f"-DD={deg}",
            f"-DN={deg + 1}",
            f"-DL={width}",
            f"-DM={order}",
            f"-DOFFSET={offset}",
            f"-DSHIFTS={shifts}",
        ]
        call(
            "CompileProgram",
            prog,
            len(flags),
            (c.c_char_p * len(flags))(*(s.encode() for s in flags)),
        )
        size = c.c_size_t()
        call("GetPTXSize", prog, ref(size))
        buf = c.create_string_buffer(size.value)
        call("GetPTX", prog, buf)
        return buf.raw
    finally:
        call("DestroyProgram", ref(prog))


def moduli(bound):
    # Primality is unnecessary. Divisibility by all pairwise coprime
    # moduli gives divisibility by their product, larger than the bound.
    product = 1
    mods = []
    v = 2**27 - 1
    while product <= bound or not mods or len(mods) % 256:
        if v <= 2**26:
            raise OverflowError("Out of coprime moduli")
        if gcd(product, v) == 1:
            product *= v
            mods.append(v)
        v -= 2
    return [struct.pack("<256I", *mods[i : i + 256]) for i in range(0, len(mods), 256)]


def dense(table, m, axis):
    """One polynomial, positive at every monomial of total degree at most d."""
    P = {(i, j): w for i, row in enumerate(table) for j, w in enumerate(row)}
    check([P], len(table) - 1, m, axis, [(0, 0, 1)], [], 0)


def sparse(terms, d, m, axis, diag, conic, skew):
    """Nonnegative sparse polynomial, already checked for a positive constant."""
    P = {}
    for i, j, w in terms:
        P[i, j] = P.get((i, j), 0) + w
    check([P], d, m, axis, [], [], 0, diag, conic, skew)


def check(polys, d, m, axis, u, v, extra, diag=0, conic=0, skew=True):
    t0 = time.monotonic()
    n = d + 1
    if not (0 <= d <= 320 and 1 <= len(polys) <= 2 and len(axis) == len(m) in (7, 9, 14)):
        raise ValueError("Unsupported input shape")
    # The first variable is always x - 8. In the skew coordinates the
    # second variable ranges from -(column - 1) through column - 1.
    column = len(m)
    offset = max(8, column - 1)
    shifts = offset + column
    count = len(polys)
    indices = []
    for s in range(column):
        for t in range(column - s):
            fixed = (
                axis[s]
                + axis[t]
                + diag * (s == t)
                + conic * (s * s + t * t + 2 == 3 * (s + t))
            )
            if m[s + t] > fixed:
                indices.append((s, t, m[s + t] - fixed))
    k = max(r for s, t, r in indices)
    if k > n:
        raise ValueError("Jet order exceeds degree")
    height = max(sum(abs(x) for x in A.values()) for A in polys)
    mods = moduli(height * (offset + 1) ** d)
    width = (height.bit_length() + 32) // 32
    terms = [(which, i, j, w) for which, T in enumerate((u, v)) for i, j, w in T]
    if not (
        0 <= extra <= 8
        and (count == 2 or not v)
        and (count == 1 or terms)
        and sum(abs(w) for _, _, _, w in terms) < 2**29
        and all(i >= 0 and j >= 0 and i + j <= extra for _, i, j, w in terms)
    ):
        raise ValueError("Combination overflow")
    coeff = bytearray(count * n * n * width * 4)
    for l, A in enumerate(polys):
        for (i, j), z in A.items():
            if i < 0 or j < 0 or i + j > d:
                raise ValueError("Degree overflow")
            a = ((l * n + i) * n + j) * width * 4
            coeff[a : a + width * 4] = z.to_bytes(width * 4, "little", signed=True)
    data = (c.c_char * len(coeff)).from_buffer(coeff)
    termbytes = b"".join(struct.pack("<4i", *t) for t in terms)
    ptx = compile_cuda(d, width, k, offset, shifts)
    lib = c.CDLL("libcuda.so.1")

    def call(name, *args):
        rc = getattr(lib, "cu" + name)(*args)
        if rc:
            raise RuntimeError(name, rc)

    call("Init", 0)
    ctx = p()
    call("DevicePrimaryCtxRetain", ref(ctx), 0)
    module = p()
    allocations = []

    def alloc(size, src=None):
        z = p()
        call("MemAlloc_v2", ref(z), c.c_size_t(size))
        allocations.append(z)
        if src is not None:
            call("MemcpyHtoD_v2", z, src, c.c_size_t(size))
        return z

    funcs = {}

    def run(name, blocks, *args):
        if name not in funcs:
            funcs[name] = p()
            call("ModuleGetFunction", ref(funcs[name]), module, name.encode())
        params = (p * len(args))(*[c.addressof(a) for a in args])
        call(
            "LaunchKernel", funcs[name], blocks, 1, 1, 256, 1, 1, 0, None, params, None
        )

    try:
        call("CtxSetCurrent", ctx)
        call("ModuleLoadData", ref(module), ptx)
        z = alloc(4, bytes(4))
        mod = alloc(256 * 4)
        inp = alloc(len(data), data)
        pas = alloc(n * k * 1024)
        powers = alloc(shifts * n * 1024)
        mat = alloc(shifts * n * k * 1024)
        tmp = alloc(count * n * k * 1024)
        out = alloc(count * n * n * 1024)
        size = n + extra
        if terms:
            weights = alloc(len(termbytes), termbytes)
            run(
                "positive",
                (size * size + 255) // 256,
                z,
                inp,
                weights,
                u32(len(terms)),
                u32(size),
            )
        # All launches use the default stream. The error word accumulates
        # across batches while the large work arrays are reused.
        for batch in mods:
            call("MemcpyHtoD_v2", mod, batch, len(batch))
            run("pascal", shifts + 1, pas, powers, mod)
            run("makeShift", shifts * n * k, mat, pas, powers, mod)
            run("residues", count * n * n, out, inp, mod)
            for s, t, r in indices:
                run(
                    "shiftY",
                    count * n * r,
                    tmp,
                    out,
                    mat,
                    mod,
                    u32(offset + (t - s if skew else t - 8)),
                    u32(r),
                )
                run(
                    "checkX",
                    count * r * r,
                    z,
                    tmp,
                    mat,
                    mod,
                    u32(offset + s - 8),
                    u32(r),
                )
        bad = u32()
        call("MemcpyDtoH_v2", ref(bad), z, 4)
        if bad.value:
            raise ArithmeticError(
                "Nonzero Taylor coefficient"
                if bad.value & 1
                else "Nonpositive combination",
                bad.value,
            )
        zeros = count * sum(r * (r + 1) // 2 for s, t, r in indices)
        signs = (
            f", {size * (size + 1) // 2} strictly positive coefficients"
            if terms
            else ""
        )
        print(
            f"CUDA degree {d}, {256 * len(mods)} moduli: {zeros} zeros{signs}, {time.monotonic() - t0:.2f}s"
        )
    finally:
        for a in allocations:
            call("MemFree_v2", a)
        if module.value:
            call("ModuleUnload", module)
        call("DevicePrimaryCtxRelease_v2", 0)
