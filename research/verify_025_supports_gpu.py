"""Independent finite check for 17 marks in 5102, 2015 and 1025.

Run with Python 3.10+, the CUDA driver and NVRTC (set NVRTC_LIB if needed).
This diagnostic does not provide a Lean proof of exhaustive classification.

Use the row sizes from equality_shape, both axis bounds from short_axes,
and the nonzero Y^4 coefficient in seventeen_curve. For each of the 16
shapes, enumerate every subset on each row without symmetry reduction.
A full column rank matrix modulo a prime has a nonzero maximal minor
over Z. Recheck all other supports over Q without using any formula
for an interpolating quartic. A solution with nonzero Y^4 coefficient
exists exactly when deleting that column does not lower the rank.
Compare the resulting supports directly with the checked Lean list.
"""
import ctypes as c
import os
import re
import struct
from itertools import combinations, product
from math import gcd, prod, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
p = c.c_void_p
ref = c.byref
u32 = c.c_uint
CHUNK = 65536
POWERS = [(d-k, k) for d in range(1, 5) for k in range(d+1)]
TABLE = [[t**x * s**y for x, y in POWERS] for t in range(8) for s in range(8)]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def compile_cuda():
    local = Path.cwd() / ".lake/nvrtc/nvidia/cuda_nvrtc/lib/libnvrtc.so.12"
    nv = c.CDLL(
        os.environ.get("NVRTC_LIB", str(local) if local.is_file() else "libnvrtc.so.12")
    )
    code = (HERE / "verify_025_supports.cu").read_bytes()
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

    call("CreateProgram", ref(prog), code, b"verify_025_supports.cu", 0, None, None)
    try:
        flags = ["--gpu-architecture=compute_80"]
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


def rank(mat):
    a = [row[:] for row in mat]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, len(a)):
            if a[i][col]:
                b = [a[r][col]*x-a[i][col]*y for x, y in zip(a[i], a[r], strict=True)]
                g = gcd(*b) or 1
                a[i] = [x//g for x in b]
        r += 1
    return r


def unpack(options, idx):
    points = [(0, 0)]
    for t in range(1, 8):
        idx, rem = divmod(idx, len(options[t]))
        points.extend((t, s) for s in options[t][rem])
    require(idx == 0 and len(points) == 17, "mixed radix")
    for k in range(8):
        require(sum(s == k for t, s in points) <= 4, "first axis")
        require(sum(t-s == k for t, s in points) <= 4, "second axis")
    return points


def check():
    require(all(65521 % i for i in range(2, isqrt(65521)+1)), "prime")
    src = Path("Erdos699/EightLineCover118.lean").read_text(encoding="utf-8")
    expected = {tuple(map(int, a.split(","))) for a in
                re.findall(r"^  entry \[([0-9,]+)\] [12] \[", src, re.M)}
    require(len(expected) == 118, "Lean supports")
    ptx = compile_cuda()
    lib = c.CDLL("libcuda.so.1")

    def call(name, *args):
        rc = getattr(lib, "cu"+name)(*args)
        if rc:
            raise RuntimeError(name, rc)

    call("Init", 0)
    ctx, module, fn = p(), p(), p()
    call("DevicePrimaryCtxRetain", ref(ctx), 0)
    allocations = []

    def alloc(n):
        ptr = p()
        call("MemAlloc_v2", ref(ptr), c.c_size_t(n))
        allocations.append(ptr)
        return ptr

    def put(ptr, values):
        data = struct.pack("<%dI" % len(values), *values)
        call("MemcpyHtoD_v2", ptr, data, c.c_size_t(len(data)))

    try:
        call("CtxSetCurrent", ctx)
        call("ModuleLoadData", ref(module), ptx)
        call("ModuleGetFunction", ref(fn), module, b"filterSupports")
        table, conf, dest = alloc(64*14*4), alloc(1024*4), alloc(CHUNK)
        put(table, [z for row in TABLE for z in row])
        buf = c.create_string_buffer(CHUNK)
        seen, shapes, total, axes, survivors = set(), 0, 0, 0, 0
        for shape in product((2, 3, 4), repeat=4):
            if sum(shape) != 13:
                continue
            shapes += 1
            sizes = dict(zip((3, 4, 6, 7), shape, strict=True))
            opts = {t: list(combinations(range(t+1), sizes.get(t, 1))) for t in range(1, 8)}
            config = [0]*16
            for t, sets in opts.items():
                config[t], config[8+t] = len(sets), len(config)
                config += [sum(1 << s for s in labels) for labels in sets]
            require(len(config) <= 1024, "shape table")
            put(conf, config)
            num = prod(map(len, opts.values()))
            for start in range(0, num, CHUNK):
                size = min(CHUNK, num-start)
                args = (conf, table, dest, u32(start), u32(size))
                params = (p*len(args))(*(c.addressof(a) for a in args))
                call("MemsetD8_v2", dest, 255, c.c_size_t(size))
                call("LaunchKernel", fn, (size+127)//128, 1, 1, 128, 1, 1, 0, None, params, None)
                call("MemcpyDtoH_v2", buf, dest, c.c_size_t(size))
                data = buf.raw[:size]
                require(data.count(0)+data.count(1)+data.count(2) == size, "device coverage")
                total += size
                axes += size-data.count(0)
                pos = data.find(b"\x02")
                while pos >= 0:
                    survivors += 1
                    points = unpack(opts, start+pos)
                    matrix = [TABLE[8*t+s] for t, s in points]
                    if rank(matrix) == rank([row[:-1] for row in matrix]):
                        seen.add(tuple(10*t+s for t, s in points))
                    pos = data.find(b"\x02", pos+1)
            print("Shape", shape, "count", num, "cumulative rational survivors", len(seen), flush=True)
        print("Shapes, supports, axis passes, modular survivors, exact survivors",
              shapes, total, axes, survivors, len(seen))
        require(shapes == 16 and total == 740880*36, "support count")
        require(seen == expected, ("support mismatch", len(seen-expected), len(expected-seen)))
        print("Exactly the 118 listed supports remain.")
    finally:
        for a in allocations:
            call("MemFree_v2", a)
        if module.value:
            call("ModuleUnload", module)
        call("DevicePrimaryCtxRelease_v2", 0)


if __name__ == "__main__":
    check()
