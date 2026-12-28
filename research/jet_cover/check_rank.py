"""Check the two degree-185 interpolation tests by exact modular elimination.

Run from the repository root with Python 3, the NVIDIA driver and CUDA 12
NVRTC. Set NVRTC to the path of libnvrtc.so.12 if it is not on the library
path. GPU memory is reused between the four matrices. No Lean declaration
depends on this script or the output of this script.
"""

import argparse
import ctypes as ct
import itertools
import math
import os
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "Erdos699" / "JetWeights.lean"
PRIME, D = 65519, 186
P, U, ref = ct.c_void_p, ct.c_uint32, ct.byref


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def compile_ptx():
    nv = ct.CDLL(os.environ.get("NVRTC", "libnvrtc.so.12"))
    prog = P()
    data = (HERE / "rank.cu").read_bytes()
    require(f"constexpr U P = {PRIME};".encode() in data, "prime mismatch")
    require(f"constexpr int D = {D};".encode() in data, "degree mismatch")
    require(
        nv.nvrtcCreateProgram(ref(prog), data, b"rank.cu", 0, None, None) == 0, "NVRTC"
    )
    try:
        flags = (ct.c_char_p * 1)(b"--gpu-architecture=compute_75")
        status = nv.nvrtcCompileProgram(prog, 1, flags)
        size = ct.c_size_t()
        if status:
            nv.nvrtcGetProgramLogSize(prog, ref(size))
            buf = ct.create_string_buffer(size.value)
            nv.nvrtcGetProgramLog(prog, buf)
            raise RuntimeError(buf.value.decode())
        require(nv.nvrtcGetPTXSize(prog, ref(size)) == 0, "PTX size")
        buf = ct.create_string_buffer(size.value)
        require(nv.nvrtcGetPTX(prog, buf) == 0, "PTX")
        return buf.raw
    finally:
        nv.nvrtcDestroyProgram(ref(prog))


class Device:
    def __init__(self):
        self.driver = ct.CDLL("libcuda.so.1")
        self.context, self.module = P(), P()
        self.functions, self.buffers = {}, []
        self.call("Init", 0)
        self.call("DevicePrimaryCtxRetain", ref(self.context), 0)
        self.call("CtxSetCurrent", self.context)
        self.call("ModuleLoadData", ref(self.module), compile_ptx())

    def call(self, name, *args):
        rc = getattr(self.driver, "cu" + name)(*args)
        require(rc == 0, f"{name} returned {rc}")

    def allocate(self, n):
        buf = P()
        self.call("MemAlloc_v2", ref(buf), ct.c_size_t(4 * n))
        self.buffers.append(buf)
        return buf

    def put(self, data):
        buf = self.allocate(len(data))
        self.call(
            "MemcpyHtoD_v2", buf, (U * len(data))(*data), ct.c_size_t(4 * len(data))
        )
        return buf

    def launch(self, name, w, h, *args):
        if name not in self.functions:
            func = P()
            self.call("ModuleGetFunction", ref(func), self.module, name.encode())
            self.functions[name] = func
        values = [U(x) if isinstance(x, int) else x for x in args]
        params = (P * len(args))(*(ct.addressof(x) for x in values))
        self.call(
            "LaunchKernel",
            self.functions[name],
            w,
            h,
            1,
            256,
            1,
            1,
            0,
            None,
            params,
            None,
        )

    def clear(self):
        for buf in self.buffers:
            self.call("MemFree_v2", buf)
        self.buffers.clear()

    def close(self):
        self.clear()
        self.call("ModuleUnload", self.module)
        self.call("DevicePrimaryCtxRelease_v2", 0)


def weights(name):
    block = SOURCE.read_text().split("def residual" + name + " ", 1)[1]
    data = re.search(r"!\[([0-9,\s]+)\]", block)
    w = list(map(int, data[1].split(",")))
    require(len(w) == 36, "wrong grid size")
    return {(x, t - x): w[t * (t + 1) // 2 + x] for t in range(8) for x in range(t + 1)}


def rank(gpu, name, odd, *, duplicate_row=False):
    w = weights(name)
    require(all(w[x, y] == w[y, x] for x, y in w), "not symmetric")
    # Choose one member of each coordinate-swap orbit. Fixed orbits are even.
    mons = [(i, t - i) for t in range(D) for i in range(t + 1) if 2 * i + odd <= t]
    jets = []
    pairs = {}
    for (x, y), order in w.items():
        for a in range(order):
            for b in range(order - a):
                if x > y or (x == y and a + odd > b):
                    continue
                for u in ((x, a), (y, b)):
                    pairs.setdefault(u, len(pairs))
                jets.extend([pairs[x, a], pairs[y, b]])
    coefs = [
        math.comb(i, a) * pow(x, i - a, PRIME) % PRIME if i >= a else 0
        for x, a in pairs
        for i in range(D)
    ]
    m, n = len(jets) // 2, len(mons)
    require(0 < m <= n and m * n < 2**32, "bad block size")
    if duplicate_row:
        require(jets[:2] != jets[2:4], "need distinct rows for the control")
        jets[:2] = jets[2:4]
    A, piv = gpu.allocate(m * n), gpu.allocate(m)
    gpu.launch(
        "evaluate",
        (m * n + 255) // 256,
        1,
        A,
        gpu.put(coefs),
        gpu.put(jets),
        gpu.put([v for pair in mons for v in pair]),
        m,
        n,
        odd,
    )
    for k in range(m):
        gpu.launch("pivot", 1, 1, A, piv, m, n, k)
        if k + 1 < m:
            gpu.launch(
                "eliminate", (n - k - 1 + 255) // 256, m - k - 1, A, piv, m, n, k
            )
    cols = (U * m)()
    gpu.call("MemcpyDtoH_v2", cols, piv, ct.c_size_t(4 * m))
    full = cols[-1] < n and all(a < b for a, b in itertools.pairwise(cols))
    gpu.clear()
    if duplicate_row:
        require(not full, "accepted a matrix with a repeated row")
        print(
            "Negative control passed. Duplicating a row caused rejection.", flush=True
        )
        return None
    require(full, "rank deficiency")
    print(name, "odd" if odd else "even", "full row rank", m, "of", n, flush=True)
    return m


if __name__ == "__main__":
    require(
        2 < PRIME < 2**16 and all(PRIME % i for i in range(2, math.isqrt(PRIME) + 1)),
        "modulus must be an odd prime below 65536",
    )
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--negative-control",
        action="store_true",
        help="also test that duplicating one row causes rejection",
    )
    args = parser.parse_args()
    device = Device()
    try:
        for label in "AB":
            total = sum(rank(device, label, parity) for parity in range(2))
            require(
                total == sum(t * (t + 1) // 2 for t in weights(label).values()),
                "jet count",
            )
        if args.negative_control:
            rank(device, "A", 0, duplicate_row=True)
    finally:
        device.close()
