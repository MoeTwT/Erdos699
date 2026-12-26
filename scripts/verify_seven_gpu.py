#!/usr/bin/env python3
"""Independently check the floor inequalities in the Lean tables for columns 7, 9 and 14.

Run on Linux with the NVIDIA driver and an Ampere or later CUDA device.
The CPU reads the tables and checks input sizes and overflow bounds. CUDA
evaluates the exact rational jumps, interval endpoints and maxima. This
check is optional and does not participate in the proof of the theorems.
"""

import argparse
import ctypes as c
import math
import re
import struct
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
p = c.c_void_p
ref = c.byref
uint = c.c_uint
z = c.c_int64


def call(name, *args):
    code = getattr(lib, "cu" + name)(*args)
    if code:
        raise RuntimeError(name, code)


def start():
    global lib, ctx, mod, buf, fn
    lib = c.CDLL("libcuda.so.1")
    call("Init", 0)
    ctx = p()
    call("DevicePrimaryCtxRetain", ref(ctx), 0)
    call("CtxSetCurrent", ctx)
    mod = p()
    call("ModuleLoadData", ref(mod), (SCRIPT_DIR / "seven_sweep.ptx").read_bytes())
    fn = {}
    for f in ["bands", "wide", "scan"]:
        fn[f] = p()
        call("ModuleGetFunction", ref(fn[f]), mod, f.encode())
    buf = [p(), p(), p()]
    for a in buf:
        call("MemAlloc_v2", ref(a), bytesmax)


def close():
    for a in buf:
        call("MemFree_v2", a)
    call("ModuleUnload", mod)
    call("DevicePrimaryCtxRelease_v2", 0)


def launch(f, n, *args):
    params = (p * len(args))(*[c.addressof(it) for it in args])
    call(
        "LaunchKernel", fn[f], (n + 127) // 128, 1, 1, 128, 1, 1, 0, None, params, None
    )


M = 2**32 - 1
bytesmax = 16 * 1024**2


def run(P, B, C, step, lo, hi, diff, base, axis=None):
    """Return the maximum left side minus right side on this interval.

    A term stores its numerator slope, denominator, numerator offset, cap,
    and signed weight. The cap implements a single step for cutoff charges.
    The host proves the width bounds for every lane before launching.
    """
    assert 0 <= lo < hi <= M
    n = hi - lo
    v = axis[3] if axis else 1
    assert n * 8 <= bytesmax and (not axis or sum(axis[:3]) * (hi - 1) <= M)
    terms = []
    wide = False
    low = high = 0
    for L, sign in [(P, 1), (B, -1)]:
        for a, b, w in L:
            if not w:
                continue
            x = a * step
            y = b * v
            g = math.gcd(x, y)
            x //= g
            y //= g
            add = x if diff and sign > 0 else 0
            val = x * (hi - 1) + add
            assert 0 < x <= M and 0 < y <= M and val < 2**64 and val // y <= M
            wide = wide or val > M
            if sign > 0:
                high += w * (val // y)
            else:
                low += w * (val // y)
            terms.append((x, y, add, M, sign * w))
    for c0, w in C:
        if c0 * v > step * (hi - 1) or not w:
            continue
        g = math.gcd(step, c0 * v)
        x = step // g
        y = c0 * v // g
        assert 0 < x <= M and 0 < y <= M and x * (hi - 1) // y <= M
        wide = wide or x * (hi - 1) > M
        low += w
        terms.append((x, y, 0, 1, -w))
    assert base + high < 2**63 and low + (axis[-1] if axis else 0) < 2**63 and base >= 0
    if not terms:
        terms = [(1, 1, 0, 1, 0)]
    blob = b"".join(struct.pack("=IIIIq", *v) for v in terms)
    assert len(blob) <= bytesmax
    a, b, t = buf
    call("MemcpyHtoD_v2", b, blob, len(blob))
    x, y, z0, v0, d0 = axis or (0, 0, 0, 0, 0)
    launch(
        "wide" if wide else "bands",
        n,
        a,
        b,
        uint(len(terms)),
        uint(lo),
        uint(n),
        z(base),
        uint(x),
        uint(y),
        uint(z0),
        uint(v0),
        z(d0),
    )
    k = 1
    while k < n:
        launch("scan", n, t, a, uint(n), uint(k))
        a, t = t, a
        k *= 2
    ans = z()
    call("MemcpyDtoH_v2", ref(ans), p(a.value + 8 * (n - 1)), 8)
    return ans.value


def prepare(j):
    P = []
    B = []
    ratio = 0
    for a, b, w in j["weights"]:
        assert 0 < a <= b and w * a % b == 0
        ratio += w * a // b
        (P if w > 0 else B).append((a, b, abs(w)))
    assert ratio == 0
    return P, B


def coarse(P, B, C, h, s, t, kp, kb):
    x = sum(a * w // b for a, b, w in P[:kp]) - sum(a * w // b for a, b, w in B[:kb])
    base = sum(w for a, b, w in B[:kb])
    return run(
        [(1, 1, max(0, x))] + P[kp:],
        [(1, 1, max(0, -x))] + B[kb:],
        C,
        h,
        s,
        t,
        True,
        base,
    )


def verify(j):
    # Axes contain all upward jumps of the left hand side and
    # all possible downward jumps of the carry contribution.

    P, B = prepare(j)
    X = j["X"]
    S = sum(X)
    T = j["T"]
    C = j["cutoffs"]
    d = j["d"]
    n = m = 0
    assert (
        0 < min(X) <= S <= M and 0 < d < 2**63 and all(a > 0 and w >= 0 for a, w in C)
    )
    assert sum(w for _, w in C) >= sum(w for _, _, w in B)
    axes = {*X, S}
    assert all(any(b * v % (S * a) == 0 for v in axes) for a, b, w in P)
    for v in axes:
        cnt = T * v // S + 1
        n += cnt
        q = run(P, B, C, S, 0, cnt, False, 0, (*X, v, d))
        if q > 0:
            raise ArithmeticError("axis", v, q)
    prev = T
    for h, s, t, kp, kb in j["ranges"]:
        assert s * h == prev and h > 0 and 0 <= kp <= len(P) and 0 <= kb <= len(B)
        q = coarse(P, B, C, h, s, t, kp, kb)
        if q > 0:
            raise ArithmeticError("band", h, s, t, q)
        prev = t * h
        m += t - s
    assert prev >= max(k for k, w in C)
    return n, m


def read(p):
    s = Path(p).read_text()

    def block(name, n):
        part = s.split("private def " + name + " :", 1)[1].split("]", 1)[0]
        values = [
            tuple(map(int, row.split(","))) for row in re.findall("⟨([0-9, ]+)⟩", part)
        ]
        assert len(values) == part.count("⟨") and all(len(a) == n for a in values)
        return values

    pos = block("pos", 4)
    neg = block("neg", 4)
    x, y, z, scale = map(
        int,
        re.search(r"Packed\.ready .*? tail (\d+) (\d+) (\d+) (\d+) axes", s).groups(),
    )
    g = math.gcd(x, y, z)
    T, R = map(
        int,
        re.search(
            r"private theorem middle :\s+Bands\.Band .*? 0 (\d+) (\d+) :=", s
        ).groups(),
    )
    bands = [
        tuple(map(int, m))
        for m in re.findall(
            r"Bands\.prune \(j:=(\d+)\) \(k:=(\d+)\) \(s:=(\d+)\) \(t:=(\d+)\) \(u:=(\d+)\)",
            s,
        )
    ]
    assert len(bands) == s.count("Bands.prune") and pos and neg
    # A single launch can handle adjacent Lean blocks with equal slopes.
    ranges = []
    for kp, kb, lo, hi, stride in bands:
        assert 0 <= lo < hi
        if ranges and (stride, lo, kp, kb) == (ranges[-1][0], *ranges[-1][2:]):
            lo = ranges.pop()[1]
        ranges.append((stride, lo, hi, kp, kb))
    cut = block("early", 2) + block("late", 2)
    assert max(t for t, w in cut) == R
    return {
        "X": [x // g, y // g, z // g],
        "weights": [(a, b, w) for a, b, w, _ in pos]
        + [(a, b, -w) for a, b, w, _ in neg],
        "d": scale,
        "cutoffs": cut,
        "T": T,
        "ranges": ranges,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "tables",
        nargs="*",
        type=Path,
        help="individual SevenRGcd, SevenTGcd, SevenUGcd, Nine*Gcd or FourteenGcd files",
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("input and overflow checks require normal Python mode")
    files = args.tables or sorted(
        (SCRIPT_DIR.parent / "Erdos699").glob("Seven[RTU]Gcd*.lean")
    )
    if not files:
        parser.error("no tables found")
    start()
    try:
        now = time.monotonic()
        points = ends = 0
        for file in files:
            try:
                x, y = verify(read(file))
            except (AssertionError, ArithmeticError, IndexError, AttributeError) as exc:
                raise ValueError(
                    f"Certificate or numeric bound failed in {file}"
                ) from exc
            points += x
            ends += y
            print(file.name, x, "jump points and", y, "endpoints")
        print(
            f"GPU checked {len(files)} tables, {points} jumps and {ends} endpoints in {time.monotonic() - now:.2f} s"
        )
    finally:
        close()


if __name__ == "__main__":
    main()
