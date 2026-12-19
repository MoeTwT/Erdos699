#!/usr/bin/env python3
"""Check the interval and seed data for Erdos699.pade_columns.

Run from the repository root or give the path to Erdos699. Only exact
integer arithmetic is used. Lean verifies the mathematical proofs separately.
"""
from ast import literal_eval
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p) + 1))


def verify_bands(source):
    raw = source.split("private def bands : List Band := ", 1)[1].split("set_option", 1)[0]
    raw = re.sub(r"2\^(\d+)", lambda m: str(2**int(m[1])), raw)
    bands = literal_eval(raw)
    a = 13
    for b, T, L in bands:
        require(b > a and (4096*T**4)**3 <= 2**(11*a), f"Bad cost at {a}")
        ps = set()
        for p, q, e, f, z in L:
            require(0 <= e and 0 <= f and p**e <= T and q**f <= T, f"Bad powers at {a}")
            require(prime(p) and prime(q) and max(p, q) < 27, f"Bad primes at {a}")
            ps.update((p, q))
            x, y = p**(e+1), q**(f+1)
            require(z*x % y == 1 and 2**b <= x*y, f"CRT inverse at {a}")
            for d in range(1, 34):
                r = z*d % y
                require(2**b <= x*min(r, y-r), f"CRT obstruction at {a} for {d}")
        require(len(L) == 4 and len(ps) == 8, f"Pair overlap at {a}")
        a = b
    require(a == 8192, "Incomplete cover")
    print(f"Verified {len(bands)} bands covering [2^13, 2^8192).")


def verify_seeds():
    seeds = [(17,16,17,16,621,17,882), (243,242,243,121,508251,243,837),
             (50,49,25,49,4287,49,931)]
    for A,B,P,Q,H,R,e in seeds:
        require(A == B+1 and A % P == B % Q == 0, "Seed divisibility")
        require(7*A*H <= (P*Q)**2 and B**2 <= H, "Seed height")
        require(66*B**5 + 2*H**2 <= P*Q*H**2, "Sign bound")
        require(max(P,Q) <= R and R**2000 <= H**e, "Power bound")
    require(sum(t[-1] for t in seeds) == 2650, "Height sum")
    require(4096*prod(t[-2] for t in seeds)**5 <= 2**102, "Fixed costs")
    require(102*1000*3 <= 8192*50, "Tail absorption")
    print("Verified three seeds and their combined cost above 2^8192.")


def verify_comparison(i):
    k = 2*i//3
    m = 3*k + 1 - i
    A = k*(k+1)//2
    P = [p for p in range(i) if prime(p)]
    require((3*len(P)-1)*m < 3*(i*m-3*A), "Unexpected degree")
    B = 1
    for p in P:
        q = p
        while q < i:
            f = m if i % q == 0 else min(
                m, k//q * (2*(q-1) - i % q) + max(0, 3*(k % q) - (q-1 + i % q)))
            B *= p**f
            q *= p
    W = prod(factorial(j) for j in range(1, k+1))**3 * 4**A
    require((8192**i * factorial(i))**m <=
            (4096 * (8193-i)**i)**m * B * W, "Size estimate failed")
    print(f"Verified the factorial comparison at i = {i}.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    verify_bands((root / "PadeIntervals.lean").read_text(encoding="utf-8"))
    verify_seeds()
    for index in (27, 30, 33):
        verify_comparison(index)
