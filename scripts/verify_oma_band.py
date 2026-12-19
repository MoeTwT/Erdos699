#!/usr/bin/env python3
"""Recheck the auxiliary data of Erdos699/OmaBand.lean with Python integers.

Run from the repository root, or pass a path to OmaBand.lean. Only Python's
standard library is needed. Lean checks its own proofs without this script.
"""
from ast import literal_eval
from math import comb, gcd, isqrt
from pathlib import Path
import re
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def data(source, name):
    pattern = rf"private def {name} : List \w+ := (\[.*?\])\s*\n(?:set_option|\n)"
    match = re.search(pattern, source, re.DOTALL)
    check(match is not None, f"Missing list {name}")
    return literal_eval(match[1])


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699/OmaBand.lean")
    source = path.read_text(encoding="utf-8")
    primes = data(source, "smallPrimes")
    pc = data(source, "pcT4")
    gaps = [(2, [])] + data(source, "gaps")
    check(all(map(prime, primes)), "Invalid fallback prime")
    check(gaps[-1][0] >= 9269, "Insufficient coverage")
    for i in range(1, 35):
        check(pc[i] == sum(map(prime, range(i))), f"Wrong prime count for {i}")
        check((12*i)**i < 9269**(i-pc[i]), f"Invalid cutoff at {i}")
    shared = single = 0
    for (a, extra), (b, _) in zip(gaps, gaps[1:]):
        check(a < b and prime(a) and all(map(prime, extra)), f"Invalid block at {a}")
        for n in range(a, b):
            for i in range(1, min(n-a, 34)+1):
                if n**(i-pc[i]) > (12*i)**i:
                    continue
                u = min(12*i, n//2)
                if any(p > u and n % p < i for p in extra):
                    shared += 1
                    continue
                ci = comb(n, i)
                for j in range(i+1, u+1):
                    common = gcd(ci, comb(n, j))
                    check(any(p >= i and common % p == 0 for p in primes),
                          f"No certified divisor at {(n, i, j)}")
                    single += 1
    print(f"Verified {len(gaps)-1} gaps, {shared} rows covered by a single prime, "
          f"and {single} individual gcds.")


if __name__ == "__main__":
    main()
