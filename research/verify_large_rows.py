#!/usr/bin/env python3
"""Exact CRT exclusion for indices 7, 8, 9 and 14 above 8192 bits.

Usage: python3 verify_large_rows.py [7 | 89 | 14].
gmpy2 is recommended to accelerate the large modular inverses.
"""
import sys
from itertools import combinations, permutations
try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


TARGET = 16_000_000
LOG_UP = {2:1_000_000,3:1_584_963,5:2_321_929,7:2_807_355,11:3_459_432,13:3_700_440}


def power(p, k):
    e = max(0,k*1_000_000//LOG_UP[p] - 2)
    q = mpz(p)**e
    while q.bit_length() <= k:
        q *= p
    if not (q.bit_length() > k and (q//p).bit_length() <= k):
        raise ArithmeticError("Power rounding failed")
    return q


def coverage(indices):
    L = 2_000_000 if indices == "7" else 8192
    bands = tests = 0
    while L < TARGET:
        if indices == "7":
            primes = (2,3,5)
            specs = [((23*L-143)//33,(12*L-143)//22)]
            positions = 7
        elif indices == "89":
            primes = (2,3,5,7)
            r = (17*L-100)//30
            specs = [(r,r),(27*L//40,(11*L-80)//24)]
            positions = 9
        else:
            primes = (2,3,5,7,11,13)
            r = (47*L-784)//70
            specs = [(r,r)]
            positions = 14
        U = min(u+v for u,v in specs)-26
        if U <= L:
            raise ArithmeticError("Band failed to increase")
        for u,v in specs:
            large = {p:power(p,u) for p in primes}
            small = large if u == v else {p:power(p,v) for p in primes}
            pairs = (combinations if u == v else permutations)(primes,2)
            for p,q in pairs:
                A,B = large[p],small[q]
                r = pow(A,-1,B)
                if A*r % B != 1:
                    raise ArithmeticError("Invalid modular inverse")
                tests += 1
                for d in range(1,positions):
                    z = (r*d)%B
                    if min(z,B-z).bit_length() <= U-u:
                        raise ArithmeticError(f"CRT residue too small at {(indices,L,U,p,q,d)}")
        L = U
        bands += 1
    print(f"Group {indices}: {bands} CRT bands, {tests} modular inverses, cutoff {L} bits.",flush=True)


if __name__ == "__main__":
    groups = sys.argv[1:] or ["7","89","14"]
    if not set(groups) <= {"7","89","14"}:
        raise ValueError("Valid groups are 7, 89 and 14")
    for group in groups:
        coverage(group)
