#!/usr/bin/env python3
"""Recheck the certificates used by Erdos699.critical_columns.

Run in the repository root or supply the Erdos699 directory as an argument.
The checker uses only Python integers. Lean verifies the proofs separately.
"""
from ast import literal_eval
from itertools import combinations
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys


BASES = (2, 3, 5, 7, 11, 13)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p) + 1))


def first(p, u):
    e = 0
    while u * p**e < 8159:
        e += 1
    return e


def verify_forest(source):
    text = source.split("private def forest : List Cert := [", 1)[1]
    text = text.split("set_option", 1)[0]
    tokens = iter(re.findall(r"\.node|\d+|\[|\]", text))
    nodes = roots = 0

    def descend(p, u, q, v, e, f, period, depth):
        nonlocal nodes
        require(depth <= 9 and next(tokens) == ".node", "Missing certificate")
        nodes += 1
        r, m = int(next(tokens)), int(next(tokens))
        require(r > 0 and m > 0 and next(tokens) == "[", "Malformed refinement")
        for base, k, t in ((p, u, e), (q, v, f)):
            require(k * (pow(base, t + r*period, m) - pow(base, t, m)) % m == 0,
                    "Period identity failed")
        for x in range(r):
            a = e + x*period
            X = u * pow(p, a, m)
            for y in range(r):
                b = f + y*period
                delta = (v * pow(q, b, m) - X) % m
                if min(delta, m - delta) <= 33:
                    descend(p, u, q, v, a, b, period*r, depth+1)
        require(next(tokens) == "]", "Unexpected child")

    for p, q in combinations(BASES, 2):
        for u in range(1, 7):
            for v in range(1, 7):
                if u % p and v % q:
                    descend(p, u, q, v, first(p, u), first(q, v), 1, 1)
                    roots += 1
    require(next(tokens) == "]" and next(tokens, None) is None, "Extra certificate")
    print(f"Verified {roots} pairs of reduced multiples, {nodes} refinement nodes.")


def verify_short(source):
    text = source.split("private def blocks : List Entry := ", 1)[1].split("set_option", 1)[0]
    entries = [(44, 43, 0)] + literal_eval(text)
    require(entries[-1][0] == 8192, "Incomplete row range")
    for (a, p, q), (b, _, _) in zip(entries, entries[1:]):
        require(a < b and prime(p) and p > 34 and b <= 4*p and a % p + b-a <= 21,
                f"Invalid first prime at {a}")
        if 2*p < b:
            require(prime(q) and q > 34 and a % q + b-a <= 21 and 21 <= p % q < q-20,
                    f"Invalid second prime at {a}")
    print(f"Verified {len(entries)-1} short intervals covering 44 through 8191.")


def verify_comparison(i):
    k = 2*i//3 + 1
    m = 3*k + 1 - i
    A = k*(k+1)//2
    P = [p for p in range(i) if prime(p)]
    require(3*A + len(P)*m == i*m, "Unexpected degree")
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
            (16000 * (8193-i)**i)**m * B * W and 16000 < 7**5, "Size estimate failed")
    print(f"Verified the factorial comparison at i = {i}.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    verify_forest((root / "PowerSieve.lean").read_text(encoding="utf-8"))
    verify_short((root / "ShortColumns.lean").read_text(encoding="utf-8"))
    for index in (28, 31, 34):
        verify_comparison(index)
