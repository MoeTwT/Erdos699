#!/usr/bin/env python3
"""Recheck the integer data for Erdos699.sharp_columns.

Invoke from the repository root or supply an Erdos699 directory.
The universal proof, including the common divisor lemma, is verified by Lean.
"""
from ast import literal_eval
from itertools import product
from math import comb, factorial, isqrt, prod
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
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(50000)
    bands = literal_eval(raw)
    a = 13
    for b, L in bands:
        ps = set()
        U = 1
        for p, q, e, f, z in L:
            require(0 <= e and 0 <= f and 0 <= z, f"Negative value at {a}")
            require(prime(p) and prime(q) and max(p, q) < 23, f"Bad primes at {a}")
            ps.update((p, q))
            U *= max(p**e, q**f)
            x, y = p**(e+1), q**(f+1)
            require(z*x % y == 1 and 2**b <= x*y, f"CRT inverse at {a}")
            for d in range(1, 34):
                r = z*d % y
                require(2**b <= x*min(r, y-r), f"CRT obstruction at {a} for {d}")
        require(len(L) == 4 and len(ps) == 8, f"Pair overlap at {a}")
        require(b > a and (1600*U)**3 <= 2**(10*a), f"Bad cost at {a}")
        a = b
    require(a == 32768, "Incomplete cover")
    print(f"Verified {len(bands)} bands covering [2^13, 2^32768).")


def verify_edges(source):
    require((4*80+1)*6**80 <= comb(240,80), "Bad induction base")
    rows = re.findall(r"have e[0-9]+ : level n .*?hn <;> decide \+kernel", source, flags=re.S)
    edges = []
    for row in rows:
        p, left, q, right, A,B,u,v,P,Q,H,a,b,c,d = map(int, re.findall(r"\d+",row.split(":",1)[1]))
        require(prime(p) and prime(q) and max(p,q) < 23 and p != q, "Edge primes")
        require((P,Q) == (p**u,q**v) and A == B+1 and A%P == B%Q == 0, "Edge seed")
        S = P*Q
        require((27*A)**4*H <= S**8*6*4**4 and B**8 <= H and 1 < H, "Edge height")
        for w,t in ((1,0),(3,1)):
            require((H**10+33*(B**8)**10*B**w)*2*(27*A)**t <= S**w*4**t*H**10,
                    "Edge error")
        require(H**80 <= 2**32768, "Tail starting point")
        for R, x, y, cap in ((P,a,b,left), (Q,c,d,right)):
            require(R**24000 <= H**x and R**33000 <= 2**(32768*y) and x+y == cap,
                    "Endpoint cost")
        edges.append(((p,left),(q,right)))
    require(len(edges) == 7, "Expected seven edges")
    worst = 0
    for choices in product(*edges):
        levels = {p:3000 for p in range(23) if prime(p)}
        for p, e in choices:
            levels[p] = min(levels[p],e)
        worst = max(worst,sum(levels.values()))
    require(worst == 21994 and 1600**3000 <= 2**65536, "Total cost")
    print(f"Verified {len(edges)} edges, all {2**len(edges)} endpoint choices and cost {worst}.")


def verify_comparison(i):
    k = 2*i//3
    m = 3*k + 1 - i
    A = k*(k+1)//2
    P = [p for p in range(i) if prime(p)]
    require((3*len(P)-2)*m < 3*(i*m-3*A), "Unexpected degree")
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
            (1600 * (8193-i)**i)**m * B * W, "Size estimate failed")
    print(f"Verified the factorial comparison at i = {i}.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    verify_bands((root / "SharpIntervals.lean").read_text(encoding="utf-8"))
    verify_edges((root / "SharpTail.lean").read_text(encoding="utf-8"))
    for index in (23, 26, 32):
        verify_comparison(index)
