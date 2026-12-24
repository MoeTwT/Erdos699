#!/usr/bin/env python3
"""Verify the finite certificates of Erdos699.seven_initial with integer arithmetic.

Usage: python3 verify_seven.py [directory-containing-Lean-files]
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


def verify_tree(text, caps, edges, target):
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", text))
    nodes = 0

    def walk():
        nonlocal nodes
        nodes += 1
        kind = next(tokens)
        if kind == ".leaf":
            require(sum(caps.values()) <= target, "Leaf cost exceeds bound")
            return
        require(kind == ".split", "Missing branch")
        for p, bound in edges[int(next(tokens))]:
            old = caps[p]
            caps[p] = min(old, bound)
            walk()
            caps[p] = old

    walk()
    require(next(tokens, None) is None, "Unexpected extra nodes")
    return nodes


def verify_early(source):
    data = source.split("private def blocks : List Entry := ", 1)[1].split("set_option", 1)[0]
    blocks = [(16, 13, [])] + literal_eval(data)
    require(blocks[-1][0] == 65536, "Incomplete short rows")
    gaps = 0
    for (a, p, qs), (b, _, _) in zip(blocks, blocks[1:]):
        require(a < b, "Empty interval")
        if p == 0:
            gaps += 1
            require(a >= 8192 and all(7 <= a % q <= q - (b - a) for q in (512, 729, 625)),
                    "Uncertified gap")
            require(2 * 256 * 243 * 125 <= a**2, "Gap peak cap")
            continue
        require(prime(p) and (p > 7 or b <= 2*p), "Bad first prime")
        require(b <= 2*(len(qs)+1)*p and a % p + b-a <= 7, "Short-row first residue")
        for k, q in enumerate(qs, 1):
            require(prime(q) and q > 7 and a % q + b-a <= 7 and
                    7 <= k*p % q < q-6, "Short-row auxiliary prime")
    print(f"Verified {len(blocks)-1} intervals in [16,65536), including {gaps} direct caps.")


def lifted(x, q, f, seed):
    require(x*seed % q == 1, "Bad inverse seed")
    z = seed
    precision = 1
    while precision < f:
        precision = min(2*precision, f)
        m = q**precision
        z = z*(2 - (x*z % m)) % m
    return z


def verify_middle(root):
    a = 16
    bands = nodes = inverses = 0
    for part in (1, 2, 3):
        text = (root / f"SevenBand{part}.lean").read_text(encoding="utf-8")
        body = text.split("private def bands : List Band := [", 1)[1].split("private theorem", 1)[0]
        endpoints = list(re.finditer(r"^  \((\d+), \[$", body, re.M))
        start = a
        for pos, m in enumerate(endpoints):
            b = int(m[1])
            require(a < b, "Bad dyadic interval")
            chunk = body[m.end():endpoints[pos+1].start() if pos+1 < len(endpoints) else len(body)]
            rows = re.findall(r"^    \((\d[\d, ]+)\)", chunk, re.M)
            edges = []
            for row in rows:
                p, q, e, f, seed, u, v = map(int, row.split(","))
                require(p in (2, 3, 5) and q in (2, 3, 5) and
                        p**(3*e) <= 2**u and q**(3*f) <= 2**v, "CRT cost")
                x, y = p**(e+1), q**(f+1)
                z = lifted(x, q, f+1, seed)
                require(z*x % y == 1 and x*y >= 2**b, "CRT inverse")
                for k in range(1, 7):
                    r = z*k % y
                    require(x*min(r, y-r) >= 2**b, "CRT obstruction")
                edges.append(((p, u), (q, v)))
            inverses += len(edges)
            tree = re.findall(r"^    \(\(7,3,1,\[2, 3, 5\]\), (.*)$", chunk, re.M)
            require(len(tree) == 1, "Wrong tier")
            nodes += verify_tree(tree[0], dict.fromkeys((2, 3, 5), 3*b), edges, 6*a-3)
            a = b
            bands += 1
        require(f"run {a} {start} bands" in text, "Wrong segment endpoints")
    require(a == 524288, "Incomplete dyadic cover")
    print(f"Verified {bands} bands, {inverses} modular inverses and {nodes} tree nodes.")


def verify_comparison():
    i, K, m, A = 7, 4, 6, 10
    B = 1
    for p in (2, 3, 5):
        q = p
        while q < i:
            f = min(m, K//q * (2*(q-1)-i%q) + max(0, 3*(K%q)-(q-1+i%q)))
            B *= p**f
            q *= p
    W = prod(factorial(j) for j in range(1, K+1))**3 * 4**A
    require(2*m == i*m-3*A and 63 < 2**m and
            (8192**i * factorial(i))**m <= 63*(8193-i)**(i*m)*B*W,
            "Factorial comparison")
    print("Verified the strict factorial comparison at seven.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    verify_early((root / "SevenEarly.lean").read_text(encoding="utf-8"))
    verify_comparison()
    verify_middle(root)
