#!/usr/bin/env python3
"""Independent arithmetic cross-check of the periodic middle-group proofs.

Enumerate every allowable triple (B,R,H). Compute the exponent classes
from scratch, then check their entire joint period against the primes in
the Lean source. The implication from a bad pair to these tests, including
the exceptional Lucas cases, is proved in Lean.
"""
from functools import lru_cache
from math import isqrt, lcm
from pathlib import Path
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def order(m):
    require(m > 1 and m % 2, m)
    u = 1
    for t in range(1, m + 1):
        u = u * 2 % m
        if u == 1:
            return t
    raise ValueError(m)


def parameters():
    for b in range(11, 41, 2):
        for r in range(1, (3*b + 1)//2):
            if (r + 3*b) % 8:
                continue
            for g in range(1, isqrt((3*b - 1)//(2*r)) + 1):
                for d in (1, 3):
                    yield b, g*g*r, g*d


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def square_obstruction(b, r, h, k, p):
    n = h * pow(2, k, p)
    v = 3*b*(3*b - 2*r)*n*n + 18*b*r*n - 12*b*r
    return v % p, pow(v, p//2, p) == p-1


def check(key, pairs):
    b, r, h = key
    period, residues = 1, [0]
    for degree in (1, 2, 3):
        m = b**degree
        mod = lcm(3, m)
        new = order(mod)
        require(new % period == 0, key)
        residues = [k for a in residues for k in range(a, new, period)
                    if (n := h * pow(2, k, mod)) % b == 2
                    and (n-1)*r % 3 == 0 and ((n-2)*r-6*b) % m == 0]
        period = new
        if not residues:
            require(not pairs, key)
            return 0, 0
    primes = {p for p, v in pairs}
    require(all(prime(p) for p in primes), key)
    digit = (b, r, h) in ((23, 3, 3), (31, 3, 1))
    special = (b, r, h) == (15, 3, 1)
    joint = lcm(period, *(order(p) for p in primes))
    if digit:
        joint = lcm(joint, order(b**4))
    if special:
        joint = lcm(joint, order(3125))
    count = lucas = 0
    seen = set()
    for a in residues:
        for k in range(a, joint, period):
            count += 1
            if digit and (h*pow(2, k, b**4)-2*b-2-2*b**3) % (b**4):
                lucas += 1
                continue
            if special and h*pow(2, k, 3125) % 3125 == 32:
                lucas += 1
                continue
            hits = set()
            for p in primes:
                v, blocked = square_obstruction(b, r, h, k, p)
                if blocked and (p, v) in pairs:
                    hits.add((p, v))
            require(hits, (key, k, joint))
            seen.update(hits)
    require(seen == pairs, (key, pairs - seen))
    return count, lucas


def main(root):
    cases = {}
    for path in sorted(root.glob("CubicLabelCover*.lean")):
        source = path.read_text(encoding="utf8")
        for match in re.finditer(r"private theorem no_(\d+)_(\d+)_(\d+)\b([^\n]*(?:\n[^\n]+)*)", source):
            key = tuple(map(int, match.group(1, 2, 3)))
            require(key not in cases, key)
            cases[key] = {(int(p), int(v)) for p, v in re.findall(
                r"w\.block \(p := (\d+)\) \(v := (\d+)\)", match.group(4))}
    require(cases.keys() == set(parameters()), cases.keys() ^ set(parameters()))
    rows = [check(key, pairs) for key, pairs in cases.items()]
    print(f"{len(rows)} parameter triples, {sum(c for c, _ in rows)} lifted classes, "
          f"{sum(v for _, v in rows)} Lucas exclusions, no surviving exponent")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
