#!/usr/bin/env python3
"""Independently check the finite certificates for Erdos699.eight_initial.

Usage: python3 -I -B scripts/verify_eight_initial.py Erdos699 [--large]

The default checks the factorial constants, every short interval, all
congruences and trees below 2^8192, and both large interval partitions.
With --large, also check every large inverse and signed difference using
gmpy2. The full numerical pass is considerably slower than the default.
"""

import argparse
import re
from ast import literal_eval
from itertools import combinations, permutations
from math import factorial, isqrt, prod
from pathlib import Path

P = (2, 3, 5, 7)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def verify_gain():
    gain = 1
    for p in P:
        q = p
        while q <= 8:
            f = (
                8
                if 8 % q == 0
                else min(
                    8,
                    5 // q * (2 * (q - 1) - 8 % q)
                    + max(0, 3 * (5 % q) - (q - 1 + 8 % q)),
                )
            )
            gain *= p**f
            q *= p
    w = prod(factorial(j) for j in range(1, 6)) ** 3 * 4**15
    require(8192**8 * factorial(8) <= 41000 * 8185**8, "choose comparison")
    require((1 << 17) * 41000**8 < gain * w, "factorial gain")
    print("Verified factorial comparison, including the level 8.")


def verify_short(root):
    text = (root / "EightEarlyShort.lean").read_text(encoding="utf-8")
    body = text.split("private def blocks : List Entry := ", 1)[1].split(
        "set_option", 1
    )[0]
    first = re.search(r"adjacent valid \((\(.*?\)) :: blocks\)", text)
    require(first is not None, "missing first block")
    blocks = [literal_eval(first[1])] + literal_eval(body)
    require(blocks[0][0] == 18, "short start")
    require(blocks[-1] == (131072, 0, []), "short endpoint")
    gap = 0
    for index, (a, p, qs) in enumerate(blocks[:-1]):
        b = blocks[index + 1][0]
        require(a < b, "empty block")
        if not p:
            gap += 1
            require(
                a >= 8192
                and all(8 <= a % q <= q - (b - a) for q in (1024, 729, 625, 2401)),
                "gap",
            )
            require(
                (2**9 * 3**5 * 5**3 * 7**3) ** 8 <= (1 << 17) * a**19, "gap comparison"
            )
            continue
        require(p > 8 and prime(p), "bad prime")
        require(b <= 2 * p * (len(qs) + 1) and a % p + b - a <= 8, "first residue")
        for k, q in enumerate(qs, 1):
            require(q > 8 and prime(q), "bad auxiliary prime")
            require(a % q + b - a <= 8 and 8 <= k * p % q < q - 7, "auxiliary residue")
    print(
        f"Verified {len(blocks) - 1} blocks in [18,131072), including {gap} direct bounds."
    )


def verify_tree(text, edges, d, t):
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", text))
    caps = dict.fromkeys(P, d)
    nodes = 0

    def walk():
        nonlocal nodes
        nodes += 1
        typ = next(tokens)
        if typ == ".leaf":
            require(sum(caps.values()) <= t, "leaf")
            return
        require(typ == ".split", "branch")
        for p, b in edges[int(next(tokens))]:
            old = caps[p]
            caps[p] = min(old, b)
            walk()
            caps[p] = old

    walk()
    require(next(tokens, None) is None, "tree overrun")
    return nodes


def verify_middle(root):
    a = 1 << 17
    bands = nodes = inverses = 0
    for i, end in enumerate((64, 512, 8192), 1):
        text = (root / f"EightEarlyBand{i}.lean").read_text(encoding="utf-8")
        body = text.split("private def bands : List Band := [", 1)[1].split(
            "private theorem", 1
        )[0]
        starts = list(
            re.finditer(r"^  \(((?:2\^)?\d+), (\d+), (\d+), \[$", body, re.MULTILINE)
        )
        first = a.bit_length() - 1
        for k, m in enumerate(starts):
            b = 1 << int(m[1][2:]) if "^" in m[1] else int(m[1])
            d, t = int(m[2]), int(m[3])
            require(
                a < b and b**8 <= 1 << d and 1 << t <= (1 << 17) * a**19, "band bounds"
            )
            lines = body[
                m.end() : starts[k + 1].start() if k + 1 < len(starts) else len(body)
            ]
            edges = []
            for row in re.findall(r"^    \((\d[\d, ]+)\)", lines, re.MULTILINE):
                p, q, e, f, seed, u, v = map(int, row.split(","))
                require(
                    p in P
                    and q in P
                    and p ** (8 * e) <= 1 << u
                    and q ** (8 * f) <= 1 << v,
                    "cost",
                )
                x, y = p ** (e + 1), q ** (f + 1)
                z = pow(x, -1, y)
                require(x * y >= b and z % q == seed and z * x % y == 1, "inverse")
                for h in range(1, 8):
                    r = z * h % y
                    require(x * min(r, y - r) >= b, "distance")
                edges.append(((p, u), (q, v)))
            tree = re.findall(r"^    (\(\.split .*)$", lines, re.MULTILINE)
            require(len(tree) == 1, "tree")
            nodes += verify_tree(tree[0], edges, d, t)
            inverses += len(edges)
            bands += 1
            a = b
        require(a == 1 << end and f"run (2^{end}) (2^{first}) bands" in text, "segment")
    require(a == 1 << 8192, "middle endpoint")
    print(f"Verified {bands} intervals, {inverses} inverses, {nodes} tree nodes.")


def partitions(root, prefix, count, pairs):
    """Read both all-pairs and individual-pair declarations."""
    start = 8192
    for k in range(1, count + 1):
        text = (root / f"{prefix}{k}.lean").read_text(encoding="utf-8")
        lower = start
        intervals = {}
        for typ, a, b, suffix in re.findall(
            r"private theorem \w+ : (ok|test) (\d+) (\d+)(.*?) = true", text
        ):
            e = intervals.setdefault((int(a), int(b)), set())
            if typ == "ok":
                require(not suffix, "unexpected arguments for ok")
                e.update(pairs)
            else:
                e.add(tuple(map(int, suffix.split())))
        require(intervals, f"empty partition in {prefix}{k}")
        for (a, b), ps in intervals.items():
            require(
                a == start and a < b and ps == pairs, f"interval cover at {prefix}{k}"
            )
            start = b
            yield a, b
        require(f"theorem chain{k} : Chain {lower} {start}" in text, "chain")
    require(start == 100000000, "large endpoint")


def verify_large_step(mpz, a, b, directed, pairs):
    """Check the two caps and every signed distance by exact arithmetic."""
    up = {2: 10000000000, 3: 15849625008, 5: 23219280949, 7: 28073549221}
    if directed:
        t, s = 17 * a // 24, 11 * a // 24
    else:
        t = s = 5 * a // 9

    def power(p, k):
        e = k * 10000000000 // up[p]
        r = mpz(p) ** e
        require(r <= mpz(1) << k, "power cap")
        return p * r

    large = {p: power(p, t) for p in P}
    small = large if s == t else {p: power(p, s) for p in P}
    g = mpz(1) << (b - (t - 1))
    for p, q in sorted(pairs):
        x, y = large[p], small[q]
        require(x >= mpz(1) << (t - 1) and g <= y, "lower cap")
        z = pow(x, -1, y)
        require(z * x % y == 1, "inverse")
        r = mpz(0)
        for distance in range(1, 14):
            r += z
            if r >= y:
                r -= y
            require(g <= r and r + g <= y, f"distance {distance} in {(a, b, p, q)}")


def verify_partitions(root, large):
    if large:
        try:
            from gmpy2 import mpz
        except ImportError as error:
            raise SystemExit("The optional --large check requires gmpy2.") from error
    require(72 + 3 * 33 == 51 + 3 * 40 == 19 * 9, "combined exponent")
    for prefix, count, pairs in [
        ("EightEarlyLarge", 17, set(permutations(P, 2))),
        ("NineLargeBand", 15, {(q, p) for p, q in combinations(P, 2)}),
    ]:
        intervals = list(partitions(root, prefix, count, pairs))
        print(
            f"Verified endpoints for {len(intervals)} intervals in {prefix} through 100000000 bits.",
            flush=True,
        )
        if large:
            for a, b in intervals:
                verify_large_step(mpz, a, b, prefix == "EightEarlyLarge", pairs)
            print(
                f"Verified {len(intervals) * len(pairs)} large inverses and all signed distances in {prefix}.",
                flush=True,
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "root",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "Erdos699",
        help="directory containing the Lean source files",
    )
    parser.add_argument(
        "--large", action="store_true", help="also recompute large inverses with gmpy2"
    )
    args = parser.parse_args()
    verify_gain()
    verify_short(args.root)
    verify_middle(args.root)
    verify_partitions(args.root, args.large)
