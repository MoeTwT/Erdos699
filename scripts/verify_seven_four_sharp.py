#!/usr/bin/env python3
"""Replay the four-point height and weighted upper bound for offsets (2,1,0).

Run python3 -I -B scripts/verify_seven_four_sharp.py Erdos699.
"""
from itertools import product
from math import comb
from pathlib import Path
import re
from runpy import run_path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_row(row):
    a, b, x, y, h, l2, f2, g2, l3, f3, g3, l5, f5, g5 = row
    require(b > 0 and a+b == x+y and x < a and 6*b+1 <= y <= a and h > 1, "Row dimensions")
    m = 2**l2 * 3**l3 * 5**l5
    require(h * 82**b * 13**a * 81**x <= m * 81**b * 9**(a-x) * 4**x, "First height")
    require(83**a <= m * comb(y-1, b), "Second height")
    for p, length, f, g, d, limit in (
        (2, l2, f2, g2, 2, 2*(a+b)),
        (3, l3, f3, g3, 2, 4*(a-y)),
        (5, l5, f5, g5, 1, a+b),
    ):
        require(length <= limit, f"Block size at {p}")
        require(p**(2400*length) <= h**f, f"Main exponent at {p}")
        require(5**f * p**(2400*(length+d)) <= 2**(524288*g), f"Fixed loss at {p}")
    return f2+g2, f3+g3, f5+g5


def verify(root):
    def source(name):
        raw = (root / f"Seven{name}.lean").read_text(encoding="utf-8")
        return re.sub(r"/-.*?-/|--[^\n]*", "", raw, flags=re.S)

    src = source("FourSharpRows")
    data = src.split("def row210 : Row :=", 1)[1].split("⟩⟩", 1)[0]
    cap = verify_row(tuple(map(int, re.findall(r"\d+", data))))
    require(cap == (1460, 1323, 1695), "Four-point caps")
    caps = run_path(str(Path(__file__).with_name("verify_seven_jet_caps58.py")))
    rows = caps["rows"](source("JetCaps58"))
    indices = list(map(int, re.findall(r"\(he (\d+) \(by decide\)\)", src)))
    require(indices == [32, 33, 34, 35, 36, 1, 1, 3, 4, 7, 9], "Inherited row indices")
    triples = [cap]
    for index in sorted(set(indices)):
        p, x, q, y = caps["ordinary"](rows[index])
        limits = {p: x, q: y}
        triples.append(tuple(limits.get(r, 0) for r in (2, 3, 5)))
    for name, lemma, expected in (("Caps", "cap20", (1873, 1678)),
                                  ("Ratio012", "ratio012a", (1946, 1573))):
        text = source(name).split(f"theorem {lemma} ", 1)[1].split(":=", 1)[0]
        limits = [(int(p), int(u)) for p, u in re.findall(r"Ten\.level n 7 (\d+) ≤ (\d+)", text)]
        z, y = expected
        require(limits == [(5, z), (3, y)] and f"({lemma} hn)" in src, lemma)
        triples.append((0, y, z))

    # The existing level bounds give a <= 1789, b <= 1761, 1808 <= c <= 2400.
    # Rounding a and b up to the next cap preserves all cap comparisons.
    # For each resulting pair maximize c, which maximizes the weighted sum.
    xs = {1789} | {x for x, _, _ in triples if 0 < x < 1789}
    ys = {1761} | {y for _, y, _ in triples if 0 < y < 1761}
    corners = []
    for a, b in product(xs, ys):
        c = min([2400] + [z for x, y, z in triples if a > x and b > y])
        if c >= 1808:
            corners.append((28*a + 34*b + 32*c, a, b, c))
    require(corners and max(corners) == (160730, 1460, 1573, 2074), "Weighted maximum")
    statement = " ".join(src.split("theorem sharp210 ", 1)[1].split(":=", 1)[0].split())
    a, b, c = (f"Ten.level n 7 {p}" for p in (2, 3, 5))
    require(statement.endswith(f"28 * {a} + 34 * {b} + 32 * {c} ≤ 160730"), "Upper bound")
    print(f"Verified one four-point row, 12 pair bounds and maximum 160730 at {len(corners)} corners.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
