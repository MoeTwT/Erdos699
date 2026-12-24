#!/usr/bin/env python3
"""Recompute the three seventh-column products and the two weight comparisons.

Run with python3 -I -B scripts/verify_seven_weights.py Erdos699.
All arithmetic is integral. The pair bounds are inputs proved in Lean.
"""
from itertools import permutations, product
from math import comb
from pathlib import Path
import re
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def vector(source, name):
    text = source.split(f"def {name} : ℕ → ℕ", 1)[1].split("\n\n", 1)[0]
    rows = re.findall(r"\| (\d+|_) => (\d+)", text)
    require(rows[-1] == ("_", "0") and [int(i) for i, _ in rows[:-1]] ==
            list(range(len(rows)-1)) and len(rows) <= 8, f"Unexpected {name}")
    return tuple(int(v) for _, v in rows[:-1]) + (0,)*(8-len(rows))


def value(curve, x, y):
    if curve.startswith("line "):
        return x - int(curve[5:])
    return {
        "a": x*x + y*y - 5*x - 3*y + 6,
        "b": x*x + 3*y*y - 5*x - 9*y + 6,
        "c": x*x + x*y + y*y - 5*x - 5*y + 6,
        "d": 2*x*x + x*y + 2*y*y - 10*(x+y) + 12,
        "e": 2*x*x + 3*y*y - 8*x - 9*y + 6,
        "f": 3*x*x - 4*x*y + 3*y*y - 3*(x+y),
        "z": (x+y)**2 + 9*(x+y) - 10*x*y - 10,
        "r": 2*x*x + 3*x*y + 3*y*y - 14*x - 18*y + 24,
    }[curve]


def check_conics(source):
    w = vector(source, "wt")
    require(sum(w) == 34 and 3*sum(w)+6 == 108, "Three-conic degree")
    for t in range(7):
        for x in range(t+1):
            y = t-x
            zeros = (value("d", x, y), value("r", x, y), value("r", y, x)).count(0)
            require(w[x]+w[y]+w[6-t]+zeros >= 22, f"Three-conic grid {(x,y)}")
    require(256**7 <= 5475*comb(256, 7), "Binomial constant")
    require(5475**22 * 18 < 4**34 * 2**210 and 7*22-108 == 2*23, "Gcd constant")
    print("Three conics: 28 labels, degree 108, multiplicity 22, gcd exponent 23/11.")


def caps(root):
    text = "\n".join((root / (name+".lean")).read_text(encoding="utf-8")
                     for name in ("SevenCaps", "SevenPositions", "SevenWeightCaps"))
    term = r"(?:Peaks\.)?Ten\.level n 7 ([235]) ≤ (\d+)"
    clauses = re.findall(term + " ∨ " + term, text)
    require(len(clauses) == 10, "Expected ten prime-pair clauses")
    # Pick a true side of each disjunction and take its coordinatewise upper bound.
    vectors = set()
    for bits in product((0, 2), repeat=len(clauses)):
        v = dict.fromkeys("235", 2400)
        for row, i in zip(clauses, bits):
            v[row[i]] = min(v[row[i]], int(row[i+1]))
        vectors.add(tuple(v[p] for p in "235"))
    return vectors


def weighted(source, name, key, offsets, expected, vectors):
    m = vector(source, key)
    body = source.split(f"private def {name} : List Piece := [", 1)[1].split("]", 1)[0]
    pattern = r"⟨(line [0-3]|[abcdefz]),(true|false),(\d+)⟩"
    pieces = [(c, s == "true", int(e)) for c, s, e in re.findall(pattern, body)]
    require(not re.sub(pattern, "", body).replace(",", "").strip(), f"Unknown piece in {name}")
    require(all(e > 0 and (c != "z" or key == "mB") for c, _, e in pieces), "Invalid factor")
    degree = sum(e*(1 if c.startswith("line ") else 2) for c, _, e in pieces)
    loss = sum(2*e for c, _, e in pieces if not c.startswith("line "))
    require(loss <= 64 and max(m) <= 128 and sum(m) <= 600, f"Size constants for {name}")
    for t in range(7):
        for x in range(t+1):
            y = t-x
            hits = sum(e for c, swap, e in pieces
                       if (value(c, y, x) if swap else value(c, x, y)) == 0)
            require(hits >= m[t], f"{name} fails at {(x,y)}")
    worst = max(sum(m[t]*a for t, a in zip(order, v))
                for order in permutations(offsets) for v in vectors)
    gap = (sum(m)-degree)*2400 - worst
    require((degree, sum(m), worst) == expected and gap > 24, f"Weight comparison for {name}")
    print(f"{offsets}: 28 labels, degree {degree}, sum {sum(m)}, cap {worst}, gap {gap} > 24.")


def main(root):
    check_conics((root / "SevenConics.lean").read_text(encoding="utf-8"))
    for modulus, rows in [(5, (2, 3)), (8, (2, 3, 7))]:
        for x, y in product(range(modulus), repeat=2):
            if (x+y) % modulus in rows:
                require(value("z", x, y) % modulus != 0, f"Zero at {(modulus,x,y)}")
    require(7**128 * 60**600 <= 2**4000, "Prime-power factor")
    require(600+64+4000 <= 5000 and 5000*2400 <= 24*524288, "Exponent allowance")
    source = (root / "SevenWeighted.lean").read_text(encoding="utf-8")
    vectors = caps(root)
    weighted(source, "first", "mA", (0,1,4), (350,577,544364), vectors)
    weighted(source, "second", "mB", (0,2,3), (64,107,102536), vectors)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
