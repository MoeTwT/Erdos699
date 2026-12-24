#!/usr/bin/env python3
"""Replay the thirteen unequal-direction Padé estimates for the seventh column.

Usage: python3 scripts/verify_seven_ratio.py [directory-containing-Lean-files]

This checks the factorial-ratio certificates directly. The equal-direction
coefficient test in verify_ten.py is not applicable to these thirteen rows.
All comparisons are made with integers or exact rational numbers.
"""
from ast import literal_eval
from fractions import Fraction
from math import prod
from pathlib import Path
import re
import sys


# The declared direction, ordered primes and bounds must agree with each row.
EXPECTED = {
    "ratio_2068_1749": ("row_2068_1749", (60, 120, 84), (3, 1749, 2, 2068)),
    "ratio_2086_1720": ("row_2086_1720", (114, 240, 162), (3, 1720, 2, 2086)),
    "ratio_2161_1713": ("row_2161_1713", (96, 192, 120), (3, 1713, 2, 2161)),
    "ratio_1407_2303": ("row_1407_2303", (36, 44, 88), (3, 2303, 2, 1407)),
    "ratio_1613_2175": ("row_1613_2175", (120, 162, 240), (3, 2175, 2, 1613)),
    "ratio_2134_1739": ("row_2134_1739", (32, 64, 42), (3, 1739, 2, 2134)),
    "ratio_2176_1686": ("row_2176_1686", (60, 120, 72), (3, 1686, 2, 2176)),
    "ratio_2232_1522": ("row_2232_1522", (36, 88, 44), (3, 1522, 2, 2232)),
    "ratio32a": ("row32a", (60, 120, 90), (3, 1768, 2, 2007)),
    "ratio32b": ("row32b", (81, 162, 117), (3, 1756, 2, 2039)),
    "ratio53a": ("row53a", (15, 18, 23), (5, 1727, 3, 1792)),
    "ratio53b": ("row53b", (22, 28, 34), (5, 1685, 3, 1798)),
    "ratio53c": ("row53c", (18, 23, 27), (5, 1671, 3, 1819)),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def match(pattern, text):
    hits = re.findall(pattern, text, re.S)
    require(len(hits) == 1, f"Expected exactly one match for {pattern!r}")
    return hits[0]


def read_certificate(text, theorem, row_name):
    row_text = match(rf"private def {row_name} : Peaks\.Ten\.Row :=\s*⟨([\s,0-9]+)⟩", text)
    row = tuple(map(int, row_text.split(",")))
    require(len(row) == 23, f"Malformed row {row_name}")
    body = match(rf"theorem {theorem}\b(.*?)(?:\n\n|\Z)", text)
    level = r"Peaks\.Ten\.level n (?:i|7) (\d+) ≤ (\d+)"
    caps = tuple(map(int, match(level + r"\s*∨\s*" + level, body)))
    require("2^524288 ≤ n" in body, f"Wrong height threshold for {theorem}")
    num, den = match(rf"checked hn {row_name}\s+(\[[\d, ]+\])\s+(\[[\d, ]+\])", body)
    return row, literal_eval(num), literal_eval(den), caps


def verify_floor_ratio(num, den, xyz, t, gain):
    require(min(num + den + list(xyz)) > 0 and sum(num) == sum(den), "Unbalanced quotient")
    # On [0,1), all floor functions are constant between consecutive jumps.
    # Include BOTH sides' jumps and verify each constant piece at its left end.
    points = {Fraction(i, v) for v in set(num + den + list(xyz) + [sum(xyz)])
              for i in range(v)}
    for point in points:
        i, k = point.numerator, point.denominator
        floor_gain = sum(a*i//k for a in num) - sum(b*i//k for b in den)
        carries = sum(i*d % k for d in xyz) // k
        require(2*floor_gain <= carries, f"Carry bound fails at {point}")
    # The denominator pays for the shift in the second Padé degree.
    k = max(xyz[1], sum(den)) + 1
    d = 1 + len(den)
    a = prod(b**b for b in den) * gain
    b = prod(u**u for u in num)
    require(t > 0 and gain > 0 and (k*t)**d * a**t <= b**t, "Initial growth bound")
    require((t+1)**d * a <= t**d * b, "Growth induction step")
    return len(points)


def verify_row(row, num, den, caps, directions, expected):
    p, q, u, v, A, B, D, P, Q, x, y, z, M, N, E, G, H, t, gain, a, b, c, d = row
    require((x, y, z) == directions, "Incorrect Padé direction")
    require((p, a+b, q, c+d) == caps == expected, "Incorrect ordered cap")
    count = verify_floor_ratio(num, den, directions, t, gain)
    require(P == p**u and Q == q**v and A % P == 0 and B % Q == 0, "Prime powers")
    require(A == B+D and min(B, D, E) > 0 and H > 1 and A < min(M, N), "Seed arithmetic")
    S = P**(x+z) * Q**(x+y) * gain
    require(D**(y+z) * M**(x+y+z) <= (M-A)**y * (M-B)**z * E, "First generating function")
    require(B**(x+y) * N**(x+y+z) <= (N-D)**x * (N-A)**y * G, "Second generating function")
    require(E*H <= S and G <= S, "Exponential decay")
    require(2*D**2 * M**3 <= P*Q*H and 66*B**2 * N**3 * G**t <= P*Q * S**t,
            "Padé error terms")
    require(H**t <= 2**524288, "Starting height")
    for base, degree, extra, main, correction in ((P, x+z, 1, a, b), (Q, x+y, 2, c, d)):
        require(base**(2400*degree) <= H**main, "Principal height cost")
        require(base**(2400*(2*degree+extra)) <= 2**(524288*correction), "Rounding cost")
    return count


def main(root):
    total = 0
    for theorem, (row_name, xyz, expected) in EXPECTED.items():
        if theorem in {"ratio_2068_1749", "ratio_2086_1720", "ratio_2161_1713"}:
            name = "SevenRatioFinal"
        elif theorem.startswith("ratio_"):
            name = "SevenRatioGap"
        elif theorem.startswith("ratio32"):
            name = "SevenRatioMore"
        else:
            name = "SevenRatioFive"
        text = (root / f"{name}.lean").read_text(encoding="utf-8")
        cert = read_certificate(text, theorem, row_name)
        count = verify_row(*cert, xyz, expected)
        total += count
        print(f"Verified {theorem} at {xyz}, gain {cert[0][18]}, {count} floor intervals.")
    print(f"Verified {len(EXPECTED)} asymmetric Padé rows and {total} floor intervals.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
