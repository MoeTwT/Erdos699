#!/usr/bin/env python3
"""Check the six joint bounds for three consecutive factors in column seven.

Usage: python3 -I -B scripts/verify_seven_ap.py [directory-containing-Lean-files]
All calculations use integers. The prime dividing n−1 is listed first.
"""
from math import prod
from pathlib import Path
import re
import sys


# Each entry specifies the ordered (prime, exponent, level cap) triples,
# followed by the loss of prime exponents in one block of the two forms.
EXPECTED = {
    "atTwo":    (((2, 4, 1629), (3, 1, 1290), (5, 1, 1891)), (0, 0, 0)),
    "atThree":  (((3, 4, 1583), (2, 4, 1741), (5, 1, 1159)), (0, 19, 0)),
    "atThreeB": (((3, 4, 1574), (2, 4, 1743), (5, 1, 1153)), (0, 22, 0)),
    "atThreeC": (((3, 4, 1430), (2, 4, 1804), (5, 1, 1048)), (0, 0, 0)),
    "atFive":   (((5, 2, 1545), (2, 3, 1996), (3, 1, 1055)), (0, 0, 0)),
    "atFiveB":  (((5, 2, 1972), (2, 3, 1715), (3, 1, 907)), (0, 0, 0)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows(source):
    # Strip comments before checking the declaration and its proof together.
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    labels = re.findall(r"\bdef\s+(\w+)\s*:\s*Row\b", text)
    require(sorted(labels) == sorted(EXPECTED), "Missing, duplicate or unexpected Row")
    cost = r"⟨\s*\d+(?:\s*,\s*\d+){4}\s*⟩"
    body = rf"⟨\s*{cost}\s*,\s*{cost}\s*,\s*{cost}(?:\s*,\s*\d+){{10}}\s*⟩"
    rows = {}
    for label in EXPECTED:
        pattern = (rf"\bdef\s+{label}\s*:\s*Row\s*:=\s*({body})\s*"
                   rf"theorem\s+{label}_ok\s*:\s*{label}\.ok\s*:=\s*by\s+decide\s+\+kernel\b")
        matches = re.findall(pattern, text)
        require(len(matches) == 1, f"{label}: malformed row or proof label")
        rows[label] = tuple(map(int, re.findall(r"\d+", matches[0])))
    return rows


def verify_row(label, values):
    costs = [values[k:k+5] for k in (0, 5, 10)]
    x, y, z, M, N, E, G, H, t, L = values[15:]
    expected, losses = EXPECTED[label]
    caps = tuple((p, u, a+b) for p, u, step, a, b in costs)
    require(caps == expected, f"{label}: wrong prime order, base or level cap")

    A, left, right = (p**u for p, u, *_ in costs)
    B = left*right
    require(A == B+1 and 0 < B and A < min(M, N) and E > 0 and H > 1,
            f"{label}: seed arithmetic")
    degrees = (x+z, x+y, x+y)
    actual = tuple(u*d-step for (_, u, step, _, _), d in zip(costs, degrees))
    require(actual == losses and min(actual) >= 0, f"{label}: incorrect block exponents")
    # The square of the middle power is available, but the two side
    # powers occur just once. The approximation uses the height n².
    for (p, u, step, a, b), w in zip(costs, (2, 1, 1)):
        require(p**(4800*step) <= H**(a*w), f"{label}: main height cost at {p}")
        require(p**(2400*(2*step+u)) <= 2**(524288*b*w),
                f"{label}: rounding cost at {p}")

    if L != 1:
        k = x//2
        require(x == 2*k and y == z and min(k, y, t, L) > 0, f"{label}: gain direction")
        U = 4**k * L * k**k * y**y
        V = (k+y)**(k+y)
        require(((k+y+1)*t)**2 * U**t <= V**t and (t+1)**2 * U <= t**2 * V,
                f"{label}: common divisor growth")

    S = L * prod(p**step for p, _, step, _, _ in costs)
    require(M**(x+y+z) <= (M-A)**y * (M-B)**z * E, f"{label}: first form")
    require(B**(x+y) * N**(x+y+z) <= (N-1)**x * (N-A)**y * G, f"{label}: second form")
    require(E*H <= S and G <= S and 2*M**3 <= A*B*H, f"{label}: growth budget")
    require(66*B**2*N**3 * G**t <= A*B * S**t, f"{label}: error term")
    require(H**t <= 2**1048576, f"{label}: starting height")
    return tuple(a+b for _, _, _, a, b in sorted(costs))


def main(root):
    source = (root / "SevenAPConstants.lean").read_text(encoding="utf-8")
    rows = read_rows(source)
    for name, values in rows.items():
        caps = verify_row(name, values)
        print(f"Verified {name} with caps {caps} in prime order (2, 3, 5).")
    print(f"Verified all {len(rows)} joint bounds for column seven.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699"))
