"""Emit a Lean certificate excluding a quartic with nonzero Y^4 coefficient.

Run with no arguments for a single 17-point example, or supply decimal
labels 10*t+s. Use --modular for a left inverse modulo 65521 instead of
the smaller exact integer certificate. Add --origin to omit the zero
point and use the fourteen columns in the support enumerator's order.
Redirect stdout to a Lean file and compile it with the project imports.
The two certificates are independently checked by the Lean kernel.
Failure to find a certificate does not imply the existence of a curve.
No grid classification or coverage claim is made here.
"""

from argparse import ArgumentParser
from math import gcd

EXAMPLE = [0, 10, 21, 30, 31, 33, 40, 42, 43, 52, 61, 62, 64, 66, 72, 73, 75]
P = 65521


def matrix(points):
    """The order of columns is exactly Quartic025.Box.mono."""
    powers = [(i, j) for j in range(4, -1, -1) for i in range(4 - j, -1, -1)]
    return [[t**i * s**j for i, j in powers] for t, s in points]


def augmented(rows):
    n = len(rows)
    return [row[:] + [int(r == i) for i in range(n)] for r, row in enumerate(rows)]


def weights(rows):
    """Eliminate the other fourteen monomials over the rationals."""
    a = augmented(rows)
    k = 0
    for j in range(1, 15):
        h = next((r for r in range(k, len(a)) if a[r][j]), None)
        if h is None:
            continue
        a[k], a[h] = a[h], a[k]
        for r in range(k + 1, len(a)):
            if not a[r][j]:
                continue
            z = [a[k][j] * x - a[r][j] * y for x, y in zip(a[r], a[k], strict=True)]
            g = gcd(*z) or 1
            a[r] = [v // g for v in z]
        k += 1
    h = next((r for r in range(k, len(a)) if a[r][0]), None)
    if h is None:
        raise ValueError("the other columns do not separate the leading coefficient")
    w = a[h][15:]
    sums = [sum(row[j] * v for row, v in zip(rows, w, strict=True)) for j in range(15)]
    if not sums[0] or any(sums[1:]):
        raise ValueError("invalid integer witness")
    return w


def inverse(rows):
    """Compute B with BA = I mod P, allowing more than 15 input rows."""
    a = augmented(rows)
    for j in range(15):
        h = next((r for r in range(j, len(a)) if a[r][j] % P), None)
        if h is None:
            raise ValueError("the matrix has no left inverse modulo 65521")
        a[j], a[h] = a[h], a[j]
        inv = pow(a[j][j], -1, P)
        a[j] = [x * inv % P for x in a[j]]
        for r in range(len(a)):
            if r != j:
                a[r] = [(x - a[r][j] * y) % P for x, y in zip(a[r], a[j], strict=True)]
    b = [row[15:] for row in a[:15]]
    for i in range(15):
        for j in range(15):
            z = sum(row[j] * v for row, v in zip(rows, b[i], strict=True))
            if z % P != int(i == j):
                raise ValueError("invalid modular witness")
    return b


def vector(items):
    return "![" + ",".join(map(str, items)) + "]"


def emit(points, modular, origin):
    a = matrix(points)
    cert = inverse(a) if modular else weights(a)
    if origin:
        # Restrict the certificate to the nonconstant columns. The origin
        # has zero entries there, so its weight can be dropped in every row.
        keep = [i for i, point in enumerate(points) if point != (0, 0)]
        points = [points[i] for i in keep]
        if modular:
            order = [13, 9, 12, 8, 5, 11, 7, 4, 2, 10, 6, 3, 1, 0]
            cert = [[cert[j][i] for i in keep] for j in order]
        else:
            cert = [cert[i] for i in keep]
    dep = "Fourteen" if origin else "Quartic"
    print(f"""module

import Erdos699.Eight025Modular{dep}

namespace Erdos699.Peaks.Eight.Quartic025
open Modular025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
""")
    print(f"private def pts : Fin {len(points)} → ℕ × ℕ :=\n  {vector(points)}\n")
    if modular:
        print(f"private def B : Fin {len(cert)} → Fin {len(points)} → ℤ :=")
        print("  ![" + ",\n    ".join(map(vector, cert)) + "]\n")
    else:
        print(f"private def w : Fin {len(points)} → ℤ :=\n  {vector(cert)}\n")
    print("example {P : Poly} (hk : P.k ≠ 0)")
    if origin:
        print("    (h0 : P.val 0 0 = 0)")
    print("    (hz : ∀ r, P.val (pts r).1 (pts r).2 = 0) : False := by")
    if origin and modular:
        print(f"  apply Poly.no_vanishing14 (points:=pts) (p:={P}) (by decide)")
        print("    (full_of_check (B:=B) _) hk h0 hz")
    elif origin:
        print("  apply Poly.no_vanishing14_of_weights (points:=pts) (w:=w) _ hk h0 hz")
    elif modular:
        print(f"  apply Poly.no_vanishing_of_check (points:=pts) (B:=B) (p:={P}) (by decide) _ hk hz")
    else:
        print("  apply Poly.no_vanishing_of_weights (points:=pts) (w:=w) _ hk hz")
    print("  decide +kernel\n\nend Erdos699.Peaks.Eight.Quartic025")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--modular", action="store_true")
    parser.add_argument("--origin", action="store_true")
    parser.add_argument("labels", nargs="*", type=int, default=EXAMPLE)
    args = parser.parse_args()
    data = [divmod(z, 10) for z in args.labels]
    if any(not 0 <= s <= t <= 7 for t, s in data):
        parser.error("expected an integer 10*t+s with 0 <= s <= t <= 7")
    if args.origin and (0, 0) not in data:
        parser.error("--origin requires label 0 among the prescribed points")
    emit(data, args.modular, args.origin)
