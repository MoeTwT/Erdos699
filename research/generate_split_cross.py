#!/usr/bin/env python3
"""Regenerate nine Lean modules for the 12 ordered pairs between two families.

From the repository root, run
    python3 research/generate_split_cross.py /tmp/erdos699-cross
The output directory is required. No existing file is overwritten.
The reference generation used Python 3.14.5 and python-flint 0.9.0.
Different versions of the integer lattice reduction may pick different
valid coefficients.

Search produces candidates only. Lean checks all Taylor orders, the
coefficient bounds, both endpoint inequalities for every window, and
coverage of all integer parameters from 1650 through 10000.
"""

import argparse
import functools
import itertools
import os
from math import comb, gcd
from pathlib import Path

from flint import fmpz_mat

# Each bit of a mask selects one of 2, 3, 5, 7.  The entries are in
# thousandths.  Closing under partitions recovers the subset values in
# EightSpanCrossProfile and EightTripleWindows (which use millionths).
P = {
    "0612": [
        0,
        700,
        555,
        1330,
        610,
        1475,
        1180,
        0,
        637,
        1350,
        0,
        0,
        1265,
        2100,
        0,
        2720,
    ],
    "0216": [
        0,
        700,
        630,
        1330,
        650,
        1475,
        1180,
        0,
        610,
        1350,
        0,
        0,
        1265,
        2100,
        0,
        2720,
    ],
    "2015": [
        0,
        642,
        612,
        1320,
        584,
        1238,
        1333,
        2045,
        550,
        1283,
        1210,
        1930,
        1279,
        2030,
        1976,
        2754,
    ],
    "5102": [
        0,
        590,
        599,
        1257,
        561,
        1155,
        1365,
        1975,
        596,
        1276,
        1232,
        1923,
        1367,
        1999,
        2067,
        2744,
    ],
    "1025": [
        0,
        634,
        617,
        1358,
        553,
        1205,
        1263,
        2019,
        522,
        1298,
        1209,
        1992,
        1225,
        1992,
        1887,
        2726,
    ],
}
for a in P.values():
    for i in range(16):
        a[i] = max(a[j] + a[i ^ j] for j in range(16) if j & i == j)


def mixed_pairs(x):
    return sorted(
        (i, j)
        for i, j in itertools.product(x, repeat=2)
        if (i[0] == "0") != (j[0] == "0")
    )


def lower_cost(x, y, r, u, v, t):
    return min(
        1000 * (r * P[x][s] + P[x][s & u] + P[x][s & v]) + P[y][15 ^ s] * t
        for s in range(16)
    )


def fits(x, y, r, u, v, t, d):
    return (
        lower_cost(x, y, r, u, v, t)
        >= 1000 * max(1000 * d[i] + (t + 1) * i for i in range(3)) + 2
    )


# Every endpoint test is an affine inequality in t, so the feasible
# integers after t form an interval. Lean independently checks both ends.
def last_covered(x, y, r, u, v, t, d):
    index = t
    h = 10001
    while h > index + 1:
        b = (h + index) // 2
        if fits(x, y, r, u, v, b, d):
            index = b
        else:
            h = b
    return index


def candidates(x, y, t):
    out = []
    for r in range(max(1, t // 1000 - 3), min(11, t // 1000 + 3)):
        for u in range(15):
            for v in range(16):
                if v & u != v:
                    continue
                K = tuple(r + ((u >> i) & 1) + ((v >> i) & 1) for i in range(4))
                d0 = (lower_cost(x, y, r, u, v, t) - 2) // 1000
                a, b, d = [min(25, (d0 - i * (t + 1)) // 1000) for i in range(3)]
                if d < 0 or a + b + d + 3 <= sum(K):
                    continue
                sp = a + b + d + 2 - sum(K)
                for db in range(min(b, sp) + 1):
                    for dd in range(min(d, sp - db) + 1):
                        D = (a, b - db, d - dd)
                        out.append(
                            (last_covered(x, y, r, u, v, t, D), sp - db - dd, D, K)
                        )
    return sorted(out, reverse=True)


# First remove the non-leading variables by integer row operations.
# Only the final three coefficients must be positive. This quick test
# filters the search. The integer witnesses are checked independently.
def primitive(v):
    z = gcd(*v)
    if z <= 1:
        return v
    return [x // z for x in v]


@functools.lru_cache(None)
def positive_leads(x, y, K, D):
    cols = [(j, i) for j, d in enumerate(D) for i in range(d)] + [
        (j, d) for j, d in enumerate(D)
    ]
    A = [
        [
            int(b) ** j * comb(i, index) * int(a) ** (i - index) if i >= index else 0
            for j, i in cols
        ]
        for a, b, k in zip(x, y, K)
        for index in range(k)
    ]
    i = 0
    for c in range(len(cols) - 3):
        z = next((u for u in range(i, len(A)) if A[u][c]), None)
        if z is None:
            continue
        A[i], A[z] = A[z], A[i]
        for u in range(i + 1, len(A)):
            if A[u][c]:
                a, b = A[u][c], A[i][c]
                A[u] = primitive([b * s - a * t for s, t in zip(A[u], A[i])])
        i += 1
    ker = [a[-3:] for a in A[i:] if any(a[-3:])]
    if not ker:
        return True
    a, b, c = ker[0]
    if min(a, b, c) >= 0 or max(a, b, c) <= 0:
        return False
    for d, e, f in ker[1:]:
        v = [b * f - c * e, c * d - a * f, a * e - b * d]
        if any(v):
            return (min(v) > 0 or max(v) < 0) and all(
                sum(k * index for k, index in zip(s, v)) == 0 for s in ker
            )
    return True


def witness(x, y, K, D):
    # Rows are the four sets of Taylor coefficients. Take the full integer
    # kernel, then try short basis vectors and their small combinations.
    cols = [(j, i) for j, d in enumerate(D) for i in range(d + 1)]
    A = [
        [
            int(b) ** j * comb(i, index) * int(a) ** (i - index) if i >= index else 0
            for j, i in cols
        ]
        for a, b, k in zip(x, y, K)
        for index in range(k)
    ]
    H, T = fmpz_mat(A).transpose().hnf(transform=True)
    kernel = [list(map(int, u)) for h, u in zip(H.tolist(), T.tolist()) if not any(h)]
    if not kernel:
        return None
    short = fmpz_mat(kernel).lll().tolist()
    vs = [list(map(int, row)) for row in short]
    tops = [cols.index((j, d)) for j, d in enumerate(D)]

    def verify(v):
        if all(v[i] < 0 for i in tops):
            v = [-a for a in v]
        if any(v[i] <= 0 for i in tops) or max(map(abs, v)) > 2**100:
            return None
        if any(sum(k * index for k, index in zip(row, v)) != 0 for row in A):
            raise ValueError("nonzero Taylor coefficient")
        return [v[: tops[0] + 1], v[tops[0] + 1 : tops[1] + 1], v[tops[1] + 1 :]]

    for v in vs:
        h = verify(v)
        if h:
            return h
    for m in (1, 2, 5, 12):
        if len(vs) > 4 and m > 1:
            break
        if len(vs) > 7:
            break
        for coeff in itertools.product(range(-m, m + 1), repeat=len(vs)):
            if not any(coeff) or next(c for c in coeff if c) < 0:
                continue
            if not (
                all(sum(c * v[i] for c, v in zip(coeff, vs)) > 0 for i in tops)
                or all(sum(c * v[i] for c, v in zip(coeff, vs)) < 0 for i in tops)
            ):
                continue
            h = verify(
                [sum(c * v[i] for c, v in zip(coeff, vs)) for i in range(len(cols))]
            )
            if h:
                return h
    return None


# Prefer the longest interval for which all coefficients fit within
# the existing bound of 2^100. Adjacent intervals have consecutive ends.
def cover(x, y):
    t = 1650
    hits = []
    while t <= 10000:
        for endpt, _, D, K in candidates(x, y, t):
            if not positive_leads(x, y, K, D):
                continue
            h = witness(x, y, K, D)
            if h:
                break
        else:
            raise RuntimeError((x, y, t))
        r = min(K)
        u = sum(1 << i for i in range(4) if K[i] > r)
        v = sum(1 << i for i in range(4) if K[i] > r + 1)
        if not (fits(x, y, r, u, v, t, D) and fits(x, y, r, u, v, endpt, D)):
            raise ValueError(f"invalid endpoints for {x}/{y}: {t} to {endpt}")
        hits.append((t, endpt, K, D, r, u, v, h))
        t = endpt + 1
    return hits


def quad(x):
    return "⟨" + ",".join(map(str, x)) + "⟩"


def mark(u):
    return quad(["true" if u & (1 << i) else "false" for i in range(4)])


def coefficient_list(V):
    ls = ["["]
    for i, b in enumerate(V):
        s = str(b) + ("," if i < len(V) - 1 else "]")
        if len(ls[-1]) + len(s) > 99:
            ls.append(" ")
        ls[-1] += s
    return "\n    ".join(ls)


def header(imports, title):
    return (
        "module\n\n"
        + imports
        + "\n\n/-!\n# "
        + title
        + """\n-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Abs Polynomial

set_option Elab.async false
set_option maxHeartbeats 6500000

"""
    )


def generate():
    modules = {}

    def write(name, text):
        modules[name + ".lean"] = text + "end Erdos699.Peaks.Eight.ShortSpan.Three\n"

    groups = ["A", "B", "C", "D"]
    pairs = mixed_pairs(P)
    for g in range(4):
        sub = pairs[3 * g : 3 * g + 3]
        name = "EightSplitCrossForms" + groups[g]
        f = header(
            "public import Erdos699.EightTripleForms\nimport all Erdos699.EightTripleForms",
            "Quadratic forms for mixed pairs, group " + groups[g],
        )
        windows = []
        for x, y in sub:
            entries = cover(x, y)
            bits = max(abs(b).bit_length() for e in entries for a in e[-1] for b in a)
            print(
                f"{x} to {y}: {len(entries)} windows, up to {bits} bits per coefficient"
            )
            windows.append((x, y, entries))
            for i, (index, h, K, d, r, u, v, H) in enumerate(entries):
                a, b, c = d
                f += f"theorem mixedForm{x}_{y}_{i} :\n    FormData {quad(x)} {quad(y)} {quad(K)} {a} {b} {c} := by\n  apply checkForm\n"
                f += "".join("    " + coefficient_list(z) + "\n" for z in H)
                f += "  all_goals decide +kernel\n\n"
        write(name, f)
        w = header(
            "public import Erdos699."
            + name
            + "\npublic import Erdos699.EightSpanCrossProfile",
            "Mixed placement windows, group " + groups[g],
        )
        for x, y, entries in windows:
            for i, (index, h, K, d, r, u, v, H) in enumerate(entries):
                w += f"private theorem mixedWindow{x}_{y}_{i} {{t : ℕ}} (hl : {index} ≤ t) (hr : t ≤ {h}) :\n"
                w += f"    Blocked {quad(x)} {quad(y)} sums{x} sums{y} t := by\n"
                w += f"  exact block {index} {h} {r} {mark(u)} {mark(v)}\n"
                w += f"    mixedForm{x}_{y}_{i} rfl (by decide) (by decide +kernel) hl hr\n\n"
            w += f"theorem mixedCover{x}_{y} {{t : ℕ}} (hl : 1650 ≤ t) (hr : t ≤ 10000) :\n"
            w += f"    Blocked {quad(x)} {quad(y)} sums{x} sums{y} t := by\n"
            for i, (index, h, *_) in enumerate(entries[:-1]):
                w += f"  by_cases h{i} : t ≤ {h}\n  · exact mixedWindow{x}_{y}_{i} (by omega) h{i}\n"
            w += f"  exact mixedWindow{x}_{y}_{len(entries) - 1} (by omega) hr\n\n"
        write("EightSplitCrossWindows" + groups[g], w)
    c = header(
        "\n".join("public import Erdos699.EightSplitCrossWindows" + g for g in groups),
        "All twelve mixed orders in the middle interval",
    )
    c += """theorem cross_middle {x y : Quad} {t : ℕ} (hc : Cross x y) (hl : 1650 ≤ t) (hu : t ≤ 10000) :
    Blocked x y (crossTable x) (crossTable y) t := by
  rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
  · rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl|rfl
"""
    tri = ["2015", "5102", "1025"]
    duo = ["0612", "0216"]
    for x in duo:
        for y in tri:
            c += f"    · exact mixedCover{x}_{y} hl hu\n"
    c += "  · rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl\n"
    for x in tri:
        for y in duo:
            c += f"    · exact mixedCover{x}_{y} hl hu\n"
    write("EightSplitCrossMiddle", c + "\n")
    return modules


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "output_dir", type=Path, help="directory for the nine .lean files"
    )
    output = parser.parse_args().output_dir
    try:
        output.mkdir(parents=True, exist_ok=True)
        modules = generate()
        # Check all target names before writing. Exclusive creation also
        # protects against a file appearing after this check.
        for name in modules:
            if os.path.lexists(output / name):
                parser.error(f"output already exists: {output / name}")
        for name, source in modules.items():
            with (output / name).open("x", encoding="utf-8", newline="\n") as stream:
                stream.write(source)
    except OSError as error:
        parser.error(str(error))
    print(f"Wrote {len(modules)} Lean modules to {output}")


if __name__ == "__main__":
    main()
