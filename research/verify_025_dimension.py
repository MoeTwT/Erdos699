"""Exact check of a limitation of the interpolation dimension count.

Run from the repository root, optionally giving the directory containing
EightOrdThreeTable.lean as an argument. This test needs only the standard
library. It does not assert the existence of a binomial counterexample.

Write beta_i = WEIGHTS[i]/1000 at the 36 grid points. Given row multiplicities
m_t, remove any collection of lines and conics, with repetition. Each removed
factor contributes at most its degree in beta mass.
Let d be the remaining degree and r_i the remaining multiplicities, truncated
at zero. Suppose the dimension count gives

    sum r_i (r_i + 1) <= d (d + 4).

This includes the ordinary strict dimension test with d(d+3) on the right.
It also includes the symmetric test on symmetric residual data. Off-diagonal
points come in pairs and each diagonal point costs floor((r_i+1)^2/4)
conditions, at least r_i(r_i+1)/4. The symmetric space has dimension
floor((d+2)^2/4), and the test leaves at least one unknown free.

For d >= 2, Cauchy applied to beta and (2*r_i+1) gives

    (2 beta.r + sum beta)^2 <= (sum beta^2) (4 d(d+4) + 36)
                            <= (2 d + sum beta)^2.

The final inequality follows from nonnegative coefficients after setting
d = 2+u. For d = 0, 1 the small integer budget suffices directly. Hence
beta.r <= d. Restoring the removed factors gives

    sum_t (1 - x_t) m_t <= total degree,

where x_t is the profile value assigned to row t, zero on unoccupied rows.
The last check also bounds the degree of a potential exceptional factor
using the plane genus formula. These tests do not address all dependencies
among the imposed equations or other arithmetic estimates.
"""

import itertools
import math
import re
import sys
from collections import Counter
from pathlib import Path

PROFILE = (720000, 710000, 720000, 720000)
ORDERS = ("2015", "5102", "1025")
SCALE = 1000
POINTS = [(i, t - i) for t in range(8) for i in range(t + 1)]
WEIGHTS = (
    290,
    145, 145,
    89, 102, 89,
    245, 255, 255, 245,
    187, 210, 206, 210, 187,
    0, 65, 75, 75, 65, 0,
    44, 134, 210, 224, 210, 134, 44,
    0, 89, 165, 246, 246, 165, 89, 0,
)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_dimension():
    require(len(WEIGHTS) == len(POINTS) == 36, "point count")
    require(min(WEIGHTS) >= 0 and 2 * max(WEIGHTS) <= SCALE, "small degrees")
    # At d=1 each unit of positive residual multiplicity costs at least 2
    # out of the available 5, so at most 2 units can remain.
    for order in ORDERS:
        x = dict(zip(map(int, order), PROFILE))
        for t in range(8):
            mass = sum(w for (i, j), w in zip(POINTS, WEIGHTS) if i + j == t)
            require(mass * 10**6 >= SCALE * (10**6 - x.get(t, 0)), (order, t))

    # Any line containing two or more points is determined by a pair.
    for (a, b), (c, d) in itertools.combinations(POINTS, 2):
        mass = sum(w for (i, j), w in zip(POINTS, WEIGHTS)
                   if (i - a) * (d - b) == (j - b) * (c - a))
        require(mass <= SCALE, ("line", a, b, c, d))
    t, q = sum(WEIGHTS), sum(w * w for w in WEIGHTS)
    # (2*SCALE*d+t)^2 - q*(4*d*(d+4)+36), in increasing powers of u=d-2.
    coefficients = ((4 * SCALE + t)**2 - 84 * q,
                    4 * SCALE * (4 * SCALE + t) - 32 * q,
                    4 * (SCALE**2 - q))
    require(min(coefficients) >= 0, ("dimension", coefficients))
    print("All degrees. Weight sum", t, "squared norm numerator", q,
          "shifted coefficients", coefficients)


def check_conics():
    """Bound the mass on every irreducible conic over characteristic zero.

    A reducible conic is covered by the line test, counting a double line
    twice. An irreducible projective conic over the complex numbers is smooth
    and contains no three collinear points. Four points with this property
    give a pencil of conics spanned by L_ab L_cd and L_ac L_bd, where L_ab
    is the line through a and b. Indeed their four evaluation conditions
    are independent (products of lines can separate each point from the
    other three). The fifth point determines the ratio of the two products.
    """
    require(4 * max(WEIGHTS) <= 2 * SCALE, "at most four points")
    ids = range(len(POINTS))
    lines = {}
    for a, b in itertools.combinations(ids, 2):
        x, y = POINTS[a]
        u, v = POINTS[b]
        lines[a, b] = [(u - x) * (j - y) - (v - y) * (i - x) for i, j in POINTS]
    counts = Counter()
    peak = 0
    for a, b, c, d in itertools.combinations(ids, 4):
        ab, cd = lines[a, b], lines[c, d]
        if not (ab[c] and ab[d] and cd[a] and cd[b]):
            continue
        ac, bd, ad, bc = lines[a, c], lines[b, d], lines[a, d], lines[b, c]
        left = [x*y for x, y in zip(ab, cd)]
        right = [x*y for x, y in zip(ac, bd)]
        for e in range(d + 1, len(POINTS)):
            if not (left[e] and right[e] and ad[e] and bc[e]):
                continue
            # An irreducible conic through these five points has multiplicity
            # one at each of its points. Work only with integer products.
            hits = [i for i in ids if left[i]*right[e] == right[i]*left[e]]
            mass = sum(WEIGHTS[i] for i in hits)
            require(mass <= 2 * SCALE, ("conic", hits, mass))
            peak = max(peak, mass)
            counts[len(hits)] += 1
    # A conic with k grid points occurs once for each five-element subset.
    expected = {5: 148827, 6: 5473, 7: 324, 8: 99}
    require(counts == {k: n * math.comb(k, 5) for k, n in expected.items()}, counts)
    require(peak == 1842, ("conic maximum", peak))
    print("Conic checks", sum(counts.values()), "distinct conics", sum(expected.values()),
          "maximum mass numerator", peak)


def check_large_degrees():
    """For an irreducible curve of degree d, the plane genus formula gives
    sum m_i(m_i-1) <= (d-1)(d-2) at the 36 distinct grid points. Apply
    Cauchy to the weights and (2*m_i-1). For d = 282+u, the difference
    below has positive constant, linear and quadratic coefficients in u.
    """
    t, q = sum(WEIGHTS), sum(w*w for w in WEIGHTS)
    d = 282
    a = 2*SCALE*d - t
    coefficients = (a*a - q*(4*(d-1)*(d-2) + len(POINTS)),
                    4*SCALE*a - q*(8*d-12),
                    4*(SCALE**2 - q))
    require(a > 0 and min(coefficients) > 0, ("genus estimate", coefficients))
    print("Irreducible factors of degree at least", d, "shifted coefficients", coefficients)


def check_rows(paths):
    count = 0
    for file in paths:
        rows = re.findall(r"⟨⟨([01,]+)⟩,\s*⟨([0-9,]+)⟩, (\d+)⟩", file.read_text())
        for weights, caps, bound in rows:
            weights = tuple(map(int, weights.split(",")))
            caps = tuple(map(int, caps.split(",")))
            require(len(weights) == len(caps) == 4, "row dimensions")
            value = sum(w * min(c, x) for w, c, x in zip(weights, caps, PROFILE))
            require(value < int(bound), ("row", file, count, caps))
        count += len(rows)
    require(count == 746, ("upper table size", count))
    print("Truncated upper estimates checked", count)


def peak(x, t):
    x = max(0, x)
    return x - t if x >= 2 * t else (x * x + 4 * t - 1) // (4 * t)


def check_prices(src):
    a, b, c, d = PROFILE
    margins = []
    for name in ("HkPolePrices", "Next25Corners", "Next25Other", "Ord0162Menu"):
        text = (src / ("Eight" + name + ".lean")).read_text()
        for bound, op, parms in re.findall(r"h\w+ : (\d+) ≤ (pairPrice|price25) ([0-9 ]+) x.a", text):
            params = list(map(int, parms.split()))
            if op == "price25":
                u, v, k, h = params
                value = (peak(u*4852030267 - h*1000*a, k*4852030260)
                         + peak(v*4828313739 - h*1000*c, k*4828313736))
            else:
                u, v, z, k, h = params
                value = (peak(u*2079441543 - h*1000*a, k*2079441540)
                         + peak(v*2197224578 - h*1000*b, k*2197224577)
                         + peak(z*1945910150 - h*1000*d, k*1945910149))
            margins.append(value - int(bound))
    require(len(margins) == 27 and min(margins) >= 0, ("determinants", margins))
    print("Determinant price bounds checked", len(margins), "minimum slack", min(margins))


def check_interpolation(src):
    forms = set()
    for path in src.glob("Eight*Poly*.lean"):
        with path.open() as stream:
            text = stream.read(2700)
        weights = re.search(r"def m .*? :=\s*\[([0-9 ,]+)\]", text)
        if not weights:
            continue
        m = tuple(map(int, weights[1].split(",")))
        axis = re.search(r"def (?:axis|A) .*? :=\s*\[([0-9 ,]+)\]", text)
        degree = re.search(r"degree (\d+)", text)
        require(axis and degree and len(m) == 8, ("interpolation header", path))
        e = sum(m) - 2 * sum(map(int, axis[1].split(","))) - int(degree[1])
        forms.add((m, e))
    require(len(forms) >= 80, ("distinct interpolation bounds", len(forms)))
    for order in ORDERS:
        slack = min(sum(m[int(t)] * x for t, x in zip(order, PROFILE)) - e * 10**6
                    for m, e in forms)
        require(slack >= 0, ("interpolation", order, slack))
        print(order, "distinct interpolation bounds checked", len(forms), "minimum slack", slack)


if __name__ == "__main__":
    source = Path("Erdos699")
    table_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else source
    check_dimension()
    check_conics()
    check_large_degrees()
    check_rows([source / "EightOrdTwoTable.lean", table_dir / "EightOrdThreeTable.lean"])
    check_prices(source)
    check_interpolation(source)
