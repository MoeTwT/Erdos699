"""Exact check of a limitation of the interpolation dimension count.

Run from the repository root, optionally giving the directory containing
EightOrdThreeTable.lean as an argument. This test needs only the standard
library. The original test point is excluded by a projected pair inequality.
Two replacement points below distinguish the two sides of that inequality.
None of these tests asserts the existence of a binomial counterexample.

Write beta_i = weights[i]/scale at the 36 grid points. Given row multiplicities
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
LEFT = (720000, 706578, 720000, 720000)
RIGHT = (720000, 710000, 713857, 720000)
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


def check_dimension(profile, orders, weights, scale=SCALE):
    require(len(weights) == len(POINTS) == 36, "point count")
    require(min(weights) >= 0 and 2 * max(weights) <= scale, "small degrees")
    # At d=1 each unit of positive residual multiplicity costs at least 2
    # out of the available 5, so at most 2 units can remain.
    for order in orders:
        x = dict(zip(map(int, order), profile))
        for t in range(8):
            mass = sum(w for (i, j), w in zip(POINTS, weights) if i + j == t)
            require(mass * 10**6 >= scale * (10**6 - x.get(t, 0)), (order, t))

    # Any line containing two or more points is determined by a pair.
    for (a, b), (c, d) in itertools.combinations(POINTS, 2):
        mass = sum(w for (i, j), w in zip(POINTS, weights)
                   if (i - a) * (d - b) == (j - b) * (c - a))
        require(mass <= scale, ("line", a, b, c, d))
    t, q = sum(weights), sum(w * w for w in weights)
    # (2*scale*d+t)^2 - q*(4*d*(d+4)+36), in increasing powers of u=d-2.
    coefficients = ((4 * scale + t)**2 - 84 * q,
                    4 * scale * (4 * scale + t) - 32 * q,
                    4 * (scale**2 - q))
    require(min(coefficients) >= 0, ("dimension", coefficients))
    print("All degrees. Weight sum", t, "squared norm numerator", q,
          "shifted coefficients", coefficients)


def degree_66_witness(src):
    """Check that the two Lean examples use exactly the same multiplicities."""
    def read(file, theorem):
        text = (src / file).read_text(encoding="utf-8").split("theorem " + theorem, 1)[1]
        vector = re.search(r"refine\s+⟨!\[([0-9,\s]+)\]", text)
        require(vector, ("missing witness", file))
        return tuple(map(int, vector[1].split(",")))

    orders = read("JetCeiling.lean", "ceilingB_sharp")
    require(orders == read("JetBoundary.lean", "simultaneous_66"), "different witnesses")
    require(len(orders) == 36 and sum(m*(m-1) for m in orders) == 65*64, "genus budget")
    return orders


def check_conics(orders):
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
    # A line through two points is uniquely determined by its incidence set.
    line_sets = {tuple(i for i in ids if not values[i]) for values in lines.values()}
    masses = [sum(orders[i] for i in hits) for hits in line_sets]
    require(len(masses) == 294 and max(masses) == 66 and masses.count(66) == 12,
            "degree-66 line test")
    require(4 * max(orders) < 126, "degree-66 conics through at most four points")
    conic_maximizers = set()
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
            total = sum(orders[i] for i in hits)
            require(total <= 126, ("degree-66 conic", hits, total))
            if total == 126:
                conic_maximizers.add(tuple(hits))
            counts[len(hits)] += 1
    # A conic with k grid points occurs once for each five-element subset.
    expected = {5: 148827, 6: 5473, 7: 324, 8: 99}
    require(counts == {k: n * math.comb(k, 5) for k, n in expected.items()}, counts)
    require(peak == 1842, ("conic maximum", peak))
    # Five points in this position determine the conic uniquely.
    circle = tuple(i for i, (x, y) in enumerate(POINTS) if x*x+y*y-5*x-5*y+10 == 0)
    require(len(circle) == 8 and conic_maximizers == {circle}, "degree-66 conic maximum")
    print("Degree-66 witness. Lines", len(masses), "maximum", max(masses),
          "tight", masses.count(66), "unique conic maximum 126 on", circle)
    print("Conic checks", sum(counts.values()), "distinct conics", sum(expected.values()),
          "maximum mass numerator", peak)


def check_boundary(src):
    """Check the optimized weight vectors independently of the line certificates."""
    text = (src / "JetBoundary.lean").read_text(encoding="utf-8")
    for name, profile, orders, scale in [
        ("weightsL", LEFT, ("2015", "1025"), 500000),
        ("weightsL1", LEFT, ("5102",), 1000000),
        ("weightsR0", RIGHT, ("2015",), 50000),
        ("weightsR1", RIGHT, ("5102",), 50000),
        ("weightsR2", RIGHT, ("1025",), 50000),
    ]:
        match = re.search(rf"\bdef\s+{name}\s*:\s*Fin\s+36\s*→\s*ℕ\s*:=\s*!\[([0-9,\s]+)\]", text)
        require(match, ("missing weights", name))
        weights = tuple(map(int, match[1].strip().rstrip(",").split(",")))
        # An irreducible conic is smooth. Each point raises its mass by at
        # most the positive part of the weight change in the new units.
        factor = scale // SCALE
        increase = sum(max(0, a - factor*b) for a, b in zip(weights, WEIGHTS, strict=True))
        bound = 1842*factor + increase
        require(scale == SCALE*factor and bound <= 2*scale, ("conic transfer", name, bound))
        print(name, "orders", orders, "conic mass at most", bound, "at scale", scale)
        check_dimension(profile, orders, weights, scale)


def check_large_degrees(weights, d):
    """For an irreducible curve of degree d, the plane genus formula gives
    sum m_i(m_i-1) <= (d-1)(d-2) at the 36 distinct grid points. Apply
    Cauchy to the weights and (2*m_i-1). A strict integral excess gives
    sum w_i*m_i >= SCALE*d + 1. After shifting d by u, the difference
    below has positive constant, linear and quadratic coefficients in u.
    """
    t, q = sum(weights), sum(w*w for w in weights)
    a = 2*SCALE*d + 2 - t
    coefficients = (a*a - q*(4*(d-1)*(d-2) + len(POINTS)),
                    4*SCALE*a - q*(8*d-12),
                    4*(SCALE**2 - q))
    require(a > 0 and min(coefficients) > 0, ("genus estimate", coefficients))
    print("Irreducible factors of degree at least", d, "shifted coefficients", coefficients)


def check_rows(paths, profile):
    count = 0
    for file in paths:
        rows = re.findall(r"⟨⟨([01,]+)⟩,\s*⟨([0-9,]+)⟩, (\d+)⟩", file.read_text())
        for weights, caps, bound in rows:
            weights = tuple(map(int, weights.split(",")))
            caps = tuple(map(int, caps.split(",")))
            require(len(weights) == len(caps) == 4, "row dimensions")
            value = sum(w * min(c, x) for w, c, x in zip(weights, caps, profile))
            require(value < int(bound), ("row", file, count, caps))
        count += len(rows)
    require(count == 746, ("upper table size", count))
    print("Truncated upper estimates checked", count)


def peak(x, t):
    x = max(0, x)
    return x - t if x >= 2 * t else (x * x + 4 * t - 1) // (4 * t)


def check_prices(src, profile):
    a, b, c, d = profile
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


def check_interpolation(src, profile):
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
        slack = min(sum(m[int(t)] * x for t, x in zip(order, profile)) - e * 10**6
                    for m, e in forms)
        require(slack >= 0, ("interpolation", order, slack))
        print(order, "distinct interpolation bounds checked", len(forms), "minimum slack", slack)


def projected_cuts(src):
    """Read the disjunctions used by ProjectedPowers.window_cut."""
    text = (src / "ProjectedPowers.lean").read_text()
    data = text.split("def edges : List Fourteen.Edge := [", 1)[1].split("]", 1)[0]
    cuts = [tuple(map(int, row)) for row in re.findall(
        r"\((\d+),(\d+),(\d+),(\d+)\)", data)]
    require(len(cuts) == 143 and len(set(cuts)) == 143, "projected cut list")
    return cuts


def violations(cuts, profile):
    x = dict(zip((2, 3, 5, 7), profile, strict=True))
    return [(p, q, a, b) for p, q, a, b in cuts
            if x[p] > max(0, a-1) and x[q] > max(0, b-1)]


if __name__ == "__main__":
    source = Path("Erdos699")
    table_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else source
    cuts = projected_cuts(source)
    check_conics(degree_66_witness(source))
    check_boundary(source)
    # Only the origin gains weight. Every irreducible conic is smooth,
    # so its mass numerator increases by at most four from at most 1842.
    adjusted = (294, 140, 140, *WEIGHTS[3:])
    increase = sum(max(0, a-b) for a, b in zip(adjusted, WEIGHTS, strict=True))
    require(1842 + increase <= 2 * SCALE, "adjusted conic bound")
    for profile, orders, weights, start, excluded in [
        (PROFILE, ORDERS, WEIGHTS, 281, [(3, 5, 706579, 713858)]),
        (LEFT, ("2015", "1025"), adjusted, 264, []),
        (RIGHT, ("2015", "5102"), WEIGHTS, 281, []),
    ]:
        bad = violations(cuts, profile)
        require(bad == excluded, ("projected cuts", profile, bad))
        print("Profile", profile, "failed cuts", bad, "dimension test for", orders)
        check_dimension(profile, orders, weights)
        check_large_degrees(weights, start)
        check_rows([source / "EightOrdTwoTable.lean", table_dir / "EightOrdThreeTable.lean"], profile)
        check_prices(source, profile)
        check_interpolation(source, profile)
