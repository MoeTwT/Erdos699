"""A symmetric degree-46 obstruction to the saturated-line tests for 5102.

Run with python3 research/verify_5102_moments.py. Only the standard library
is needed. The order of the four depths is 2, 3, 5, 7. Points are ordered
by increasing x+y, then increasing x.

The candidate M saturates the numerical genus inequality. Every line
and conic satisfies the corresponding Bezout bound. Each direction has at
most two saturated lines. Hence a first moment can be affine on all the
saturated lines in that direction. A second moment can be quadratic there,
and the same observation applies to every higher moment separately.

Adding the lines X=k and Y=k with multiplicity AXIS[k] gives degree 172.
The row minima have weighted sum 172.0817 at the test depths. Thus the
numerical tests above alone cannot prove a bound of one for this profile.
This is a limitation of those tests. The final rank check proves that no
nonzero plane polynomial of degree at most 46 in characteristic zero
actually realizes M.
"""

from collections import Counter
from itertools import combinations
from math import comb

POINTS = tuple((x, t-x) for t in range(8) for x in range(t+1))
DEGREE = 46
M = (
    15,
    8, 8,
    3, 5, 3,
    11, 12, 12, 11,
    9, 9, 8, 9, 9,
    0, 4, 2, 2, 4, 0,
    0, 6, 11, 10, 11, 6, 0,
    0, 2, 7, 13, 13, 7, 2, 0,
)
AXIS = (25, 18, 13, 7, 0, 0, 0, 0)
PROFILE = (720000, 709300, 713600, 720000)
SCALE = 10**6


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_multiplicities():
    require(len(POINTS) == len(M), "one multiplicity per point")
    by_point = dict(zip(POINTS, M))
    require(len(M) == 36 and min(M) >= 0, "multiplicities")
    require(all(by_point[x, y] == by_point[y, x] for x, y in POINTS), "symmetry")
    cost = sum(m*(m-1) for m in M)
    require(cost == (DEGREE-1)*(DEGREE-2) == 1980, "genus inequality")
    print("Symmetric degree", DEGREE, "genus cost", cost)


def check_lines_and_conics():
    ids = range(len(POINTS))
    lines = {}
    for a, b in combinations(ids, 2):
        x, y = POINTS[a]
        u, v = POINTS[b]
        lines[a, b] = tuple((u-x)*(j-y) - (v-y)*(i-x) for i, j in POINTS)

    # A line with zero or one grid point is automatically strictly below 46.
    require(max(M) < DEGREE, "line through at most one point")
    incidences = {tuple(i for i in ids if not line[i]) for line in lines.values()}
    masses = {hit: sum(M[i] for i in hit) for hit in incidences}
    require(len(masses) == 294 and max(masses.values()) == DEGREE, "line maximum")
    tight = {hit for hit, mass in masses.items() if mass == DEGREE}
    expected = {
        tuple(i for i, (x, y) in enumerate(POINTS) if (x, y, x+y)[k] == t)
        for k, t in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 3))
    }
    require(tight == expected, "saturated lines")
    print("Checked 294 lines. Exactly X=0, X=1, Y=0, Y=1, X+Y=3 are saturated.")

    # Reducible conics follow from the line bounds. An irreducible conic
    # over the algebraic closure is smooth and has no collinear triple.
    # Four points a,b,c,d in this position determine the pencil spanned by
    # L_ab L_cd and L_ac L_bd. A fifth point fixes the ratio of coefficients.
    require(4*max(M) < 2*DEGREE, "conics through at most four points")
    counts = Counter()
    peak = 0
    for a, b, c, d in combinations(ids, 4):
        ab, cd = lines[a, b], lines[c, d]
        if not (ab[c] and ab[d] and cd[a] and cd[b]):
            continue
        ac, bd = lines[a, c], lines[b, d]
        ad, bc = lines[a, d], lines[b, c]
        left = tuple(x*y for x, y in zip(ab, cd))
        right = tuple(x*y for x, y in zip(ac, bd))
        for e in range(d+1, len(POINTS)):
            if not (left[e] and right[e] and ad[e] and bc[e]):
                continue
            hit = [i for i in ids if left[i]*right[e] == right[i]*left[e]]
            counts[len(hit)] += 1
            peak = max(peak, sum(M[i] for i in hit))
    # Every conic with k grid points occurs once per choice of five points.
    distinct = {5: 148827, 6: 5473, 7: 324, 8: 99}
    require(counts == {k: count*comb(k, 5) for k, count in distinct.items()}, counts)
    require(peak == 90 < 2*DEGREE, "irreducible conic maximum")
    print("Checked", sum(distinct.values()), "irreducible conics. Maximum mass", peak)


def check_weight():
    total = DEGREE + 2*sum(AXIS)
    rows = [
        min(m + AXIS[x] + AXIS[y] for (x, y), m in zip(POINTS, M) if x+y == t)
        for t in range(8)
    ]
    require(total == 172 and rows == [65, 51, 41, 43, 34, 22, 24, 20], "row minima")
    require(len(PROFILE) == 4, "one depth per prime")
    depths = dict(zip((5, 1, 0, 2), PROFILE))
    score = sum((SCALE-depths.get(t, 0))*r for t, r in enumerate(rows))
    require(score == 172081700 > SCALE*total, "strict numerical excess")
    print("Product degree", total, "row minima", rows, "score", score, "/", SCALE)


def rank_mod_seven(rows):
    """Gaussian elimination with one byte per entry, using little memory.

    Each stored row has seven precomputed multiples. At a pivot choose the
    multiple that cancels the leading entry of the incoming row. Both byte
    values lie between 0 and 6, so integer addition causes no carry between
    bytes. The translation table then reduces each byte separately modulo 7.
    """
    tables = [bytes(k*i % 7 for i in range(256)) for k in range(7)]
    pivots = {}
    for row in rows:
        row = row.lstrip(b"\x00")
        while row:
            size = len(row)
            if size not in pivots:
                inverse = pow(row[0], -1, 7)
                pivots[size] = tuple(
                    int.from_bytes(row.translate(tables[-k*inverse % 7]), "big")
                    for k in range(7)
                )
                break
            result = int.from_bytes(row, "big") + pivots[size][row[0]]
            row = result.to_bytes(size, "big").translate(tables[1]).lstrip(b"\x00")
    return len(pivots)


def check_rank():
    # The (r,s) row records the coefficient of U^r V^s in
    # (x+U)^i (y+V)^j. No factorials are divided out in characteristic 7.
    monomials = [(i, t-i) for t in range(DEGREE+1) for i in range(t+1)]
    powers = [
        [[comb(i, r)*pow(x, i-r, 7) % 7 if i >= r else 0 for i in range(DEGREE+1)]
         for r in range(max(M))]
        for x in range(8)
    ]

    def rows():
        for (x, y), m in zip(POINTS, M):
            for t in range(m):
                for r in range(t+1):
                    cx, cy = powers[x][r], powers[y][t-r]
                    yield bytes(cx[i]*cy[j] % 7 for i, j in monomials)

    conditions = sum(comb(m+1, 2) for m in M)
    rank = rank_mod_seven(rows())
    require(conditions == 1222 and rank == len(monomials) == 1128, "column rank")
    print("Rank modulo 7 is", rank, "in a", conditions, "by", len(monomials), "matrix.")
    # A maximal minor nonzero modulo seven is a nonzero integer.
    print("No nonzero polynomial of degree at most 46 realizes these multiplicities.")


if __name__ == "__main__":
    check_multiplicities()
    check_lines_and_conics()
    check_weight()
    check_rank()
