#!/usr/bin/env python3
"""Enumerate candidate sets of 17 marks for 5102, 2015 and 1025.

Run with Python 3.10+ and assertions enabled. A point ts denotes the
residues (t,s) of (n,j) at a prime above seven. Several primes may give
one point. We enumerate subsets of the triangular grid, independently of
the size of n and j.

Quartic025.equality_shape leaves four free rows 3,4,6,7 of sizes 3334
or 2344 in some order, plus singletons on 0,1,2,5. The Lean theorems
seventeen_curve and short_axes require a quartic with nonzero Y^4 term
and at most four points per line of constant s or t-s. This diagnostic
uses explicit interpolation when the normalized quartic is unique. For
a pencil, it tests all completions by exact elimination after checking
the axes. The GPU diagnostic uses rank tests throughout. The extra
two-label test for 5102 is reported separately and never needed to select
the list. The coefficient estimates below concern this explicit formula.
Lean obtains a small polynomial independently by counting.

A line tsuv joins two different marks (t,s),(u,v). The output gives
at most 5*m lines through each candidate set, with each point covered
at least m times. Lean verifies the incidences and the arithmetic
consequence of each cover in EightLineCover118. The enumeration itself
is separate from that proof. The final weighted example shows why
dropping the axis bound would lose information.
"""
from collections import Counter
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Run without -O so all exact certificate checks are active.")

T = (3, 4, 6, 7)
OCC = (1, 2, 5)
# For R(X) = prod(X-t), these are 12 / R'(t). Thus the cubic coefficient
# in interpolation on the free rows is sum(delta_i * data_i)/12.
DELTA = (-1, 2, -2, 1)


def R(x):
    return prod(x-t for t in T)


def weights(x):
    return tuple(d * prod(x-u for u in T if u != t) for t, d in zip(T, DELTA))


assert tuple(12 // prod(t-u for u in T if u != t) for t in T) == DELTA
assert R(0) == 504
# Root sum <= 4*7, pair sum <= 6*49, |DELTA|_1=6, row distances <=4.
# For shape 2344 the same estimates dominate den<=8, |slope|<=56.
DEN = 6*4*28
SLOPE = 6*(6*49 + 28*28)
H = DEN*28 + SLOPE*4
C = 6*(DEN*6*49 + H*28)
RESTRICTION = 8**4 * (DEN+H+C)
RAW = 6*8**3 * RESTRICTION
assert (504+8**4)*RAW < 2**61
assert (1+4+16+64)*2**61 * 7**3 < 2**150
assert 5*10+61 < 100000000 * (1000000-844599) // 1000000
assert 10+61+12 < 100000000 * (1000000-844599) // 1000000

# For each excluded full row, the denominator's three coefficients are
# proportional to the coefficients of trace(t,u,v,A,B,C) in Lean.
for A in T:
    t, u, v = (t for t in T if t != A)
    d = tuple(w*(x-A) for x, w in zip(T, DELTA) if x != A)
    tr = (v-u, t-v, u-t)
    assert any(d == tuple(a*x for x in tr) for a in (-2, -1, 1, 2))

V = {t: weights(t) for t in (0,) + OCC}


def row_data(t, roots):
    # Store the first two elementary symmetric functions and the values
    # of the monic factor on possible occupied-row labels.
    return (roots, sum(roots), sum(a*b for a, b in combinations(roots, 2)),
            tuple(prod(y-r for r in roots) for y in range(6)),
            tuple(t-r for r in reversed(roots)))


ROWS = {(t, k): tuple(row_data(t, a) for a in combinations(range(t+1), k))
        for t in T for k in (2, 3, 4)}


PENCIL = object()


def interpolate(shape, rows, counts, mult):
    """Return singleton choices for a unique quartic, PENCIL or None.

    Normalize the Y^4 coefficient to 1. Its Y^3 coefficient b(X) is affine,
    equal to -sum(roots) on any full row. Write each restriction as its
    monic root product times 1, Y+h_i or Y^2+h_i Y+c_i, respectively.
    Here h_i=b(t_i)+sum(roots). Its Y^2 coefficient is p_i-h_i*s_i+c_i
    where p_i is the pair sum, s_i the root sum, and c_i=0 off a pair row.
    These four Y^2 coefficients have to fit a quadratic, so their DELTA sum
    is zero. There is no further row consistency condition: Y and 1 have
    degree budgets 3 and 4 in X, with 00 fixing the last free constant.
    All returned evaluations have been multiplied by a NONZERO integer.
    """
    full = shape.index(4)
    A = T[full]
    S = rows[full][1]
    if 2 in shape:
        # Two full rows fix the affine coefficient. Then the remaining
        # single equation determines the pair's c, since DELTA[pair]!=0.
        pair = shape.index(2)
        other = shape.index(4, full+1)
        den = 2 * (T[other]-A)
        slope = 2 * (S-rows[other][1])
        h = [den*(r[1]-S) + slope*(t-A) for t, r in zip(T, rows)]
        corr = -sum(d*(den*r[2]-a*r[1]) for d, r, a in zip(DELTA, rows, h))
        assert corr % DELTA[pair] == 0
        c = corr // DELTA[pair]
    else:
        # One full row: solve for the slope of b. A zero denominator
        # means inconsistent monic data or a pencil, not an arbitrary
        # choice of a monic solution. Test the pencil separately.
        den = sum(d*(t-A)*r[1] for d, t, r in zip(DELTA, T, rows))
        slope = sum(d*(r[2]-(r[1]-S)*r[1]) for d, r in zip(DELTA, rows))
        if not den:
            counts["pencil" if not slope else "inconsistent_monic"] += mult
            return PENCIL if not slope else None
        h = [den*(r[1]-S) + slope*(t-A) for t, r in zip(T, rows)]
        c = 0

    def value(i, y):
        f = rows[i][3][y]
        if shape[i] == 4:
            return f*den
        if shape[i] == 3:
            return f*(den*y+h[i])
        return f*((den*y+h[i])*y+c)

    # raw interpolates 12 times the restrictions. Adjust its constant
    # term by a multiple of R so 00 is a root, then clear R(0)=504.
    raw0 = sum(v*value(i, 0) for i, v in enumerate(V[0]))
    answers = []
    for x in OCC:
        a, b, d, e = V[x]
        target = raw0*R(x)
        roots = tuple(y for y in range(x+1) if
                      504*(a*value(0, y) + b*value(1, y)
                           + d*value(2, y) + e*value(3, y)) == target)
        if not roots:
            return None
        answers.append(roots)
    return answers


def candidates(counts):
    # Replacing s by t-s is an involution preserving all tests and the
    # existence and normalized uniqueness of a quartic. Enumerate only
    # one free tuple per orbit, taking care of self-reflecting tuples.
    for shape in product((2, 3, 4), repeat=4):
        if sum(shape) != 13:
            continue
        for rows in product(*(ROWS[t, k] for t, k in zip(T, shape))):
            labels = tuple(r[0] for r in rows)
            reflected = tuple(r[4] for r in rows)
            if labels > reflected:
                continue
            mult = 1 if labels == reflected else 2
            counts["free_tuples"] += mult
            choices = interpolate(shape, rows, counts, mult)
            if choices is None:
                continue
            pencil = choices is PENCIL
            if pencil:
                choices = [range(t+1) for t in OCC]
            fixed = tuple((t, s) for t, a in zip(T, labels) for s in a) + ((0, 0),)
            for r in product(*choices):
                points = fixed + tuple(zip(OCC, r))
                counts["pencil_completions" if pencil else "singleton_sets"] += mult
                axes = [0]*8, [0]*8
                for t, s in points:
                    axes[0][s] += 1
                    axes[1][t-s] += 1
                enough = all(min(a[:3]) >= 2 for a in axes)
                if enough and not pencil:
                    counts["two_labels_alone"] += mult
                if any(max(a) > 4 for a in axes):
                    continue
                if pencil:
                    # The Y^4 column must be a linear combination of the others.
                    if rank(points) != rank(points, drop_y4=True):
                        continue
                    counts["pencil_survivors"] += mult
                counts["short_axes_alone"] += mult
                if enough:
                    counts["both_filters"] += mult
                # Normalize the final certificate so row 1 contains 10.
                if mult == 1 and r[0]:
                    continue
                if r[0]:
                    points = tuple((t, t-s) for t, s in points)
                yield tuple(sorted(points))



def incident(point, line):
    x, y = point
    (t, s), (u, v) = line
    return (x-t)*(v-s) == (y-s)*(u-t)


def certificate(points, m):
    """Search for a (5*m)-line cover, each point required m=1 or 2 times.

    Pick a currently uncovered point. A completion needs some line through
    it, so branch on all distinct such incidence sets. Lines covering only
    one remaining point can be replaced by lines through two original
    marks, and repeated lines are allowed. The cache never exceeds 4096
    entries. Cache eviction is safe as the recursion always loses a line.
    """
    from functools import lru_cache

    def bitset(line):
        return sum(1 << i for i, p in enumerate(points) if incident(p, line))

    reps = {bitset(line): line for line in combinations(points, 2)}
    masks = sorted(reps, key=int.bit_count, reverse=True)
    limit = masks[0].bit_count()
    indices = range(len(points))
    through = [[a for a in masks if a & (1 << i)] for i in indices]
    # Starting with a point on few rich lines usually exposes impossibility early.
    order = sorted(indices, key=lambda i: sum(a.bit_count()**2 for a in through[i]))

    @lru_cache(4096)
    def search(once, twice, left):
        if not once:
            return ()
        need = once.bit_count() + twice.bit_count()
        if need > left*limit or (twice and left < 2):
            return None
        i = next(i for i in order if (1 << i) & once)
        # A line hitting a superset of other currently needed marks
        # dominates the smaller hit, even for repeated coverage.
        hits = []
        for a in through[i]:
            hit = a & once
            if hit.bit_count() + (left-1)*limit < need or any(hit & ~b == 0 for b in hits):
                continue
            hits.append(hit)
            more = search((once & ~a) | twice, twice & ~a, left-1)
            if more is not None:
                return (reps[a],) + more
        return None

    all_bits = (1 << len(points)) - 1
    return search(all_bits, all_bits if m == 2 else 0, 5*m)


def check_cover(points, m, lines):
    # Direct verification is independent of the recursive search.
    assert len(points) == len(set(points)) and len(points) in (17, 18)
    assert all(0 <= s <= t < 8 for t, s in points)
    assert len(lines) <= 5*m
    assert all(a != b and a in points and b in points for a, b in lines)
    assert all(sum(incident(p, line) for line in lines) >= m for p in points)


def rank(points, drop_y4=False):
    # Independently cross-check the interpolation for every emitted set
    # by integer Gaussian elimination on the raw monomial evaluation matrix.
    from math import gcd
    rows = [[x**(d-k)*y**k for d in range(5) for k in range(d+1)]
            for x, y in points]
    r = 0
    for i in range(14 if drop_y4 else 15):
        p = next((j for j in range(r, len(rows)) if rows[j][i]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for j in range(r+1, len(rows)):
            if not rows[j][i]:
                continue
            a, b = rows[r][i], rows[j][i]
            row = [a*y-b*x for x, y in zip(rows[r], rows[j])]
            g = gcd(*row) or 1
            rows[j] = [v//g for v in row]
        r += 1
    return r


def code(p):
    return str(p[0]) + str(p[1])


def long_axis():
    """An exact separating certificate if the axis bound is removed.

    For ANY m, 5m lines of weight <=20 cannot cover total weight 103
    m times. Every line meeting >=2 marks is tested, and a singleton
    obviously meets the weight cap. Verify the quartic conditions too.
    """
    tags = "00 10 20 32 33 40 41 42 44 54 60 61 64 66 70 72 73".split()
    points = tuple(tuple(map(int, p)) for p in tags)
    weights = (4, 2, 9, 8, 10, 3, 10, 4, 3, 10, 0, 10, 7, 3, 2, 8, 10)
    rows = tuple(row_data(t, tuple(y for x, y in points if x == t)) for t in T)
    shape = tuple(len(r[0]) for r in rows)
    assert shape == (2, 4, 4, 3)
    choices = interpolate(shape, rows, Counter(), 1)
    assert choices and (0, 0, 4) in product(*choices)
    assert rank(points) == 14
    axes = [Counter(s for t, s in points), Counter(t-s for t, s in points)]
    assert all(a[k] >= 2 for a in axes for k in range(3))
    assert any(max(a.values()) >= 5 for a in axes)
    assert len(points) == len(weights) == 17 and min(weights) >= 0
    assert max(weights) <= 20 and sum(weights) == 103 > 5*20
    assert max(sum(w for p, w in zip(points, weights) if incident(p, line))
               for line in combinations(points, 2)) == 20
    print("Without the axis bound, even with two_labels: no 5m-line m-cover")
    print("  points:", " ".join(tags))
    print("  weights:", *weights, "(total 103; each line <= 20)")


def main():
    counts = Counter()
    cases = sorted(candidates(counts))
    print("Counts including reflected cases:", dict(counts), flush=True)
    assert counts == dict(free_tuples=740880, pencil=862, inconsistent_monic=10368,
                          singleton_sets=424756, two_labels_alone=130570,
                          pencil_completions=31032, pencil_survivors=6,
                          short_axes_alone=118, both_filters=88)
    assert len(set(cases)) == len(cases) == 59
    print("One certificate per reflection orbit, fixing the mark 10.")
    print("Reflect every ts to t(t-s) to obtain the other certificate.")
    print("Format: 17 points / multiplicity / endpoint pairs for each line")
    hist = Counter()
    for points in cases:
        assert (1, 0) in points
        assert rank(points) == 14
        assert rank(points, drop_y4=True) == 14
        assert rank(tuple(p for p in points if p[0] not in OCC)) in (13, 14)
        for m in (1, 2):
            lines = certificate(points, m)
            if lines is not None:
                break
        else:
            raise AssertionError(("No double cover", points))
        check_cover(points, m, lines)
        reflect = lambda p: (p[0], p[0]-p[1])
        check_cover(tuple(map(reflect, points)), m,
                    tuple((reflect(a), reflect(b)) for a, b in lines))
        print(" ".join(map(code, points)), "/", m, "/",
              " ".join(code(a)+code(b) for a, b in lines))
        hist[m] += 2
    assert hist == {1: 100, 2: 18}
    print("Including reflections: 100 single covers, 18 double covers, 0 uncovered.")
    long_axis()


if __name__ == "__main__":
    main()
