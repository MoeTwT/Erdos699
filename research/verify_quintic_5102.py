"""Exact diagnostic for the proposed 20-strong-mark argument, placement 5102.

Conditionally on the paper reduction, free rows split into five linear
factors, at most two at each label.  There are six double points.  In
rows 0,1,2,5 the total multiplicities are 2,1,1,2 respectively.  Thus
there are four or five double points in the free rows.  No assumption
on zeros outside the strong set is imposed.  Reflections are retained.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from math import gcd, prod


def lcm(*xs):
    return reduce(lambda a, b: a * b // gcd(a, b), xs, 1)


FREE = (3, 4, 6, 7)
WP = {t: prod(t - u for u in FREE if u != t) for t in FREE}
SCALE = lcm(*(abs((x - t)**2 * WP[t]) for t in FREE
              for x in range(8) if x != t))
V = {(x, t): SCALE // ((x - t) * WP[t])
     for x in range(8) for t in FREE if x != t}
DX = {(x, t): -SCALE // ((x - t)**2 * WP[t])
      for x in range(8) for t in FREE if x != t}

@dataclass(frozen=True)
class Row:
    t: int
    labels: tuple
    repeat: tuple
    e1: int
    e2: int
    val: tuple
    dy: tuple


def rows(t):
    for labels in combinations_with_replacement(range(t + 1), 5):
        counts = Counter(labels)
        if max(counts.values()) > 2:
            continue
        repeat = tuple(s for s in counts if counts[s] == 2)
        val = tuple(prod(y - s for s in labels) for y in range(8))
        dy = tuple(sum(prod(y - s for s in labels[:i] + labels[i+1:])
                       for i in range(5)) for y in range(8))
        yield Row(t, labels, repeat, sum(labels),
                  sum(i * j for i, j in combinations(labels, 2)), val, dy)


def affine_correction(block):
    # SCALE*F/W = aX+bY+c + sum_t SCALE*R_t(Y)/((X-t)*W'(t)).
    # At the origin W is a unit and the value and two partials vanish.
    a = -sum(DX[0, r.t] * r.val[0] for r in block)
    b = -sum(V[0, r.t] * r.dy[0] for r in block)
    c = -sum(V[0, r.t] * r.val[0] for r in block)
    return a, b, c


def free_singular(block, abc, t, s):
    # At (t,s) the polar summand belonging to t is identically zero
    # along Y=s.  W has a simple zero at t, so F_X vanishes iff the
    # sum of the regular terms vanishes.
    a, b, c = abc
    return a*t + b*s + c + sum(V[t, r.t] * r.val[s]
                               for r in block if r.t != t) == 0


def occupied(block, abc, t, s):
    a, b, c = abc
    if a*t + b*s + c + sum(V[t, r.t] * r.val[s] for r in block):
        return 0
    dx = a + sum(DX[t, r.t] * r.val[s] for r in block)
    dy = b + sum(V[t, r.t] * r.dy[s] for r in block)
    return 1 if dx or dy else 2


def direct_jet(block, abc, x, y):
    """Check the value and two derivatives by multiplying out the interpolant."""
    a, b, c = abc

    def factors(excluded):
        xs = [x - t for t in FREE if t != excluded]
        return prod(xs), sum(prod(xs[:i] + xs[i + 1:]) for i in range(len(xs)))

    w, dw = factors(None)
    q = a*x + b*y + c
    f, fx, fy = w*q, dw*q + w*a, w*b
    for r in block:
        g, dg = factors(r.t)
        k = SCALE // WP[r.t]
        f += k*g*r.val[y]
        fx += k*dg*r.val[y]
        fy += k*g*r.dy[y]
    return f, fx, fy


def check_interpolant(block, abc):
    assert direct_jet(block, abc, 0, 0) == (0, 0, 0)
    for r in block:
        for y in r.repeat:
            f, fx, fy = direct_jet(block, abc, r.t, y)
            assert f == fy == 0
            assert (fx == 0) == free_singular(block, abc, r.t, y)
    for t in (1, 2, 5):
        for s in range(t + 1):
            f, fx, fy = direct_jet(block, abc, t, s)
            multiplicity = 0 if f else (1 if fx or fy else 2)
            assert occupied(block, abc, t, s) == multiplicity


def heavy_line(points):
    # A line carrying more than five orders divides a quintic.
    for (x, y), (u, v) in combinations(points, 2):
        dx, dy = u-x, v-y
        if sum(m for (t, s), m in points.items() if dx*(s-y) == dy*(t-x)) > 5:
            return True
    return False


def enumerate_blocks():
    pool = {t: tuple(rows(t)) for t in FREE}
    print("row pools", {t: len(pool[t]) for t in FREE})
    bins = {t: defaultdict(list) for t in (6, 7)}
    for t in bins:
        for r in pool[t]:
            bins[t][r.e1].append(r)
    counts = {k: Counter() for k in (4, 5)}
    for r3, r4 in product(pool[3], pool[4]):
        s6 = 3*r4.e1 - 2*r3.e1
        s7 = 4*r4.e1 - 3*r3.e1
        for r6, r7 in product(bins[6][s6], bins[7][s7]):
            block = (r3, r4, r6, r7)
            k = sum(len(r.repeat) for r in block)
            if k not in counts:
                continue
            hits = counts[k]
            hits["first_moment"] += 1
            if r7.e2 != r3.e2 - 2*r4.e2 + 2*r6.e2:
                continue
            hits["second_moment"] += 1
            abc = affine_correction(block)
            check_interpolant(block, abc)
            if not all(free_singular(block, abc, r.t, s)
                       for r in block for s in r.repeat):
                continue
            hits["free_double"] += 1
            singles = {t: [s for s in range(t+1) if occupied(block, abc, t, s) == 1]
                       for t in (1, 2, 5)}
            if not singles[1]:
                continue
            hits["row_1"] += 1
            if not singles[2]:
                continue
            hits["row_2"] += 1
            choices = ([(s, s) for s in range(6) if occupied(block, abc, 5, s) == 2]
                       if k == 4 else list(combinations(singles[5], 2)))
            if not choices:
                continue
            hits["row_5"] += 1
            for s1, s2, pair in product(singles[1], singles[2], choices):
                hits["assignments"] += 1
                points = Counter((r.t, s) for r in block for s in r.labels)
                points.update([(0, 0), (0, 0), (1, s1), (2, s2), (5, pair[0]), (5, pair[1])])
                assert len(points) == 20 and sum(points.values()) == 26
                if heavy_line(points):
                    continue
                hits["no_heavy_line"] += 1
                if hits["no_heavy_line"] <= 5:
                    print("candidate", [r.labels for r in block], s1, s2, pair, abc)
    for k in counts:
        by_size = {t: Counter(len(r.repeat) for r in pool[t]) for t in FREE}
        counts[k]["initial"] = sum(prod(by_size[t][v] for t, v in zip(FREE, ds))
                                    for ds in product(range(3), repeat=4) if sum(ds) == k)
        counts[k].setdefault("no_heavy_line", 0)
        print("free double points", k, dict(counts[k]))
    expected = {
        4: (10046176, 25360, 1324, 62, 56, 56, 12, 18, 0),
        5: (27377280, 59172, 2606, 70, 50, 42, 38, 268, 0),
    }
    stages = ("initial", "first_moment", "second_moment", "free_double",
              "row_1", "row_2", "row_5", "assignments", "no_heavy_line")
    for k, want in expected.items():
        got = tuple(counts[k][stage] for stage in stages)
        if got != want:
            raise ValueError(f"Unexpected counts at {k} free double points: {got}")
    print("No surviving assignments under the stated hypotheses.")


if __name__ == "__main__":
    print("W' at free rows", WP, "common denominator", SCALE)
    enumerate_blocks()
