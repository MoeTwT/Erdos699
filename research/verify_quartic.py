#!/usr/bin/env python3
"""Integer checks for QuarticObstruction.md. Requires only the Python standard library."""

from math import comb

POINTS = tuple((x, r - x) for r in range(4) for x in range(r + 1))


def poly(*coeffs):
    """Read coefficients by decreasing total degree, then decreasing x degree."""
    d = 0
    while (d + 1) * (d + 2) // 2 < len(coeffs):
        d += 1
    terms = [(i, h - i) for h in range(d, -1, -1) for i in range(h, -1, -1)]
    assert len(terms) == len(coeffs)
    return {ij: c for ij, c in zip(terms, coeffs) if c}


def degree(f):
    return max(i + j for i, j in f)


def order(f, x, y):
    for h in range(degree(f) + 1):
        for u in range(h + 1):
            v = h - u
            val = sum(c * comb(i, u) * comb(j, v) * x ** (i - u) * y ** (j - v)
                      for (i, j), c in f.items() if i >= u and j >= v)
            if val:
                return h
    raise AssertionError("zero polynomial")


def conic_is_smooth(f):
    a, b, c, d, e, k = (f.get(ij, 0) for ij in [(2, 0), (1, 1), (0, 2),
                                                (1, 0), (0, 1), (0, 0)])
    return 4 * a * c * k + b * d * e - a * e * e - c * d * d - b * b * k != 0


curves = {
    "x": poly(1, 0, 0), "y": poly(0, 1, 0),
    "u": poly(1, 0, -1), "v": poly(0, 1, -1), "l": poly(1, -1, 0),
    "r": poly(1, 1, -1), "s": poly(1, 1, -2), "t": poly(1, 1, -3),
    "Q": poly(1, 1, 1, -3, -3, 2),
    "E": poly(-1, 1, -1, 1, 1, 0),
    "C": poly(1, 2, -2, -5, 4, 0),
    "D": poly(2, -2, -1, -4, 5, 0),
    "G": poly(-2, -1, -2, 4, 4, 0),
    "H": poly(1, 0, -2, -3, 4, 0),
    "I": poly(1, 1, -1, -3, 2, 0),
    "J": poly(1, 3, 1, -4, -4, 3),
    "W": poly(2, -4, -3, -4, 2, -6, 15, 15, -6, 4, -19, 4, 0, 0, 0),
}
for name, f in curves.items():
    if degree(f) == 2:
        assert conic_is_smooth(f), name
mu = {name: tuple(order(f, x, y) for x, y in POINTS) for name, f in curves.items()}


def component_sums(s):
    return tuple(sum(mu[c][i] for c in s) for i in range(10))


def total_degree(s):
    return sum(degree(curves[c]) for c in s)


def rows(m, op):
    return tuple(op(m[k*(k+1)//2:(k+1)*(k+2)//2]) for k in range(4))


# (product as a word of irreducible or composite factors, degree, four row multiplicities)
A, B = "xy", "uv"
products = [
    (A * 3 + B * 2 + "Q", 12, (6, 6, 4, 3)),
    (A * 4 + B * 2 + "W", 16, (10, 7, 5, 4)),
    (A * 3 + B + "CD", 12, (8, 4, 4, 3)),
    (A * 2 + "lCD", 9, (7, 2, 3, 2)),
    (A * 2 + B + "E", 8, (5, 4, 2, 2)),
    (A + "E", 4, (3, 2, 0, 1)),
    (A * 2 + B, 6, (4, 3, 2, 1)),
]
for word, d, m in products:
    assert total_degree(word) == d and rows(component_sums(word), min) == m
    assert sum(m) <= 26

# In each entry, D, a, b stand for the profile (a/D, b/D).
# The last word gives positive integral multiplicities of the auxiliary curves.
certs = {
    1: [(12, 0, 10, "r"*5 + "s"*4 + "t"*3),
        (18, 7, 8, "xy" + "uv"*3 + "G"*5),
        (32, 14, 12, "xy"*2 + "uv" + "CD"*5 + "Q"*3),
        (8, 4, 2, "xuHDD"),
        (7, 4, 0, "xIDD")],
    2: [(4, 0, 3, "QJ"),
        (8, 2, 3, "EEQJ"),
        (6, 2, 1, "EEJ")],
    3: [(6, 0, 4, "rrrsst"),
        (12, 2, 4, "xx" + "u"*4 + "Q"*3),
        (4, 1, 0, "lrrs")],
}
for t, entries in certs.items():
    for D, a, b, word in entries:
        assert total_degree(word) == D
        majorant = component_sums(word)
        w = majorant
        if (t,D) == (1,7):
            w = (4,0,0,2,3,2,1,3,2,1)
        if (t,D) == (3,12):
            w = (2,5,7,5,4,3,0,1,3,0)
        assert all(0 <= v <= u for v,u in zip(w,majorant))
        assert rows(w, sum) == tuple(a if r == 0 else b if r == t else D for r in range(4))
        for c in set(word):
            assert sum(z*h for z, h in zip(w, mu[c])) <= D*degree(curves[c]), (t,D,a,c)
        for _, d, m in products:
            assert sum(z*h for z, h in zip(rows(w,sum),m)) <= D*d

# Check all cut lines of the polygon. A profile vertex in the nonnegative quadrant
# is the intersection of two equations from the displayed bounds and the axes.
from fractions import Fraction as F
from itertools import combinations
for t, ids in [(1,[0,1,2,3]),(2,[0,4,5]),(3,[0,6])]:
    lines = [(-1,0,0),(0,-1,0)]
    for idx in ids:
        _, d, m = products[idx]
        lines.append((m[0], m[t], d - sum(m[r] for r in range(1,4) if r != t)))
    vertices = set()
    for (a,b,c),(u,v,w) in combinations(lines,2):
        det = a*v - b*u
        if not det:
            continue
        x,y = F(c*v - b*w,det),F(a*w - c*u,det)
        if all(A*x+B*y<=C for A,B,C in lines):
            vertices.add((x,y))
    valid = {(F(a,D),F(b,D)) for D,a,b,_ in certs[t]}
    valid |= {(F(0),F(0)),(max(x for x,y in valid),F(0))}
    assert vertices == valid, (t,vertices,valid)


def multiply(a, b, D):
    return a[0]*b[0]+D*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def vp(x, p):
    assert x != 0
    h = 0
    while x % p == 0:
        x //= p
        h += 1
    return h


for D, z, expected in [(3,(2,1),(3,1)),(8,(3,1),(2,2))]:
    h = (1,0)
    for _ in range(12):
        h = multiply(z,h,D)
    assert tuple(min(vp(h[0]-1,p),vp(h[1],p)) for p in (2,3)) == expected
assert 2**8*12**19 < 2**84 and 2**8*12**26 < 2**102
assert 2**256 > (1458 * 262)**10 and 2 * 262**10 > 263**10
print("Verified 7 multiplicity vectors, 11 Bezout certificates, 3 polygons and Pell constants.")
