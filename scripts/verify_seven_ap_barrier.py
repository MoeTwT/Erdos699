#!/usr/bin/env python3
"""Check the six grid obstructions in SevenAPBarrier.md, using only the standard library.

Usage: python3 -I -B scripts/verify_seven_ap_barrier.py [directory-containing-Lean-files]
"""
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from runpy import run_path
import sys


BASES = (2, 3, 5)
GRID = [(x, t-x) for t in range(7) for x in range(t//2+1)]
ORDERS = (6, 1, 0, 0, 4, 4, 2, 4, 2, 0, 3, 4, 0, 2, 3, 4)

# (levels, scale, number of moving curves, 4 row + 4 paired axis + diagonal
# coefficients, weights at the 16 grid representatives).
CERTIFICATES = {
    (0,1,2): ((1731,1963,1671), 1460, 30, (135,97,100,93,56,47,62,55,115),
              (407,133,118,208,366,364,213,319,396,156,237,337,67,199,245,438)),
    (2,1,0): ((1742,1583,2001), 94, 0, (8,6,6,10,9,7,8,8,0),
              (16,16,10,6,25,22,15,21,22,12,13,22,0,16,18,26)),
    (0,2,1): ((1940,1776,1760), 60, 0, (6,4,4,4,4,4,5,5,4),
              (12,8,3,10,15,15,8,13,18,8,8,14,6,6,9,18)),
    (2,0,1): ((1940,1776,1760), 150, 0, (18,11,12,14,11,10,11,7,17),
              (39,20,6,17,36,39,22,28,50,23,22,30,4,24,25,44)),
    (1,0,2): ((1940,1776,1760), 150, 0, (26,17,20,21,10,6,6,1,19),
              (39,15,10,20,37,38,27,24,48,22,26,27,0,27,27,42)),
    (1,2,0): ((1940,1776,1760), 240, 0, (40,25,27,30,13,15,9,3,38),
              (64,23,20,23,56,64,38,43,78,39,42,39,0,45,38,74)),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bounds(root):
    # Reuse the readers of the arithmetic checks. No search table is needed.
    def script(name):
        return run_path(str(Path(__file__).with_name(f"verify_seven_{name}.py")))

    def source(name):
        return (root/f"Seven{name}.lean").read_text(encoding="utf-8")

    caps, ratio, ap = (script(n) for n in ("jet_caps58", "ratio", "ap"))
    old = script("barrier")["PAIRS"]
    ordinary = [caps["edge"](r) for name in ("JetCaps58", "JetCaps031", "JetCaps013")
                for r in caps["rows"](source(name))]
    extra = [caps["edge"](r) for name in ("RatioFive", "RatioMore", "RatioGap", "RatioFinal")
             for r in caps["rows"](source(name))]
    require((len(old),len(ordinary),len(extra)) == (10,52,13), "Pair counts")
    require(sorted(extra) == sorted(e for _,_,e in ratio["EXPECTED"].values()), "Ratio endpoints")
    rows = ap["read_rows"](source("APConstants"))
    joint = [(row[0], ap["verify_row"](name, row)) for name,row in rows.items()]
    require(len(joint) == 6, "Joint bound count")
    return old + ordinary + extra, joint


def additional_pairs(root):
    """Ordinary and factorial-ratio edges that hold for any endpoint order."""
    caps = run_path(str(Path(__file__).with_name("verify_seven_jet_caps58.py")))
    edges = [caps["edge"](r) for name in ("JetCaps012", "Ratio012", "Levels210")
             for r in caps["rows"]((root / f"Seven{name}.lean").read_text(encoding="utf-8"))]
    require(len(edges) == 6, "Additional pair count")
    return edges


def eliminate(rows):
    """Reduce modulo the prime 127 and return the pivot columns."""
    pivots = []
    for j in range(len(rows[0])):
        r = len(pivots)
        k = next((k for k in range(r,len(rows)) if rows[k][j] % 127), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][j], -1, 127)
        pivot = rows[r] = [a*inv % 127 for a in rows[r]]
        for i, row in enumerate(rows):
            if i != r and row[j] % 127:
                rows[i] = [(a-row[j]*b) % 127 for a,b in zip(row,pivot)]
        pivots.append(j)
    return pivots


def pencil():
    # Symmetric monomials of degree at most 16, with a diagonal monomial counted once.
    basis = [{(i,j),(j,i)} for i in range(9) for j in range(i,17-i)]
    rows = []
    for (x,y), r in zip(GRID,ORDERS,strict=True):
        for a in range(r):
            for b in range(r-a):
                if x == y and a > b:
                    continue
                rows.append([sum(comb(i,a)*comb(j,b)*x**(i-a)*y**(j-b)
                                 for i,j in mon if i >= a and j >= b) for mon in basis])
    pivots = eliminate(rows)
    require(len(rows) == len(pivots) == 79 and len(basis) == 81, "Taylor rank")
    # On Y=2X+8, multiply each restricted kernel vector by 1,X,...,X^15.
    products = []
    for k in sorted(set(range(81))-set(pivots)):
        coefs = [0]*81
        coefs[k] = 1
        for i,j in enumerate(pivots):
            coefs[j] = -rows[i][k]
        poly = [0]*17
        for c, mon in zip(coefs,basis):
            for i,j in mon:
                for b in range(j+1):
                    poly[i+b] += c*comb(j,b)*2**b*8**(j-b)
        products.extend([0]*s + poly + [0]*(15-s) for s in range(16))
    require(len(eliminate(products)) == 32, "The two restrictions must span all products")
    print("Degree 16 pencil: ranks 79 and 32 modulo 127.")


def verify(t, pairs, joint):
    levels, D, k, lines, weights = CERTIFICATES[t]
    v = dict(zip(BASES,levels,strict=True))
    require(min(levels) >= 1097 and max(levels) <= 2400 and sum(levels) >= 5019, "Level range")
    require(all(a+b <= 3922 for a,b in combinations(levels,2)), "Pair sums")
    require(all(v[p] <= a or v[q] <= b for p,a,q,b in pairs), "Pair bounds")
    middle = BASES[t.index(1)]
    for p, cap in joint:
        if p == middle:
            require(any(x <= y for x,y in zip(levels,cap)), "Joint bound")
    require(D > 0 and min(k,*lines,*weights,*ORDERS) >= 0, "Nonnegative weights")
    w = dict(zip(GRID,weights,strict=True))
    order = dict(zip(GRID,ORDERS,strict=True))
    for x,y in GRID:
        w[y,x], order[y,x] = w[x,y], order[x,y]
    target = [2400]*7
    for i, x in zip(t,levels):
        target[i] -= x
    for i in range(7):
        require(2400*sum(w[x,i-x] for x in range(i+1)) >= D*target[i], "Row lower bound")
    curves = [(lines[i-3], {p for p in w if sum(p) == i}) for i in range(3,7)]
    curves.extend((lines[4+i], {p for p in w if p[j] == i}) for i in range(4) for j in (0,1))
    curves.append((lines[8], {p for p in w if p[0] == p[1]}))
    require(sum(c for c,_ in curves)+16*k <= D, "Total degree")
    require(all(sum(w[p] for p in points) <= D for _,points in curves), "Line weights")
    for p in w:
        require(sum(c for c,pts in curves if p in pts)+k*order[p] >= w[p], "Grid coverage")
    print(f"{t}: levels {levels}, scale {D}, all arithmetic and grid constraints satisfied.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    pairs, joint = bounds(root)
    extra = additional_pairs(root)
    pencil()
    for positions in permutations(range(3)):
        # The two orders with 3 in the middle describe the earlier system only.
        active = pairs if positions[1] == 1 else pairs + extra
        verify(positions, active, joint)
    print("Verified all six obstructions for the specified bounds.")
