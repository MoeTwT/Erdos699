#!/usr/bin/env python3
"""Check the integer bounds behind SevenLimits and the costs of the two gaps.

Usage: python3 -I -B scripts/verify_seven_limits.py Erdos699
"""
from itertools import product
from pathlib import Path
from runpy import run_path
import re
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def pair_bounds(root):
    previous = run_path(str(Path(__file__).with_name("verify_seven_ap_barrier.py")))
    pairs, _ = previous["bounds"](root)
    # These two extra rows have independent Padé checks.
    pairs.extend([(3, 1828, 2, 1729), (5, 1653, 3, 1803)])
    text = (root / "SevenLimits.lean").read_text(encoding="utf-8")
    text = text.split("private structure PairBounds", 1)[1].split("private theorem pair_bounds", 1)[0]
    edges = []
    for p, u, q, v in re.findall(r": ([abc]) ≤ (\d+) ∨ ([abc]) ≤ (\d+)", text):
        i, j = "abc".index(p), "abc".index(q)
        row = ((2,3,5)[i], int(u), (2,3,5)[j], int(v))
        require(row in pairs, f"Unknown comparison {row}")
        edges.append((i, int(u), j, int(v)))
    require(len(edges) == 26, f"Unexpected comparison count {len(edges)}")
    return edges


def check_order(order, edges):
    # Every feasible point can be rounded upwards to a feasible corner.
    # Decreasing the sum of a set of coordinates by D decreases a
    # positive weighted sum by at least D times its smallest weight there.
    rows = [((95,78,59),405568), ((32,34,28),160776), ((75,72,64),364776),
            ((1,1,1),5019)]
    weights = [(tuple(w[i] for i in order), bound) for w,bound in rows]
    axes = [{2400} for _ in range(3)]
    for i,u,j,v in edges:
        axes[i].add(u)
        axes[j].add(v)
    objectives = [((1,),1250), ((2,),1217 if order[2] == 1 else 1206),
                  ((0,1,2),5101), ((0,2),2935)]
    # The three other orders use verify_seven_floor120 and verify_seven_middle_five at 2.
    if order == (1,0,2):
        objectives.append(((0,),1559))
    count = 0
    for x in product(*axes):
        if min(x) < 1097 or any(x[i] > u and x[j] > v for i,u,j,v in edges):
            continue
        slack = [(w, sum(a*b for a,b in zip(w,x))-bound) for w,bound in weights]
        if any(d < 0 for _,d in slack):
            continue
        count += 1
        for indices,goal in objectives:
            drop = min(d//min(w[i] for i in indices) for w,d in slack)
            require(sum(x[i] for i in indices)-drop >= goal, (order,x,indices,goal))
    require(count, f"Empty corner set {order}")
    print(f"{order}: checked {count} upper corners and {len(objectives)} objectives.")


def verify(root):
    edges = pair_bounds(root)
    for order in [(0,2,1),(1,0,2),(1,2,0),(2,0,1)]:
        check_order(order, edges)
    for p,q,uv in [(5,4,[(3001,0),(1533,1205),(1205,1533)]),
                   (21,10,[(5098,0),(2699,1205)])]:
        for u,v in uv:
            require(p*(2400-v) <= q*(u-1), (p,q,u,v))
    print("Checked integer costs for the gaps 5/4 and 21/10.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
