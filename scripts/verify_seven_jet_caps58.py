#!/usr/bin/env python3
"""Replay the ordinary and refined three-prime trees for column seven.

Run python3 -I -B scripts/verify_seven_jet_caps58.py Erdos699.
The thirteen extra factorial-ratio sources are checked by verify_seven_ratio.py.
Here their endpoints are read back and matched to the extra edges.
"""
from ast import literal_eval
from pathlib import Path
import re
import sys


BASES = (2, 3, 5)
TARGETS = {
    "310": ((10, 17, 25), 95975),
    "301": ((10, 25, 17), 95975),
    "130": ((17, 10, 25), 95975),
    "23": ((1, 1, 0), 3922),
    "25": ((1, 0, 1), 3922),
    "35": ((0, 1, 1), 3922),
    "103": ((15, 22, 11), 88775),
    "031": ((27, 14, 22), 117575),
    "013": ((32, 27, 18), 143975),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(source):
    return [tuple(map(int, data.split(","))) for data in re.findall(r"⟨([0-9,\s]+)⟩", source)]


def edge(row):
    p, q = row[:2]
    a, b, c, d = row[-4:]
    return p, a + b, q, c + d


def ordinary(row):
    p, q, u, v, A, B, D, P, Q, x, y, z, M, N, E, G, H, t, L, a, b, c, d = row
    require(p in BASES and q in BASES and p != q and p**u == P and q**v == Q,
            "Invalid prime-power seed")
    require(A == B + D and 0 < B and 0 < D and A % P == B % Q == 0 and
            A < min(M, N) and E > 0 and H > 1, "Invalid seed parameters")
    if L != 1:
        k = x // 2
        require(x == 2*k and y == z and min(k, y, t) > 0, "Invalid repeated degree")
        numerator = (k+y)**(k+y)
        denominator = 4**k * L * k**k * y**y
        require(((k+y+1)*t)**2 * denominator**t <= numerator**t and
                (t+1)**2 * denominator <= t**2 * numerator, "Invalid mode bound")
    require(D**(y+z) * M**(x+y+z) <= (M-A)**y * (M-B)**z * E,
            "First generating-function bound failed")
    require(B**(x+y) * N**(x+y+z) <= (N-D)**x * (N-A)**y * G,
            "Second generating-function bound failed")
    S = P**(x+z) * Q**(x+y) * L
    require(E*H <= S and G <= S and 2*D**2 * M**3 <= P*Q*H, "Main term failed")
    require(66*B**2*N**3 * G**t <= P*Q * S**t and H**t <= 2**524288,
            "Error term or starting height failed")
    for W, exponent, shift, rate, loss in ((P, x+z, 1, a, b), (Q, x+y, 2, c, d)):
        require(W**(2400*exponent) <= H**rate and
                W**(2400*(2*exponent+shift)) <= 2**(524288*loss),
                "Height bound failed")
    return edge(row)


def traverse(tree, edges, weights, target):
    caps = dict.fromkeys(BASES, 2400)
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", tree))
    nodes = maximum = 0

    def visit(depth):
        nonlocal nodes, maximum
        require(depth < 64, "Tree exceeds the checked depth")
        nodes += 1
        kind = next(tokens)
        if kind == ".leaf":
            total = sum(w*caps[p] for p, w in zip(BASES, weights))
            require(total <= target, f"Leaf exceeds target at {caps}")
            maximum = max(maximum, total)
            return
        require(kind == ".split", "Expected a branch")
        index = int(next(tokens))
        require(index < len(edges), "Out-of-range edge index")
        p, x, q, y = edges[index]
        for base, bound in ((p, x), (q, y)):
            saved = caps[base]
            caps[base] = min(saved, bound)
            visit(depth + 1)
            caps[base] = saved

    visit(0)
    require(next(tokens, None) is None, "Unconsumed tree data")
    return nodes, maximum


def check_tree(src, edges, tag, table, aux="[]"):
    weights, target = TARGETS[tag]
    block = src.split(f"private def w{tag} : ℕ → ℕ", 1)[1]
    header, block = block.split(f"private def tree{tag} : Tree :=", 1)
    require(tuple(map(int, re.findall(r"=> (\d+)", header))) == weights,
            f"Incorrect weights for {tag}")
    tree, proof = block.split(f"private theorem check{tag}", 1)
    check = f"check (({table}.map Ten.edge ++ {aux}).map (scaleEdge w{tag}))"
    require(check in proof and f"{target} (starting w{tag}) tree{tag} = true" in proof,
            f"Unexpected certificate parameters for {tag}")
    nodes, maximum = traverse(tree, edges, weights, target)
    print(f"{tag}: {nodes} nodes, maximum {maximum} <= {target}.")


def verify(root):
    def source(name):
        return (root / f"{name}.lean").read_text(encoding="utf-8")

    base = source("SevenJetCaps58")
    pairs = source("SevenPairSums")
    first = source("SevenJetCaps103")
    second = source("SevenJetCaps031")
    require("rows031 : List Ten.Row := jetRows58 ++ added031" in second,
            "Unexpected list of additional ordinary rows")
    initial, more = rows(base), rows(second)
    require((len(initial), len(more)) == (37, 9) and
            len(set(initial + more)) == 46, "Unexpected ordinary row count")
    edges = [ordinary(r) for r in initial]
    for tag in ("310", "301", "130"):
        check_tree(base, edges, tag, "jetRows58")
    extra = literal_eval(pairs.split("def ratioEdges : List Edge :=", 1)[1].split(
        "theorem ratio_edges_ok", 1)[0].strip())
    sources = rows(source("SevenRatioFive")) + rows(source("SevenRatioMore"))
    sources += rows(source("SevenRatioGap"))
    require(len(extra) == 10 and [edge(r) for r in sources] == extra,
            "Extra edges do not match the factorial-ratio certificates")
    for tag in ("23", "25", "35"):
        check_tree(pairs, edges + extra, tag, "jetRows58", "ratioEdges")
    check_tree(first, edges + extra, "103", "jetRows58", "ratioEdges")
    part = second.split("def jetRatios : List Edge :=", 1)[1].split(
        "theorem jet_ratios_ok", 1)[0].strip()
    require(part.startswith("ratioEdges ++ "), "Incorrect initial edges for 031")
    last = literal_eval(part.removeprefix("ratioEdges ++ "))
    require(len(last) == 3 and [edge(r) for r in rows(source("SevenRatioFinal"))] == last,
            "Final edges do not match the factorial-ratio certificates")
    extra.extend(last)
    edges.extend(ordinary(r) for r in more)
    check_tree(second, edges + extra, "031", "rows031", "jetRatios")
    final = source("SevenJetCaps013")
    require("rows013 : List Ten.Row := rows031 ++ added013" in final,
            "Unexpected final list of ordinary rows")
    final_rows = rows(final)
    require(len(final_rows) == 6 and len(set(initial + more + final_rows)) == 52,
            "Unexpected ordinary row count for 013")
    edges.extend(ordinary(r) for r in final_rows)
    check_tree(final, edges + extra, "013", "rows013", "jetRatios")
    print(f"Verified {len(edges)} ordinary Padé rows and matched {len(extra)} ratio edges.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
