#!/usr/bin/env python3
"""Replay the weighted upper bound for ordered offsets (0,1,2).

Run python3 -I -B scripts/verify_seven_caps012.py Erdos699.
The earlier ordinary and factorial-ratio rows are checked in the other
scripts. For the two square estimates only the exported bounds are used.
"""
from ast import literal_eval
from itertools import product
from pathlib import Path
import re
from runpy import run_path
import sys


# Caps in prime order 2, 3, 5 and the loss of powers of two per block.
JOINT = [
    (1612, 1718, 936, 0), (1692, 1663, 983, 0), (1730, 1605, 1176, 21),
    (1746, 1572, 1152, 47), (1747, 1569, 1150, 32), (1748, 1566, 1147, 35),
    (1752, 1554, 1139, 23), (1763, 1528, 1120, 11), (2029, 1400, 1178, 0),
    (2088, 1351, 1212, 0), (2179, 1270, 1266, 0),
]
RATIOS = [
    ("012a", (48, 44, 88), (5, 1946, 3, 1573)),
    ("012b", (76, 76, 136), (5, 1889, 3, 1618)),
]
WEIGHTS = (95, 78, 59)
TARGET = 405550


def require(ok, message):
    if not ok:
        raise ValueError(message)


def script(name):
    return run_path(str(Path(__file__).with_name(f"verify_seven_{name}.py")))


def endpoints(text, theorem):
    statement = text.split(f"theorem {theorem} ", 1)[1].split(":=", 1)[0]
    require("2^524288 ≤ n" in statement, f"{theorem}: height threshold")
    terms = re.findall(r"Ten\.level n 7 (\d+) ≤ (\d+)", statement)
    return tuple(int(v) for pair in terms for v in pair)


def edge_list(text, name, prefix=""):
    data = text.split(f"def {name} : List Edge :=", 1)[1].split("\n\n", 1)[0].strip()
    require(data.startswith(prefix), f"{name}: unexpected edge order")
    return literal_eval(data.removeprefix(prefix))


def joint_caps(source):
    ap = script("ap")
    old = ap["read_rows"](source("APConstants"))
    triples = [ap["verify_row"](name, old[name]) for name in ("atThree", "atThreeB", "atThreeC")]
    # The reader checks every declaration and proof label against this table.
    # Its namespace is private to this run_path invocation.
    ap["EXPECTED"].clear()
    for letter, (a, b, c, loss) in zip("abcdefghijk", JOINT, strict=True):
        ap["EXPECTED"]["joint012"+letter] = (
            ((3, 4, b), (2, 4, a), (5, 1, c)), (0, loss, 0))
    rows = ap["read_rows"](source("AP012"))
    triples.extend(ap["verify_row"](name, row) for name, row in rows.items())
    print(f"Verified {len(rows)} new joint rows and the three earlier middle-3 rows.")
    return triples


def project(triples, squares, last):
    """Check the pair reductions independently of the order of the Lean proof."""
    pairs = [(2, x, 3, y) for x, y, z in triples]
    pairs.extend((2, x, 5, z) for x, y, z in squares)
    first = (2, last[1], 3, 0)
    # A triple (x,y,z) means a ≤ x or b ≤ y or c ≤ z. As b ≥ 1097,
    # inserting a zero middle cap represents the last 2–5 edge exactly.
    constraints = triples + squares + [(last[1], 0, last[3])]
    # Round a,b up to the next cap (or 2400). This preserves all comparisons
    # with the cap thresholds and can only increase the sum. For fixed a,b,
    # take the largest allowed c. A violation survives both operations.
    xs = {2400} | {x for x, y, z in constraints if x >= 1097}
    ys = {2400} | {y for x, y, z in constraints if y >= 1097}
    checked = 0
    for a, b in product(xs, ys):
        c = min([2400] + [z for x, y, z in constraints if a > x and b > y])
        if c < 1097 or a+b+c < 5019:
            continue
        checked += 1
        levels = {2: a, 3: b, 5: c}
        for p, x, q, y in pairs + [first]:
            require(levels[p] <= x or levels[q] <= y,
                    f"Invalid reduction to {(p,x,q,y)} at {levels}")
    require(checked > 0, "No feasible levels for the pair reductions")
    print(f"Verified {len(pairs)+1} pair reductions at {checked} feasible upper corners.")
    return pairs, first


def verify(root):
    def source(name):
        text = (root/f"Seven{name}.lean").read_text(encoding="utf-8")
        return re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)

    caps, ratio = script("jet_caps58"), script("ratio")
    src = source("JetCaps012")
    old = [caps["edge"](r) for name in ("JetCaps58", "JetCaps031", "JetCaps013")
           for r in caps["rows"](source(name))]
    prior = edge_list(source("PairSums"), "ratioEdges")
    prior += edge_list(source("JetCaps031"), "jetRatios", "ratioEdges ++ ")
    require((len(old), len(prior)) == (52, 13), "Unexpected inherited table sizes")
    require(sorted(prior) == sorted(edge for _, _, edge in ratio["EXPECTED"].values()),
            "Unexpected inherited ratio edges")
    require("rows012 : List Ten.Row := rows013 ++ added012" in src, "Ordinary row order")
    # final25 is declared first but appears last in the list.
    final, added = src.split("private def added012 : List Ten.Row :=", 1)
    added = added.split("private theorem added012_ok", 1)[0].strip()
    require(added.startswith("[") and added.endswith("final25]") and added.count("final25") == 1,
            "Expected final25 last")
    rows = caps["rows"](added) + caps["rows"](final)
    new = [caps["ordinary"](r) for r in rows]
    require(new == [(5, 2019, 3, 1557), (2, 1759, 5, 1980), (2, 2358, 5, 1341)],
            "Incorrect ordinary edges")

    ratios = []
    total = 0
    text = source("Ratio012")
    require(len(caps["rows"](text)) == len(RATIOS), "Unexpected number of ratio rows")
    for tag, xyz, expected in RATIOS:
        cert = ratio["read_certificate"](text, "ratio"+tag, "row"+tag)
        total += ratio["verify_row"](*cert, xyz, expected)
        ratios.append(cert[-1])
    print(f"Verified {len(new)} ordinary rows and {len(ratios)} ratios on {total} floor intervals.")

    squares = []
    for tag in ("square012a", "square012b"):
        p, x, q, y, r, z = endpoints(source("SquareBounds"), tag)
        require((p, q, r) == (2, 3, 5) and y < 1097, f"{tag}: square endpoints")
        squares.append((x, y, z))
    require(squares == [(1722, 781, 1984), (1734, 786, 1982)], "Unexpected square caps")
    pairs, first = project(joint_caps(source), squares, new[-1])
    inherited = [endpoints(source("Caps"), name) for name in ("cap20", "cap21")]
    inherited.append(endpoints(source("WeightCaps"), "second"))
    edges = edge_list(src, "extra012", "jetRatios ++ ")
    require(edges == pairs + ratios + [first] + inherited, "Incorrect extra012 endpoints or order")
    normalized = " ".join(src.split())
    require("| 2 => 95 | 3 => 78 | _ => 59" in normalized, "Prime weights")
    weighted = " + ".join(f"{w} * Ten.level n 7 {p}" for p, w in zip((2, 3, 5), WEIGHTS))
    require(f"{weighted} ≤ {TARGET} :=" in normalized, "Incorrect stated weighted bound")
    caps["TARGETS"]["012"] = WEIGHTS, TARGET
    caps["check_tree"](src, old + new + prior + edges, "012", "rows012", "extra012")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
