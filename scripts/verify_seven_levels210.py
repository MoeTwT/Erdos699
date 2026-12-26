#!/usr/bin/env python3
"""Replay the six level bounds for offsets (2,1,0) using integer arithmetic.

Run python3 -I -B scripts/verify_seven_levels210.py Erdos699.
"""
from itertools import product
from pathlib import Path
import re
from runpy import run_path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def script(name):
    return run_path(str(Path(__file__).with_name(f"verify_seven_{name}.py")))


def verify(root):
    def source(name):
        raw = (root / f"Seven{name}.lean").read_text(encoding="utf-8")
        return re.sub(r"/-.*?-/|--[^\n]*", "", raw, flags=re.S)

    caps, ratio = script("jet_caps58"), script("ratio")
    src = source("Levels210")
    rows = caps["rows"](source("JetCaps58"))
    indices = list(map(int, re.findall(r"\(he (\d+) \(by decide\)\)", src)))
    require(indices == [13, 14, 19, 23, 27], "Unexpected inherited row indices")
    edges = [caps["ordinary"](rows[k]) for k in indices]
    new, = caps["rows"](src)
    require(caps["ordinary"](new) == (5, 1537, 3, 1933), "New 5–3 bound")
    edges.append(caps["edge"](new))
    name, xyz, expected = ratio["EXPECTED"]["ratio53c"]
    cert = ratio["read_certificate"](source("RatioFive"), "ratio53c", name)
    ratio["verify_row"](*cert, xyz, expected)
    edges.append(cert[-1])

    # Both endpoint orders use the product n*(n-2). The same six joint
    # bounds hold when the powers of 2 and 5 exchange positions.
    all_joint = script("caps012")["joint_caps"](source)
    triples = [all_joint[k] for k in (0, 2, 3, 4, 5, 10)]
    require(triples == [(1741, 1583, 1159), (1804, 1430, 1048), (1612, 1718, 936),
                        (1692, 1663, 983), (1730, 1605, 1176), (1763, 1528, 1120)],
            "Unexpected joint caps")
    for p, x, q, y in edges:
        levels = {p: x, q: y}
        triples.append(tuple(levels.get(r, 0) for r in (2, 3, 5)))

    # Round a and b up to the next cap. The truth of every cap comparison
    # is preserved. Next lower c to the smallest value allowed by the
    # weighted inequality and floor. Neither operation can repair a
    # violation of any of the six claimed bounds.
    xs = {2400} | {x for x, _, _ in triples if x >= 1097}
    ys = {2400} | {y for _, y, _ in triples if y >= 1097}
    corners = []
    for a, b in product(xs, ys):
        c = max(1097, (405568 - 59*a - 78*b + 94) // 95)
        if c > 2400 or any(a > x and b > y and c > z for x, y, z in triples):
            continue
        corners.append((a, b, -c, a-c, b-c, a+b))
    require(corners, "No feasible corners")
    extrema = tuple(map(max, zip(*corners)))
    require(extrema == (1789, 1761, -1808, -100, -62, 3410), f"Unexpected bounds {extrema}")

    statement = " ".join(src.split("theorem levels210 ", 1)[1].split(":=", 1)[0].split())
    a, b, c = (f"Ten.level n 7 {p}" for p in (2, 3, 5))
    require(f"405568 ≤ 59 * {a} + 78 * {b} + 95 * {c}" in statement, "Weight threshold")
    require(statement.endswith(f"{a} ≤ 1789 ∧ {b} ≤ 1761 ∧ 1808 ≤ {c} ∧ {a} + 100 ≤ {c} ∧ "
                              f"{b} + 62 ≤ {c} ∧ {a} + {b} ≤ 3410"), "Level conclusion")
    print(f"Verified 13 bounds for (2,1,0) and all six conclusions at {len(corners)} corners.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
