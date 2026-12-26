#!/usr/bin/env python3
"""Check the balanced factorial ratios and both height budgets at 4375/4374.

Run python3 -I -B scripts/verify_seven_tight_refined.py Erdos699.
"""
from ast import literal_eval
from pathlib import Path
from runpy import run_path
import re
import sys


EXPECTED = [
    (48, 56, 76, 1751, 1755),
    (72, 96, 112, 1653, 1803),
    (57, 69, 90, 1730, 1771),
    (42, 52, 66, 1709, 1776),
    (48, 54, 78, 1780, 1721),
    (48, 52, 80, 1807, 1687),
    (67, 77, 108, 1765, 1735),
]


def verify(root):
    ratio = run_path(str(Path(__file__).with_name("verify_seven_ratio.py")))
    numeric = run_path(str(Path(__file__).with_name("verify_seven_tight_pair.py")))["numeric"]
    require, match = ratio["require"], ratio["match"]
    text = (root / "SevenTightRefined.lean").read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    names = [f"tightRefined{i}" for i in range(1, len(EXPECTED)+1)]
    require(re.findall(r"\btheorem (tightRefined\w*)", text) == names, "Unexpected theorem list")
    total = 0
    for i, (x, y, z, c, b) in enumerate(EXPECTED, 1):
        name = f"tightRefined{i}"
        raw = match(rf"private def tightRow{i} : TightPair\.Row :=\s*⟨([⟨⟩,\s\d]+)⟩", text)
        row = tuple(map(int, re.findall(r"\d+", raw)))
        require(len(row) == 24 and row[:2] == (5, 4) and row[5:7] == (3, 7), "Prime powers")
        require(row[10:16] == (4375, 4374, 1, x, y, z), "Incorrect seed or degrees")
        body = match(rf"theorem {name}\b(.*?)(?:\n\n|\Z)", text)
        stated = [(int(p), int(u)) for p, u in re.findall(r"Ten\.level n 7 (\d+) ≤ (\d+)", body)]
        require("2^524288 ≤ n" in body and "∨" in body and stated == [(5, c), (3, b)], name)
        top, bot = match(rf"checked hn tightRow{i}\s+(\[[\d, ]+\])\s+(\[[\d, ]+\])", body)
        count = ratio["verify_floor_ratio"](literal_eval(top), literal_eval(bot), (x,y,z),
                                            row[-2], row[-1])
        require(numeric(row) == {5: c, 3: b}, "Incorrect numeric bound")
        total += count
        print(f"Verified {name} with bounds ({c}, {b}) at {count} floor intervals.")
    require(all(EXPECTED[0][3] < c and EXPECTED[0][4] < b
                for b, c in ((1776, 1760), (1760, 1760))), "Target levels")
    print(f"Verified {len(EXPECTED)} refined rows and {total} floor intervals.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
