#!/usr/bin/env python3
"""Independently verify the degree-960 product for peak positions (0, 2, 1)."""

import argparse
import json
import re
import runpy
from math import comb
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def vector(source, name):
    text = source.split(f"def {name} : ℕ → ℕ\n", 1)[1].split("\n\n", 1)[0]
    entries = re.findall(r"\| (\d+|_) => (\d+)", text)
    require(entries[-1] == ("_", "0") and len(entries) <= 8, name)
    require([int(i) for i, _ in entries[:-1]] == list(range(len(entries) - 1)), name)
    return tuple(int(v) for _, v in entries[:-1]) + (0,) * (8 - len(entries))


def coefficients(directory):
    text = (directory / "SevenJet021FValues.lean").read_text()
    parts = text.split("def grid021F : List (List Nat) :=\n  ", 1)[1].split("\n\n", 1)[
        0
    ]
    table = []
    for i, name in enumerate(parts.split(" ++\n  ")):
        require(name == f"grid021FPart{i}", "Out of order coefficient block")
        source = (directory / f"SevenJet021FRows{i}.lean").read_text()
        raw = source.split(f"def {name} : List (List Nat) := sevenRows! ", 1)[1]
        for line in json.loads(raw.split("\n\n", 1)[0]):
            require(re.fullmatch(r"[0-9]+(?: [0-9]+)*", line), "Coefficient syntax")
            table.append(list(map(int, line.split())))
    require([len(row) for row in table] == list(range(247, 0, -1)), "Degree")
    weight = sum(map(sum, table))
    require(weight <= 2**5471 and weight * 9**246 < 2**6251, "Coefficient bound")
    return table


def expand(table, weights, axis):
    # On runners without CUDA, translate Y first and X second over the integers.
    require(all(c > 0 for row in table for c in row), "Nonpositive coefficient")
    count = 0
    for s in range(7):
        for t in range(7 - s):
            r = weights[s + t] - axis[s] - axis[t]
            for b in range(r):
                w = [comb(j, b) * (t - s) ** (j - b) for j in range(b, 247)]
                y = [sum(c * z for c, z in zip(row[b:], w)) for row in table]
                for a in range(r - b):
                    v = sum(
                        c * comb(i, a) * (s - 8) ** (i - a)
                        for i, c in enumerate(y[a:], a)
                    )
                    require(v == 0, f"Taylor coefficient {(a, b)} at {(s, t)}")
                    count += 1
    require(count == 30637, "Number of Taylor coefficients")
    print(f"021F degree 960, 30628 positive coefficients, {count} Taylor zeros.")


def verify(directory, gpu):
    src = (directory / "SevenJet021FData.lean").read_text()
    weights = vector(src, "m021F")
    axis = vector(src, "axis021F")
    require(
        weights == (344, 288, 242, 239, 192, 160, 134) and sum(weights) == 1599,
        "Row orders",
    )
    require(
        axis == (144, 109, 73, 31, 0, 0, 0) and 246 + 2 * sum(axis) == 960,
        "Axis orders",
    )
    require(
        "model021F : Jet.Model := ⟨axis021F,0,0,246,Jet.Pack.terms grid021F⟩" in src,
        "Unexpected product",
    )
    table = coefficients(directory)
    if gpu or Path("/dev/nvidia0").exists():
        cuda = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
        cuda["dense"](table, weights, axis)
    else:
        expand(table, weights, axis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path("Erdos699"))
    parser.add_argument("--gpu", action="store_true", help="require CUDA and NVRTC")
    args = parser.parse_args()
    verify(args.directory, args.gpu)
