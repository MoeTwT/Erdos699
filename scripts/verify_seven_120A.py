#!/usr/bin/env python3
"""Recompute the degree-302 interpolation product for peak positions 1, 2, 0.

Usage: python3 -I -B scripts/verify_seven_120A.py [directory-containing-Lean-files]
On NVIDIA hosts this uses CUDA and NVRTC. Otherwise it uses Python integers.
"""

from ast import literal_eval
from math import comb
from pathlib import Path
import re
import runpy
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vector(source, name):
    text = source.split(f"def {name} : ℕ → ℕ", 1)[1].split("\n\n", 1)[0]
    pairs = re.findall(r"\| (\d+|_) => (\d+)", text)
    require(pairs[-1] == ("_", "0") and len(pairs) <= 8 and
            [int(i) for i, _ in pairs[:-1]] == list(range(len(pairs)-1)), name)
    return tuple(int(v) for _, v in pairs[:-1]) + (0,)*(8-len(pairs))


def verify(directory):
    source = (directory/"SevenJet120AData.lean").read_text(encoding="utf-8")
    weights, axis = vector(source, "m120A"), vector(source, "axis120A")
    require(weights == (118,82,72,75,60,50,43) and sum(weights) == 500, "Row orders")
    require(axis == (43,30,20,7,0,0,0) and 102+2*sum(axis) == 302, "Axis orders")
    require("model120A : Jet.Model := ⟨axis120A,0,0,102,Pack.terms grid120A⟩" in source,
            "Unexpected product")
    data = source.split("grid120A : List (List ℕ) :=", 1)[1].split("\n\n", 1)[0]
    require(data.strip().startswith("sevenRows! "), "Expected literal rows")
    lines = literal_eval(data.strip().removeprefix("sevenRows! "))
    require(all(re.fullmatch(r"[0-9]+(?: [0-9]+)*", row) for row in lines),
            "Unexpected coefficient syntax")
    table = [list(map(int, row.split())) for row in lines]
    require([len(row) for row in table] == list(range(103,0,-1)), "Residual degree")
    require(all(type(v) is int and v > 0 for row in table for v in row),
            "Coefficients must be positive")
    weight = sum(map(sum, table))
    require(weight <= 2**1466 and weight*9**102 < 2**1791, "Coefficient bound")
    if Path("/dev/nvidia0").exists():
        gpu = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
        gpu["dense"](table, weights, axis)
        return
    checks = 0
    for s in range(7):
        for t in range(7-s):
            r = max(weights[s+t]-axis[s]-axis[t], 0)
            # Translate the powers of Y first, then those of X.
            # Each coefficient of total degree less than r must vanish.
            for b in range(r):
                y = [sum(c*comb(j,b)*(t-s)**(j-b)
                         for j,c in enumerate(row) if j >= b) for row in table]
                for a in range(r-b):
                    z = sum(c*comb(i,a)*(s-8)**(i-a)
                            for i,c in enumerate(y) if i >= a)
                    require(z == 0, f"Nonzero coefficient at {(s,t)} of order {(a,b)}")
                    checks += 1
    print(f"120A: degree 302, {sum(map(len, table))} positive coefficients, "
          f"{weight.bit_length()}-bit weight, 28 points, {checks} Taylor coefficients.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699"))
