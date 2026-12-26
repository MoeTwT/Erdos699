#!/usr/bin/env python3
"""Recompute the degree-108 interpolation product for peak positions 2, 1, 0.

Usage: python3 -I -B scripts/verify_seven_210.py [directory-containing-Lean-files]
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
    source = (directory/"SevenJet210.lean").read_text(encoding="utf-8")
    weights, axis = vector(source, "m210"), vector(source, "axis210")
    require(weights == (32,34,28,27,21,18,15) and sum(weights) == 175, "Row orders")
    require(axis == (16,13,9,4,0,0,0) and 24+2*sum(axis) == 108, "Axis orders")
    require("model210 : Jet.Model := ⟨axis210,0,0,24,Pack.terms grid210⟩" in source,
            "Unexpected product")
    data = source.split("grid210 : List (List ℕ) :=", 1)[1].split("\n\n", 1)[0]
    require(re.fullmatch(r"[\s,\[\]0-9]+", data), "Unexpected coefficient syntax")
    table = literal_eval(data.strip())
    require([len(row) for row in table] == list(range(25,0,-1)), "Residual degree")
    require(all(type(v) is int and v > 0 for row in table for v in row),
            "Coefficients must be positive")
    weight = sum(map(sum, table))
    require(weight <= 2**256 and weight*9**24 < 2**336, "Coefficient bound")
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
    print(f"210: degree 108, {sum(map(len, table))} positive coefficients, "
          f"{weight.bit_length()}-bit weight, 28 points, {checks} Taylor coefficients.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699"))
