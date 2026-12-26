#!/usr/bin/env python3
"""Check the column-fourteen interpolation table with exact CUDA arithmetic."""

import json
import runpy
import sys
from pathlib import Path


def inputs(root):
    source = (root / "FourteenPlasma.lean").read_text(encoding="utf-8")
    data = (root / "FourteenData.lean").read_text(encoding="utf-8")

    def weights(name, size):
        block = source.split(f"def {name} (r : ℕ) : ℕ :=", 1)[1].split(".getD", 1)[0]
        values = json.loads(block)
        if len(values) != size or any(type(x) is not int or x < 0 for x in values):
            raise ValueError(f"Unexpected {name} vector")
        return values

    m = weights("m", 14)
    axis = weights("axis", 8) + [0] * 6
    table = json.loads(
        data.split("def data : List (List ℕ) :=", 1)[1].split("\n\n", 1)[0]
    )
    if len(table) != 73 or any(len(row) != 73 - i for i, row in enumerate(table)):
        raise ValueError("Expected a complete triangle of degree 72")
    if any(type(x) is not int or x < 0 for row in table for x in row):
        raise ValueError("Expected natural number coefficients")
    if sum(map(sum, table)) > 2**703 or sum(m) - 2 * sum(axis) - 72 != 306:
        raise ValueError("Coefficient or degree budget exceeded")
    return table, m, axis


if __name__ == "__main__":
    directory = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parents[1] / "Erdos699"
    )
    cuda = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
    cuda["dense"](*inputs(directory))
