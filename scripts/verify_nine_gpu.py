#!/usr/bin/env python3
"""Check the column-nine interpolation certificates with exact CUDA arithmetic."""

import json
import re
import runpy
import sys
from pathlib import Path


def inputs(path):
    source = path.read_text(encoding="utf-8")
    split = f"public import Erdos699.{path.stem}Data\n" in source
    data = source
    if split:
        data = path.with_name(path.stem + "Data.lean").read_text(encoding="utf-8")
    nat = "Nat" if split else "ℕ"

    def weights(name):
        block = data.split(f"def {name} (r : {nat}) : {nat} :=", 1)[1].split(".getD", 1)[0]
        values = json.loads(block)
        if len(values) != 9 or any(type(x) is not int or x < 0 for x in values):
            raise ValueError(f"Unexpected {name} vector")
        return values

    m, axis = weights("m"), weights("axis")
    raw = data.split(f"def data : List (List {nat}) :=", 1)[1].split("\n\n", 1)[0].strip()
    if split:
        if not raw.startswith("sevenRows! "):
            raise ValueError("Expected packed decimal rows")
        rows = json.loads(raw.removeprefix("sevenRows! "))
        if not all(
            isinstance(row, str) and re.fullmatch(r"[0-9]+(?: [0-9]+)*", row)
            for row in rows
        ):
            raise ValueError("Invalid packed decimal row")
        table = [list(map(int, row.split(" "))) for row in rows]
    else:
        table = json.loads(raw)
    sizes = re.search(
        r"certificate \(L:=data\) \(D:=(\d+)\) \(B:=(\d+)\) \(M:=(\d+)\) \(A:=(\d+)\)",
        source,
    )
    bound = re.search(r"n\^(\d+) ≤ 2\^(\d+) \* ∏ p ∈ indices 9,", source)
    if not sizes or not bound:
        raise ValueError("Missing degree and coefficient bounds")
    d, weight, total, axes = map(int, sizes.groups())
    exponent, budget = map(int, bound.groups())
    if len(table) != d + 1 or any(len(row) != d + 1 - i for i, row in enumerate(table)):
        raise ValueError(f"Expected a complete triangle of degree {d}")
    if any(type(x) is not int or x <= 0 for row in table for x in row):
        raise ValueError("Expected positive natural coefficients")
    if (
        sum(m) != total
        or sum(axis) != axes
        or total - 2 * axes - d != exponent
        or sum(map(sum, table)) > 2**weight
        or 1680**total * 2**weight > 2**budget
    ):
        raise ValueError("Coefficient or degree budget exceeded")
    return table, m, axis


if __name__ == "__main__":
    directory = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parents[1] / "Erdos699"
    )
    cuda = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
    files = []
    for path in sorted(directory.glob("NinePoly[0-9]*.lean")):
        # Packed certificates have one data file and several point proofs.
        part = re.fullmatch(r"(NinePoly[0-9]+)(?:Data|J[0-9]+)", path.stem)
        if part:
            if not path.with_name(part[1] + ".lean").is_file():
                raise ValueError(f"Missing main certificate for {path.name}")
        else:
            files.append(path)
    if not files:
        raise ValueError("No column-nine certificates found")
    for path in files:
        print(path.stem, flush=True)
        cuda["dense"](*inputs(path))
