#!/usr/bin/env python3
"""Check both signed tables by exact expansion at all 28 grid points."""

import argparse
import re
import runpy
from ast import literal_eval
from math import comb
from pathlib import Path


def require(h, reason):
    if not h:
        raise ValueError(reason)


def vector(src, name):
    block = src.split(f"def {name} : ℕ → ℕ\n", 1)[1].split("\n\n", 1)[0]
    raw = re.findall(r"\| (\d+|_) => (\d+)", block)
    require(
        raw[-1] == ("_", "0")
        and [int(i) for i, v in raw[:-1]] == list(range(len(raw) - 1)),
        name,
    )
    return tuple(int(v) for i, v in raw[:-1]) + (0,) * (8 - len(raw))


def table(src, name, d):
    block = src.split(f"def {name} : List (List ℕ) := ", 1)[1].split("\n\n", 1)[0]
    require(block.startswith("sevenRows! "), "Table syntax")
    lines = literal_eval(block.removeprefix("sevenRows! "))
    require(
        len(lines) <= d + 1
        and all(re.fullmatch(r"[0-9]+(?: [0-9]+)*", r) for r in lines),
        "Literal syntax",
    )
    rows = [list(map(int, r.split())) for r in lines]
    rows.extend([] for _ in range(d + 1 - len(rows)))
    for i, r in enumerate(rows):
        require(len(r) <= d + 1 - i, "Degree")
        r.extend([0] * (d + 1 - i - len(r)))
    require(all(type(c) is int and c >= 0 for r in rows for c in r), "Signs")
    return {(i, j): c for i, r in enumerate(rows) for j, c in enumerate(r)}


def verify(path, tag, m, axis, d, total, B, K, u, v, gpu):
    src = "".join(
        (path / f"SevenJet{tag}{suffix}.lean").read_text(encoding="utf-8")
        for suffix in ["First", "Data"]
    )
    proof = (path / f"SevenJet{tag}.lean").read_text(encoding="utf-8")
    require(m == vector(src, "m" + tag), "Orders")
    require(
        axis == vector(src, "axis" + tag) and d + 2 * sum(axis) == total, "Fixed powers"
    )
    require(f"{u} {v} = true" in proof, "Combination")
    polys = []
    count = 0
    for x in ["A", "B"]:
        name = tag + x
        require(
            f"model{name} : Jet.Model := ⟨axis{tag},0,0,{d},Jet.Pack.terms pos{name}⟩"
            in src,
            "Model",
        )
        P = table(src, "pos" + name, d)
        Q = table(src, "neg" + name, d)
        H = sum(P.values()) + sum(Q.values())
        require(H <= 2**B and H * 9**d < 2**K, "Coefficient bound")
        A = {k: c - Q[k] for k, c in P.items()}
        polys.append(A)
    if gpu:
        check = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))[
            "check"
        ]
        check(polys, d, m, axis, u, v, 3)
        return
    for name, A in zip(("A", "B"), polys):
        for s in range(7):
            for t in range(7 - s):
                r = max(0, m[s + t] - axis[s] - axis[t])
                for b in range(r):
                    W = [comb(j, b) * (t - s) ** (j - b) for j in range(b, d + 1)]
                    Y = [
                        sum(A[i, j] * W[j - b] for j in range(b, d - i + 1))
                        for i in range(d + 1)
                    ]
                    for a in range(r - b):
                        z = sum(
                            c * comb(i, a) * (s - 8) ** (i - a)
                            for i, c in enumerate(Y)
                            if i >= a
                        )
                        require(z == 0, f"Jet {name} at {(s, t)} degree {(a, b)}")
                        count += 1
    for i in range(d + 4):
        for j in range(d + 4 - i):
            c = sum(
                w * A.get((i - x, j - y), 0)
                for A, U in zip(polys, [u, v])
                for x, y, w in U
            )
            require(c > 0, f"Cubic combination at {(i, j)}")
    print(
        f"{tag} degree {total}, residual degree {d}, {count} vanishing Taylor coefficients, strictly positive cubic combination."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "Erdos699",
    )
    parser.add_argument(
        "--gpu", action="store_true", help="require the CUDA driver and NVRTC"
    )
    args = parser.parse_args()
    gpu = args.gpu or Path("/dev/nvidia0").exists()
    path = args.directory
    verify(
        path,
        "102B",
        (180, 136, 118, 120, 96, 80, 68),
        (70, 51, 34, 13, 0, 0, 0),
        145,
        481,
        5868,
        6329,
        [
            (0, 0, 9090),
            (0, 1, 548734),
            (0, 2, -1048576),
            (0, 3, 431079),
            (1, 0, -548734),
            (1, 1, -154054),
            (1, 2, -181960),
            (2, 0, 24871),
            (2, 1, 7155),
            (3, 0, 342),
        ],
        [
            (0, 0, -18112),
            (0, 1, -144899),
            (0, 2, 168754),
            (0, 3, -65183),
            (1, 0, -144899),
            (1, 1, -17704),
            (1, 2, 19505),
            (2, 0, -12273),
            (2, 1, -2392),
            (3, 0, -209),
        ],
        gpu,
    )
