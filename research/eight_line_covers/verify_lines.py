"""Verify weighted line covers on the triangular grid i,j >= 0, i+j < 8.

An entry X gives the four levels in millionths, ordered by the primes 2,3,5,7.
The four digits of its key give the positions. The weight list beta uses
increasing i+j and then increasing i. Each element [A,B,C,w] of lines
represents A*i+B*j=C with weight w. The integer N scales every weight.
The check concerns only the line cover and the requested row weights.
"""
import json
import sys
from pathlib import Path


def require(test):
    if not test:
        raise ValueError("invalid line certificate")


def verify(z, record):
    require(len(z) == 4 and set(z) <= set("01234567"))
    X, N, beta, lines = (record[k] for k in ("X", "N", "beta", "lines"))
    points = [(i, t - i) for t in range(8) for i in range(t + 1)]
    require(type(N) is int and N > 0)
    require(len(X) == 4 and all(type(x) is int and 0 <= x <= 10**6 for x in X))
    require(len(beta) == len(points) and all(type(b) is int and b >= 0 for b in beta))
    cover = [0] * len(points)
    total = 0
    for line in lines:
        require(len(line) == 4 and all(type(u) is int for u in line))
        A, B, C, w = line
        require((A or B) and w > 0)
        total += w
        mass = 0
        for k, (i, j) in enumerate(points):
            if A * i + B * j == C:
                mass += beta[k]
                cover[k] += w
        require(mass <= N)
    require(total <= N)
    require(all(b <= u for b, u in zip(beta, cover)))
    for t in range(8):
        x = sum(a for a, s in zip(X, z) if int(s) == t)
        mass = sum(v for v, (i, j) in zip(beta, points) if i + j == t)
        require(x <= 10**6 and mass * 10**6 >= (10**6 - x) * N)
    return total, N


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("line_covers.json")
    records = json.loads(source.read_text())
    require(records)
    for z, record in sorted(records.items()):
        total, scale = verify(z, record)
        print(f"{z}  {total}/{scale}")
