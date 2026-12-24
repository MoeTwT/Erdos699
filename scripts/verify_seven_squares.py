#!/usr/bin/env python3
"""Cross-check both square-difference certificates for ordered offsets (0,1,2)."""

from math import gcd, prod
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_floors(x, y, z, pos, neg):
    left, right = [x, y, z] + pos * 2, [x + y + z] + neg * 2
    require(sum(left) == sum(right) and min(left) > 0, "Unbalanced factorial ratio")
    for k in left:
        for i in range(k):
            require(sum(u*i//k for u in left) <= sum(u*i//k for u in right),
                    f"Floor inequality at {i}/{k}")
    return sum(left)


def verify(source, label, caps):
    decl = source.split(f"def row{label} : Row :=", 1)[1].split("\n\n", 1)[0]
    require(re.fullmatch(r"[\s,⟨⟩\[\]0-9]+", decl), "Unexpected row syntax")
    nums = [int(i) for i in re.findall(r"\d+", decl)]
    layers = [nums[i:i+3] for i in range(0, 9, 3)]
    x, y, z, m, n, e, g, h, t, ell, p1, p2, q1, q2 = nums[9:]
    a, b, d = 128, 125, 3
    u, v, w = [p**layer[0] for p, layer in zip([2, 3, 5], layers)]
    s = u*v*w*ell
    require(b + d == a < min(m, n) and e > 0 and h > 1, "Seed size")
    require(a**(x+z) % u == b**(x+y) % w == d**(y+z) % v == 0
            and gcd(a*b, v) == 1, "Divisibility and coprimality")
    require(d**(y+z)*m**(x+y+z) <= (m-a)**y*(m-b)**z*e, "First estimate")
    require(b**(x+y)*n**(x+y+z) <= (n-d)**x*(n-a)**y*g, "Second estimate")
    require(max(e*h*h, g*h) <= s, "Common factor")
    require(2*d*d*m**3 <= a*b*h*h and 8*b*b*n**3 <= a*b*h, "Remainders")
    require(t > 0 and h**t <= 1 << 524288, "Lower row cutoff")
    for (step, lo, loss), (p, extra, degree), cap in zip(
            layers, [(2, 7, 2), (3, 0, 1), (5, 3, 2)], caps):
        require(p**(2400*step) <= h**(lo*degree), f"Main exponent at {p}")
        require(p**(2400*(2*step+extra)) <= 1 << (524288*loss*degree),
                f"Rounding loss at {p}")
        require(lo + loss == cap, f"Incorrect level at {p}")
    pos, neg = [p1, p2], [q1, q2]
    count = check_floors(x, y, z, pos, neg) + check_floors(z, y, x, pos, neg)
    k = max(y, sum(neg)) + 1
    upper = prod(i**i for i in pos)
    lower = prod(i**i for i in neg)*ell
    require((k*t)**3*lower**t <= upper**t and (t+1)**3*lower <= t**3*upper,
            "Factorial growth")
    stmt = source.split(f"theorem square012{label.lower()} ", 1)[1].split(":=", 1)[0]
    require(re.findall(r"Ten.level n 7 (\d+) ≤ (\d+)", stmt) ==
            [(str(p), str(c)) for p, c in zip([2, 3, 5], caps)], "Statement mismatch")
    print(f"Square {label}: {count} floor comparisons, levels {caps}")


if __name__ == "__main__":
    directory = Path(sys.argv[1] if len(sys.argv) > 1 else "Erdos699")
    text = (directory/"SevenSquareBounds.lean").read_text(encoding="utf-8")
    verify(text, "A", (1722, 781, 1984))
    verify(text, "B", (1734, 786, 1982))
