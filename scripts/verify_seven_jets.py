#!/usr/bin/env python3
"""Check the seventh-column Taylor products with integer arithmetic.

Usage: python3 -I -B scripts/verify_seven_jets.py [directory-containing-Lean-files]
"""
from math import comb
from pathlib import Path
import re
import runpy
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def vector(source, name):
    text = source.split(f"def {name} : ℕ → ℕ", 1)[1].split("\n\n", 1)[0]
    entries = re.findall(r"\| (\d+|_) => (\d+)", text)
    require(entries[-1] == ("_", "0") and 1 <= len(entries) <= 8 and
            [int(i) for i, _ in entries[:-1]] == list(range(len(entries)-1)), name)
    return [int(v) for _, v in entries[:-1]] + [0]*(8-len(entries))


def verify(source, name, degree, bound, expected_sum):
    m = vector(source, "m"+name)
    h = vector(source, "axis"+name)
    header = rf"model{name} : Jet.Model := ⟨axis{name},(\d+),(\d+),(\d+),terms{name}⟩"
    k, ell, d = map(int, re.search(header, source).groups())
    require(sum(m) == expected_sum <= 600 and max(m) <= 128, "Row weights")
    require(2*sum(h)+k+2*ell+d == degree, "Product degree")
    data = source.split(f"terms{name} : List Jet.Term := [", 1)[1].split("]", 1)[0]
    pattern = r"⟨(\d+),(\d+),(\d+)⟩"
    require(not re.sub(pattern, "", data).replace(",", "").strip(), "Unknown monomial")
    terms = [tuple(map(int, t)) for t in re.findall(pattern, data)]
    require(all(i+j <= d for i,j,_ in terms), "Residual degree")
    require(any(i+j == 0 and c > 0 for i,j,c in terms), "Constant coefficient")
    require(sum(c for _,_,c in terms) <= 2**bound, "Coefficient sum")

    # Translate the residual polynomial from (X−8,Y−8) to (X−s,Y−t).
    if Path("/dev/nvidia0").exists():
        gpu = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
        gpu["sparse"](terms, d, m, h, k, ell, skew=False)
        return
    checks = 0
    for s in range(7):
        for t in range(7-s):
            fixed = h[s]+h[t]+k*(s == t)+ell*(s*s+t*t+2 == 3*(s+t))
            order = max(0, m[s+t]-fixed)
            for a in range(order):
                for b in range(order-a):
                    coefficient = sum(c*comb(i,a)*comb(j,b)*(s-8)**(i-a)*(t-8)**(j-b)
                                      for i,j,c in terms if i >= a and j >= b)
                    require(coefficient == 0, f"Nonzero jet at {(s,t)} of order {(a,b)}")
                    checks += 1
    print(f"Degree {degree}: {len(terms)} terms, 28 points, {checks} Taylor coefficients.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify((root / "SevenJet130.lean").read_text(encoding="utf-8"), "130", 58, 256, 98)
    verify((root / "SevenJet103.lean").read_text(encoding="utf-8"), "103", 58, 256, 95)
