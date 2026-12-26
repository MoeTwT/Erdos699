#!/usr/bin/env python3
"""Recompute the integer interpolation checks in the basis (x−8, y−x).

Usage: python3 -I -B scripts/verify_seven_skew.py [directory-containing-Lean-files]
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


def verify(root, name, expected, degree, bound, term_count):
    source = (root/f"SevenJet{name}.lean").read_text(encoding="utf-8")
    m, h = vector(source, "m"+name), vector(source, "axis"+name)
    require(m == expected and max(m) <= 128 and sum(m) <= 500, "Row weights")
    pattern = rf"model{name} : Jet.Model := ⟨axis{name},(\d+),(\d+),(\d+),terms{name}⟩"
    k, ell, d = map(int, re.search(pattern, source).groups())
    require(2*sum(h)+k+2*ell+d == degree, "Product degree")
    data = source.split(f"terms{name} : List Jet.Term := [", 1)[1].split("]", 1)[0]
    pattern = r"⟨(\d+),(\d+),(\d+)⟩"
    require(not re.sub(pattern, "", data).replace(",", "").strip(), "Unknown monomial")
    terms = [tuple(map(int, t)) for t in re.findall(pattern, data)]
    require(len(terms) == len({(i,j) for i,j,_ in terms}) == term_count, "Monomial count")
    require(all(i+j <= d for i,j,_ in terms), "Residual degree")
    require(any(i+j == 0 and c > 0 for i,j,c in terms), "Constant coefficient")
    weight = sum(c for _,_,c in terms)
    require(weight <= 2**bound, "Coefficient sum")
    if Path("/dev/nvidia0").exists():
        gpu = runpy.run_path(str(Path(__file__).with_name("seven_jet_cuda.py")))
        gpu["sparse"](terms, d, m, h, k, ell, skew=True)
        return
    checks = 0
    for s in range(7):
        for t in range(7-s):
            fixed = h[s]+h[t]+k*(s == t)+ell*(s*s+t*t+2 == 3*(s+t))
            order = max(0, m[s+t]-fixed)
            # The translated variables are x−s and (y−x)−(t−s).
            for a in range(order):
                for b in range(order-a):
                    z = sum(c*comb(i,a)*comb(j,b)*(s-8)**(i-a)*(t-s)**(j-b)
                            for i,j,c in terms if i >= a and j >= b)
                    require(z == 0, f"{name}: nonzero jet at {(s,t)} of order {(a,b)}")
                    checks += 1
    print(f"{name}: degree {degree}, {len(terms)} terms, {weight.bit_length()}-bit weight, "
          f"28 points, {checks} Taylor coefficients.")


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify(directory, "031", [27, 22, 26, 14, 15, 13, 11], 79, 256, 495)
    verify(directory, "013", [32, 27, 34, 18, 20, 17, 14], 102, 512, 944)
