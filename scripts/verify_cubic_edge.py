#!/usr/bin/env python3
"""Check both edge polynomials and their incompatible residues using exact integers."""
from ast import literal_eval
from math import comb
from pathlib import Path
import re
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def read_list(text, decl):
    data = text.split(decl, 1)[1].split("]", 1)[0] + "]"
    require(re.fullmatch(r"[\s\[\](),0-9-]+", data), f"Unexpected syntax for {decl}")
    return literal_eval(data.strip())


def verify_table(root, name, s, t, count, weight, boundary):
    src = (root / f"CubicEdgeEval{name}.lean").read_text(encoding="utf-8")
    terms = read_list(src, f"def terms{name} : List Term :=")
    require(len(terms) == len({(i,k) for _,i,k in terms}) == count, "Term count")
    require(all(c and i >= 0 and k >= 1 and 17*i + 14*k <= 17*(s+t)
                for c,i,k in terms), "Degree budget")
    require(sum(abs(c) for c,_,_ in terms) == weight <= 2**50, "Coefficient budget")
    top = [(c,i,k) for c,i,k in terms if 17*i + 14*k == 17*(s+t)]
    require(top == [boundary] and boundary[2] == 17 and abs(boundary[0]) <= 2**23,
            "Leading term")
    # Check all mixed Taylor coefficients directly, independently of
    # the factored identities in the Lean proof.
    checks = 0
    for x, order in ((1,s),(2,t)):
        for y in range(x+1):
            for a in range(order):
                for b in range(order-a):
                    value = sum(c*comb(i,a)*comb(k,b)*x**(i-a)*y**(k-b)
                                for c,i,k in terms if i >= a and k >= b)
                    require(value == 0, (name,x,y,a,b,value))
                    checks += 1
    # Divide each coefficient of n^i by j(j-1) and read the constant in n.
    for i in range(max(i for _,i,_ in terms) + 1):
        require(sum(c for c,u,_ in terms if u == i) == 0, (name,i,"at j=1"))
    src = (root / "CubicEdgeResidue.lean").read_text(encoding="utf-8")
    coeff = read_list(src, f"private def coeff{name} : List ℤ :=")
    product = [0] * (len(coeff)+2)
    for k, c in enumerate(coeff):
        product[k+2] += c
        product[k+1] -= c
    require({k:c for k,c in enumerate(product) if c} ==
            {k:c for c,i,k in terms if i == 0}, "Residue quotient")
    print(f"Table {name}: {count} terms, {checks} zero Taylor coefficients, weight {weight}.")
    return coeff


def obstructed(coeff, a, step):
    """Certify nonvanishing on every integer a + step*x modulo 2^20."""
    value = sum(c*a**k for k,c in enumerate(coeff))
    if value % 2**20 == 0:
        return False
    modulus = 2*(value & -value)
    return all(sum(c*comb(k,i)*a**(k-i)*step**i
                   for k,c in enumerate(coeff) if k >= i) % modulus == 0
               for i in range(1,len(coeff)))


def cover(tables, a=0, step=1):
    if any(obstructed(coeff,a,step) for coeff in tables):
        return (1,step)
    require(step < 2**20, f"Common residue {a}")
    l, x = cover(tables,a,step*2)
    r, y = cover(tables,a+step,step*2)
    return l+r, max(x,y)


def verify(root):
    f = verify_table(root,"A",9,6,136,26527037160,(9,1,17))
    g = verify_table(root,"B",12,8,222,540425205609578,(-6523848,6,17))
    leaves, width = cover([f,g])
    print(f"No common root modulo 2^20. Covered all integers in {leaves} classes, "
          f"largest modulus {width}.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699"))
