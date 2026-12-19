#!/usr/bin/env python3
"""Replay exact slopes, divisor pairs and selected carry digits."""
from math import isqrt, prod
from pathlib import Path
from ast import literal_eval
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % d for d in range(2,isqrt(p)+1))


def shift(s):
    return 1 if s in [0,2] else 2 if s in [1,3] else s-1


def verify(i, e, f, source):
    B = 5 if i == 5 else 1
    L = literal_eval(source.split(f"private def list{i} : List Digit :=",1)[1].split("private",1)[0].strip())
    require(f"check {i} {e} {f} list{i} = true" in source, "Wrong powers")
    slopes = pairs = rows = maxC = 0
    for s in range(6):
        t = shift(s)
        q = B * (2**e if s%2 == 0 else 1) * (3**f if s%3 == 0 else 1)
        for a in range(1,q//2+1):
            slopes += 1
            require(t < i and (s-t)%6 in (1,5), "Bad shift")
            C = B * prod(abs(a*t-q*r) for r in range(t+1))
            require(C > 0, "Zero constant")
            maxC = max(C,maxC)
            for d in range(1,isqrt(C)+1):
                if C%d:
                    continue
                pairs += 1
                for n in {d+t,C//d+t}:
                    j = a*n//q
                    if (n%6 != s or n%2**(e+1) == 0 or n%3**(f+1) == 0
                            or j*q != a*n or j <= 12*i or j > n//2):
                        continue
                    rows += 1
                    require(any(prime(p) and i <= p and min(u,v)>0 and
                                n%p**u < i%p**u and n%p**v < j%p**v
                                for p,u,v in L), f"Missing prime n={n}, j={j}")
    print(f"i={i}: {slopes} slopes, {pairs} divisor pairs, {rows} compatible rows, max C = {maxC}.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    source = (root / "RowPowers.lean").read_text(encoding="utf-8")
    verify(4,4,3,source)
    verify(5,3,2,source)
