#!/usr/bin/env python3
"""Replay the four-prime fixed-slope calculation at index eight."""
from math import gcd, isqrt, prod
from pathlib import Path
import sys
import ast

def require(condition, message):
    if not condition:
        raise ValueError(message)

def prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))

def run(root):
    slopes = pairs = largest = loops = 0
    rows = []
    shifts = []
    for s in range(210):
        q = gcd(s,210)
        t0 = next((t for t in range(1,8) if gcd(s-t,210)==1),0)
        shifts.append(t0)
        for b in ([0,1] if s == 10 else [0]):
            t,B,M = ((4,6,35) if b else (1,3,35)) if s == 10 else (t0,1,210)
            for a in range(1,q//2+1):
                if 2*a == q or 3*a == q:
                    continue
                slopes += 1
                require(0 < t < 8, "No suitable shift")
                r = (s+210-t)%M
                v = pow(r,11,M)
                require(r*v%M == 1, "Inverse")
                C = B*prod(abs(a*t-q*u) for u in range(t+1))
                C //= gcd(C,M**50)
                require(C > 0, "Zero constant")
                largest = max(largest,C)
                for residue in [r,C*v%M]:
                    for u in range(residue,isqrt(C)+1,M):
                        loops += 1
                        if u == 0 or C%u:
                            continue
                        pairs += 1
                        for n in {u+t,C//u+t}:
                            j = a*n//q
                            if (n%210 != s or any(n%(p*p) == 0 for p in [2,3,5,7])
                                    or j*q != a*n or j <= 96 or j > n//2):
                                continue
                            rows.append((n,j))
    def witness(n,j):
        for p in range(11,n+1):
            if not prime(p) or n%p >= 8:
                continue
            z = 1
            while p**z <= n:
                if n%p**z < j%p**z:
                    return (p,1,z)
                z += 1
        raise ValueError((n,j))
    L = sorted(set(witness(n,j) for n,j in rows))
    print("slopes",slopes,"loops",loops,"pairs",pairs,"rows",len(rows),"maxC",largest,flush=True)
    source = (root / "RowEightPowers.lean").read_text(encoding="utf-8")
    listed = ast.literal_eval(source.split("private def list8 : List Digit :=",1)[1].split("private",1)[0].strip())
    require(listed == L, "Digit witness list differs")
    text = (root / "RowEightCheck.lean").read_text(encoding="utf-8")
    given = ast.literal_eval(text.split("def shifts : List ℕ :=",1)[1].split("def mode",1)[0].strip())
    require(given == shifts, "Shift list differs")
    return L,shifts

if __name__ == "__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699"))
