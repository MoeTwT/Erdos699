#!/usr/bin/env python3
"""Exact replay of the fixed-slope exclusions in columns 6 and 7."""
from math import gcd, isqrt, prod
from pathlib import Path
import sys
import ast


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))


def verify(i, e, f, g, root):
    B = 7 if i == 7 else 1
    slopes = pairs = largest = loops = 0
    rows = []
    shifts = []
    for s in range(30):
        q = B*(2**e if s%2 == 0 else 1)*(3**f if s%3 == 0 else 1)*(5**g if s%5 == 0 else 1)
        t = next((t for t in range(1,i) if gcd(s-t,30)==1),0)
        shifts.append(t)
        for a in range(1,q//2+1):
            slopes += 1
            require(0 < t < i, "No suitable shift")
            r = (s+30-t)%30
            v = pow(r,3,30)
            require(r*v%30 == 1, "Inverse modulo 30")
            C = B*prod(abs(a*t-q*u) for u in range(t+1))
            C //= gcd(C,30**50)
            require(C > 0, "Zero constant")
            largest = max(largest,C)
            for u in range(1,isqrt(C)+1):
                if u%30 not in [r,C*v%30]:
                    continue
                loops += 1
                if C%u:
                    continue
                pairs += 1
                for n in {u+t,C//u+t}:
                    j = a*n//q
                    if (n%30 != s or n%2**(e+1) == 0 or n%3**(f+1) == 0 or n%5**(g+1) == 0
                            or j*q != a*n or j <= 12*i or j > n//2):
                        continue
                    rows.append((n,j))
    def witness(n,j):
        for p in range(7,n+1):
            if not prime(p):
                continue
            def carry(k):
                h = 1
                while p**h <= n:
                    if n%p**h < k%p**h:
                        return h
                    h += 1
                return 0
            d = carry(i)
            if d and (z := carry(j)):
                return (p,d,z)
        raise ValueError((n,j))
    L = sorted(set(witness(n,j) for n,j in rows))
    source = (root / "RowSixPowers.lean").read_text(encoding="utf-8")
    require(f"Six.check {i} {e} {f} {g} list{i} = true" in source, "Wrong powers")
    listed = ast.literal_eval(source.split(f"private def list{i} : List Digit :=",1)[1].split("private",1)[0].strip())
    require(listed == L, "Digit witness list differs")
    text = (root / "RowSixCheck.lean").read_text(encoding="utf-8")
    given = ast.literal_eval(text.split("def shifts : List ℕ :=",1)[1].split("def check",1)[0].strip())
    require(len(given)==30 and all(a==b or (i==6 and a==0 and b==6) for a,b in zip(shifts,given)),
            "Shift list differs")
    print(i,e,f,g,"slopes",slopes,"loops",loops,"pairs",pairs,"rows",len(rows),"maxC",largest,flush=True)
    return L,shifts


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    for i,e,f,g in [(6,2,2,1),(7,1,1,1)]:
        verify(i,e,f,g,root)
