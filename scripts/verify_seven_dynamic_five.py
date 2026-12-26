#!/usr/bin/env python3
"""Recompute the dynamic 25/24 estimate directly from its Lean source.

Usage: python3 -I -B scripts/verify_seven_dynamic_five.py [directory-containing-Lean-files]
"""

from math import prod
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(term):
    m = re.fullmatch(r"(?:(\d+)\*)?(\d+)(?:\^(\d+))?", term.strip())
    require(m is not None, f"Unexpected expression: {term}")
    coeff, base, power = m.groups()
    return int(coeff or 1) * int(base)**int(power or 1)


def read(source):
    atom = r"(?:\d+\*)?\d+(?:\^\d+)?"
    cost = rf"⟨\s*{atom}(?:\s*,\s*{atom}){{4}}\s*⟩"
    body = rf"⟨\s*{cost}\s*,\s*{cost}\s*,\s*{cost}(?:\s*,\s*{atom}){{10}}\s*⟩"
    pattern = (rf"\bdef\s+atFive\s*:\s*Row\s*:=\s*({body})\s*"
               r"theorem\s+atFive_ok\s*:\s*atFive\.ok\s*:=\s*by\s+decide\s+\+kernel\b")
    matches = re.findall(pattern, source)
    require(len(matches) == 1, "Missing or malformed atFive row")
    return tuple(map(number, re.findall(atom, matches[0])))


def verify(values):
    costs = [values[i:i+5] for i in (0, 5, 10)]
    x,y,z,M,N,E,G,H,t,L = values[15:]
    require([(p,u) for p,u,*_ in costs] == [(5,2),(2,3),(3,1)], "Prime order and bases")
    A, B = 25, 24
    require(A < min(M,N) and min(E,G,t,L) > 0 and H > 1, "Seed arithmetic")
    require(M**(x+y+z) <= E*(M-A)**y*(M-B)**z, "First form")
    require(B**(x+y)*N**(x+y+z) <= G*(N-1)**x*(N-A)**y, "Second form")
    S = L * prod(U for p,u,U,a,b in costs)
    require(E*H <= S and G <= S and 2*M**3 <= A*B*H, "Growth budget")
    require(66*B**2*N**3*G**t <= A*B*S**t, "Error term")
    require(H**t <= 2**1048576, "Starting height")
    for (p,u,U,a,b),w,e in zip(costs, (2,1,1), (x+z,x+y,x+y)):
        require(1 <= U <= p**(u*e), f"Block size at {p}")
        require(U**4800 <= H**(a*w), f"Main cost at {p}")
        require((U**2*p**u)**2400 <= 2**(524288*b*w), f"Rounding cost at {p}")
    h = x//2
    require(x == 2*h and y == z and min(h,y) > 0, "Gain direction")
    V,W = (h+y)**(h+y), 4**h * L * h**h * y**y
    require(((h+y+1)*t)**2 * W**t <= V**t and (t+1)**2 * W <= t**2 * V,
            "Common divisor growth")
    caps = tuple(a+b for p,u,U,a,b in sorted(costs))
    require(caps == (1939,1197,1759), "Level bounds")
    require(all(c < v for c,v in zip(caps,(1940,1776,1760))), "Target vector")
    return caps


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    caps = verify(read((root/"SevenDynamicFive.lean").read_text(encoding="utf-8")))
    print(f"Verified dynamic 25/24 estimate with caps {caps} in prime order (2, 3, 5).")
