#!/usr/bin/env python3
"""Check the seven new rows and the three weighted bounds in SevenMiddleFive.

Run python3 -I -B scripts/verify_seven_middle_five.py [Lean directory].
For a separate staging directory, add the directory with the old Lean sources.
"""

from math import prod
from pathlib import Path
import re
from runpy import run_path
import sys


tight = run_path(str(Path(__file__).with_name("verify_seven_tight_pair.py")))
require, number = tight["require"], tight["number"]
primes = (2, 3, 5)


def row(source, name, joint=False):
    atom = r"(?:\d+\*)?\d+(?:\^\d+)?"
    cost = rf"⟨\s*{atom}(?:\s*,\s*{atom}){{4}}\s*⟩"
    n, m, kind = (3, 10, "DynamicAP") if joint else (2, 14, "TightPair")
    body = rf"⟨\s*{cost}(?:\s*,\s*{cost}){{{n-1}}}(?:\s*,\s*{atom}){{{m}}}\s*⟩"
    pattern = (rf"private\s+def\s+{name}\s*:\s*{kind}\.Row\s*:=\s*({body})\s*"
               rf"private\s+theorem\s+{name}_ok\s*:\s*{name}\.ok\s*:=\s*by\s+decide\s+\+kernel\b")
    matches = re.findall(pattern, source)
    require(len(matches) == 1, f"Missing or malformed {name} row")
    return tuple(map(number, re.findall(atom, matches[0])))


def pair(source, b, c):
    data = row(source, f"side{b}")
    caps = tight["numeric"](data)
    require(caps == {3:b, 5:c}, f"Unexpected pair {caps}")
    x,y,z = data[13:16]
    t,L = data[-2:]
    if L != 1:
        h = x//2
        require(x == 2*h and y == z and min(h,y) > 0, "Gain direction")
        V,W = (h+y)**(h+y), 4**h * L * h**h * y**y
        require(((h+y+1)*t)**2 * W**t <= V**t and (t+1)**2 * W <= t**2 * V,
                "Common divisor growth")
    return 0,b,c


def joint(source):
    data = row(source, "joint2085", True)
    costs = [data[i:i+5] for i in (0,5,10)]
    x,y,z,M,N,E,G,H,t,L = data[15:]
    require([(p,u) for p,u,*_ in costs] == [(5,2),(2,3),(3,1)], "Joint factors")
    require(min(M,N)>25 and min(E,G,t)>0 and H>1 and L==1, "Joint seed")
    require(M**(x+y+z) <= E*(M-25)**y*(M-24)**z, "First joint form")
    require(24**(x+y)*N**(x+y+z) <= G*(N-1)**x*(N-25)**y, "Second joint form")
    S = prod(U for p,u,U,a,b in costs)
    require(E*H<=S and G<=S and 2*M**3<=600*H, "Joint growth")
    require(66*24**2*N**3*G**t<=600*S**t and H**t<=2**1048576, "Joint error")
    for (p,u,U,a,b),w,e in zip(costs,(2,1,1),(x+z,x+y,x+y),strict=True):
        require(1<=U<=p**(u*e) and U**4800<=H**(a*w), f"Joint main cost at {p}")
        require((U**2*p**u)**2400<=2**(524288*b*w), f"Joint rounding cost at {p}")
    edge = tuple(a+b for p,u,U,a,b in sorted(costs))
    require(edge==(1511,802,2085), "Joint conclusion")
    return edge


def edge(p, u, q, v):
    return tuple({p:u,q:v}.get(k,0) for k in primes)


def prior(root):
    """Read the endpoints of previously verified pair comparisons."""
    def source(name):
        return (root / f"Seven{name}.lean").read_text(encoding="utf-8")

    rows = [tuple(map(int,s.split(","))) for s in re.findall(r"⟨([\d,\s]+)⟩",source("JetCaps58"))]
    require(len(rows)==37, "Jet rows")
    jet = []
    for r in rows:
        a,b,c,d = r[-4:]
        jet.append(edge(r[0],a+b,r[1],c+d))

    def endpoint(name, lemma):
        bound = r"Peaks\.Ten\.level\s+n\s+7\s+(\d+)\s*≤\s*(\d+)"
        pattern = rf"theorem\s+{lemma}\b[^:]*?\{{n : ℕ\}}\s*\(hn : 2\^524288 ≤ n\)\s*:\s*"
        m = re.search(pattern+bound+rf"\s*∨\s*"+bound,source(name))
        require(m is not None, f"Missing endpoint {lemma}")
        return edge(*map(int,m.groups()))

    shared = [jet[22],jet[23],endpoint("Caps","cap21")]
    first = shared + [jet[i] for i in (1,26,28,31,33,35)] + [
        endpoint("Caps","cap20"),endpoint("Ratio012","ratio012a")]
    second = shared + [endpoint("RatioMore","ratio32a"),endpoint("RatioFinal","ratio_2086_1720")]
    second += [endpoint("RatioGap",f"ratio_{s}") for s in ("2176_1686","2232_1522","1613_2175")]
    return first,second


def check(source, name, edges, limit, weights, expected):
    block = source.split(f"private theorem split_{name} ",1)[1].split(":= by",1)[0]
    clauses = re.findall(r"\(h\d+\s*:\s*([^()]+)\)",block)
    supplied = []
    for clause in clauses:
        require(re.fullmatch(r"[abc] ≤ \d+(?: ∨ [abc] ≤ \d+){1,2}",clause), "Malformed clause")
        values = dict(re.findall(r"([abc]) ≤ (\d+)",clause))
        supplied.append(tuple(int(values.get(k,0)) for k in "abc"))
    require(sorted(supplied)==sorted(edges),f"Unexpected clauses for {name}")
    # Every branch cuts one coordinate of an upper box. Keep only maximal
    # boxes, since the three objective functions are coordinatewise increasing.
    corners = {limit}
    for cap in edges:
        cut = set()
        for u in corners:
            if any(v and a<=v for a,v in zip(u,cap)):
                cut.add(u)
                continue
            for i,v in enumerate(cap):
                if v>=1097:
                    cut.add(u[:i]+(v,)+u[i+1:])
        corners = {u for u in cut if not any(u!=v and all(a<=b for a,b in zip(u,v)) for v in cut)}
    maxima = tuple(max(sum(x*y for x,y in zip(u,w)) for u in corners) for w in weights)
    require(maxima==expected and max(maxima)<405568, f"Weighted maxima {maxima}")
    print(f"{name} with upper box {limit} gives maxima {maxima} below 405568.")


def verify(root, old):
    source = (root/"SevenMiddleFive.lean").read_text(encoding="utf-8")
    first,second = prior(old)
    first += [pair(source,1832,1533),pair(source,1735,1802),joint(source)]
    caps = tight["verify"](tight["read"]((root/"SevenTightPair.lean").read_text(encoding="utf-8")))
    second.append((caps[2],caps[3],0))
    second += [pair(source,b,c) for b,c in ((2145,1216),(2076,1319),(2050,1359),(2031,1392))]
    check(source,"two",first,(1602,2400,2400),[(95,59,78),(59,95,78)],(405562,405437))
    check(source,"five",second,(2400,2400,1442),[(59,95,78)],(405560,))


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify(root,Path(sys.argv[2]) if len(sys.argv)>2 else root)
