#!/usr/bin/env python3
"""Recompute all certificate data for Erdos699.edge_powers.

Usage: python3 verify_edge.py [directory-containing-Lean-files].
Only Python's standard library and exact integer arithmetic are used.
Each branching certificate is traversed with both children required.
"""
from ast import literal_eval
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys

TIERS = [(4,1,0),(6,2,0)]
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p)+1))


def primes(i):
    return [p for p in range(i) if prime(p)]


def verify_tree(text, caps, edges, target):
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", text))
    nodes = 0

    def walk():
        nonlocal nodes
        nodes += 1
        kind = next(tokens)
        if kind == ".leaf":
            require(sum(caps.values()) <= target, "Leaf cost exceeds bound")
            return
        require(kind == ".split", "Missing branch")
        edge = edges[int(next(tokens))]
        for p, bound in edge:
            old = caps[p]
            caps[p] = min(old, bound)
            walk()
            caps[p] = old

    walk()
    require(next(tokens, None) is None, "Unexpected extra nodes")
    return nodes


def verify_seed(numbers):
    p,q,u,v,A,B,D,P,Q,x,y,z,R,T,H,t,a,b,c,d = numbers
    require(p > 0 and q > 0 and p**u == P and q**v == Q, "Powers in seed")
    require(A == B+D and min(B,D,x,y,z,R) > 0 and H > 1 and A%P == B%Q == 0,
            "Seed arithmetic")
    require((x+y+z)**(x+y+z) <= x**x*(y+z)**(y+z)*R, "First binomial bound")
    require((z+y)**(z+y) <= z**z*y**y*T, "Second binomial bound")
    S = P**(x+z) * Q**(x+y)
    E = A**x * D**(y+z) * R
    G = A**(x+z)*B**y*T
    require(E*H <= S and G <= S and 2*(x+y+z)**2*D**2 <= P*Q*H, "Main term")
    require(2*33*(z+y)*A*B*G**t <= P*Q*S**t and H**t <= 2**32768, "Error term")
    for W,e,j,l,m in ((P,x+z,1,a,b),(Q,x+y,2,c,d)):
        require(W**(1200*e) <= H**l and W**(1200*(2*e+j)) <= 2**(32768*m),
                "Tail height cost")
    return ((p,a+b),(q,c+d))


def verify_tail(root):
    source = (root / "EdgeLow.lean").read_text(encoding="utf-8")
    for i, target in ((4,2110),(6,2904)):
        text = source.split(f"private def rows{i} :",1)[1].split("private theorem",1)[0]
        rows = re.findall(r"⟨([\d, ]+)⟩",text)
        edges = [verify_seed(tuple(map(int,r.split(",")))) for r in rows]
        tree = text.split(": Tree :=",1)[1]
        caps = dict.fromkeys(primes(i),1200)
        nodes = verify_tree(tree, caps, edges, target)
        print(f"Verified tier {i} with {len(edges)} seeds and {nodes} tree nodes.")


def verify_middle(root):
    a = 1024
    bands = nodes = inverses = 0
    for part in ["EdgeCRT"]:
        text = (root / f"{part}.lean").read_text(encoding="utf-8")
        body = text.split("private def bands : List Band := [",1)[1].split("private theorem",1)[0]
        endpoints = list(re.finditer(r"^  \((\d+), \[$",body,re.M))
        start = a
        for pos, m in enumerate(endpoints):
            b = int(m[1])
            require(a < b, "Bad dyadic interval")
            chunk = body[m.end():endpoints[pos+1].start() if pos+1 < len(endpoints) else len(body)]
            rows = re.findall(r"^    \((\d[\d, ]+)\)",chunk,re.M)
            edges = []
            for row in rows:
                p,q,e,f,z,u,v = map(int,row.split(","))
                require(min(p,q)>0 and p**(3*e)<=2**u and q**(3*f)<=2**v, "CRT cost")
                x,y = p**(e+1), q**(f+1)
                require(z*x%y == 1 and x*y >= 2**b, "CRT inverse")
                for k in range(1,34):
                    r = z*k % y
                    require(x*min(r,y-r) >= 2**b, "CRT obstruction")
                edges.append(((p,u),(q,v)))
            inverses += len(edges)
            certs = re.findall(r"^    \(\((\d+),(\d+),(\d+),(\[[\d, ]+\])\), (.*)$",chunk,re.M)
            require(len(certs) == len(TIERS), "Missing tier")
            for (j,d,c,ps,t), expected in zip(certs,TIERS):
                i,d,c = int(j),int(d),int(c)
                require((i,d,c) == expected and literal_eval(ps) == primes(i), "Wrong tier")
                caps = dict.fromkeys(primes(i),3*b)
                target = a*(3*len(caps)-d)-3*c
                nodes += verify_tree(t,caps,edges,target)
            a = b
            bands += 1
        require(f"run {a} {start} bands" in text, "Wrong segment endpoints")
    require(a == 32768, "Incomplete dyadic cover")
    print(f"Verified {bands} bands, {inverses} modular inverses and {nodes} tree nodes.")


def verify_comparison():
    require(14*4800 + 25*2110 < 25*4800, "Comparison at four")
    require(21*7541+40 > 2*33*2400, "Ten upper bound")
    require(95*5683 + 120 > 6*75*1200, "Fifteen upper bound")
    data = [
        (5,4,3,37,50,1200,2000,1024,83,70,2110,32768,3),
        (6,5,3,5,8,1200,2800,1024,111,94,2904,32768,4),
        (7,5,4,4,5,1200,2800,1024,162,138,2904,32768,6),
        (8,7,4,2,3,2400,7200,1024,453,193,7540,524288,1),
        (9,7,5,4,5,2400,7200,1024,603,257,7540,524288,2),
        (14,10,9,8,9,1200,5600,1024,938,800,5682,147456,7),
    ]
    for i,u,v,a,b,M,U,K,C,W,U1,K1,C1 in data:
        m = u+2*v+1-i
        A = u*(u+1)//2
        B = v*(v+1)
        for T,H,D in [(U,K,C), (U1,K1,C1)]:
            require(i**(i*m) <= 2**W and W*M <= H*D, "Constant")
            require(a*A*M + b*(B*M + T*m + D) < b*i*m*M, "Power inequality")
    print("Verified the seven power comparisons.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify_middle(root)
    verify_tail(root)
    verify_comparison()
