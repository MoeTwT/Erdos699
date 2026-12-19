#!/usr/bin/env python3
"""Recompute all certificate data for Erdos699.ten_column.

Usage: python3 verify_ten.py [directory-containing-Lean-files].
Only Python's standard library and exact integer arithmetic are used.
Each branching certificate is traversed with both children required.
"""
from ast import literal_eval
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys

TIERS = [(10,3,1)]
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(100000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p)+1))


def primes(i):
    return [p for p in range(i) if prime(p)]


def verify_tree(text, caps, edges, target, weighted=False):
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", text))
    nodes = 0

    def walk():
        nonlocal nodes
        nodes += 1
        kind = next(tokens)
        if kind == ".leaf":
            if not weighted:
                require(sum(caps.values()) <= target, "Leaf cost exceeds bound")
            else:
                a,b,c,d = sorted(caps.values(), reverse=True)
                require(12*a+11*b+10*c+9*d+20 <= target, "Weighted ramp")
                require(b <= 2350, "Insufficient pair bound")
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


def verify_early(source):
    data = source.split("private def blocks : List Entry := ",1)[1].split("set_option",1)[0]
    blocks = [(22,19,[])] + literal_eval(data)
    require(blocks[-1][0] == 8192, "Incomplete short rows")
    for (a,p,qs), (b,_,_) in zip(blocks, blocks[1:]):
        require(a < b and prime(p) and (p > 10 or b <= 2*p), "Bad first prime")
        require(b <= 2*(len(qs)+1)*p and a%p + b-a <= 10, "Short-row first residue")
        for k,q in enumerate(qs,1):
            require(prime(q) and q > 10 and a%q+b-a <= 10 and
                    10 <= k*p%q < q-9, "Short-row auxiliary prime")
    print(f"Verified {len(blocks)-1} short intervals covering [22,8192).")



def verify_seed(numbers):
    p,q,u,v,A,B,D,P,Q,x,y,z,R,T,E,G,H,t,L,a,b,c,d = numbers
    require(p in primes(10) and q in primes(10) and p**u == P and q**v == Q, "Powers")
    require(A == B+D and min(B,D,E)>0 and H>1 and A%P == B%Q == 0 and
            A < min(R,T), "Seed arithmetic")
    if L != 1:
        k=x//2
        require(x==2*k and y==z and min(k,y,t)>0, "Degree repetition")
        U=4**k * L * k**k * y**y
        V=(k+y)**(k+y)
        require(((k+y+1)*t)**2 * U**t <= V**t and (t+1)**2 * U <= t**2 * V,
                "Coefficient gain")
    require(D**(y+z)*R**(x+y+z) <= (R-A)**y*(R-B)**z*E, "First generating function")
    require(B**(x+y)*T**(z+x+y) <= (T-D)**x*(T-A)**y*G, "Second generating function")
    S=P**(x+z)*Q**(x+y)*L
    require(E*H<=S and G<=S and 2*D**2*R**3<=P*Q*H, "Main term")
    require(66*B**2*T**3*G**t <= P*Q*S**t and H**t<=2**524288, "Error term")
    for W,e,j,l,m in ((P,x+z,1,a,b),(Q,x+y,2,c,d)):
        require(W**(2400*e) <= H**l and W**(2400*(2*e+j)) <= 2**(524288*m),
                "Tail height cost")
    return ((p,a+b),(q,c+d))


def verify_tail(root):
    text=(root / "TenGraph.lean").read_text(encoding="utf-8")
    rows=re.findall(r"⟨([\d, ]+)⟩",text)
    edges=[verify_seed(tuple(map(int,r.split(",")))) for r in rows]
    tree=text.split(": Tree :=",1)[1].split("private theorem",1)[0]
    caps=dict.fromkeys(primes(10),2400)
    nodes=verify_tree(tree,caps,edges,33*2400,True)
    require(sum(12-t for t in range(10)) == 75 and sum(range(7)) == 21 and
            75-2*21 == 33 and 2520**75 <= 2**900 and
            1000*2400 < 20*524288, "Ramp constants")
    print(f"Verified {len(edges)} Padé bounds and {nodes} weighted tree nodes.")

def verify_middle(root):
    a = 13
    bands = nodes = inverses = 0
    for part in range(1,11):
        text = (root / f"TenBand{part}.lean").read_text(encoding="utf-8")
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
    require(a == 524288, "Incomplete dyadic cover")
    print(f"Verified {bands} bands, {inverses} modular inverses and {nodes} tree nodes.")


def verify_comparison(i):
    _, d, c = max(t for t in TIERS if t[0] <= i)
    K = 2*i//3
    m = 3*K+1-i
    A = K*(K+1)//2
    ps = primes(i)
    require((3*len(ps)-d)*m == 3*(i*m-3*A) and c>=1, "Degree equality")
    B = 1
    for p in ps:
        q = p
        while q < i:
            f = m if i%q == 0 else min(m, K//q*(2*(q-1)-i%q)+max(0,3*(K%q)-(q-1+i%q)))
            B *= p**f
            q *= p
    W = prod(factorial(j) for j in range(1,K+1))**3 * 4**A
    require((8192**i * factorial(i))**m <= (8193-i)**(i*m)*B*W,
            f"Factorial comparison at {i}")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify_early((root / "TenEarly.lean").read_text(encoding="utf-8"))
    verify_middle(root)
    verify_tail(root)
    verify_comparison(10)
    print("Verified the factorial comparison for column ten.")
