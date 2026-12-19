#!/usr/bin/env python3
"""Recompute all certificate data for Erdos699.asym_columns.

Usage: python3 verify_asym.py [directory-containing-Lean-files].
Only Python's standard library and exact integer arithmetic are used.
Each branching certificate is traversed with both children required.
"""
from ast import literal_eval
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys

TIERS = [(11,2,3), (13,3,3), (16,3,6), (18,4,6), (20,5,9)]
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


def verify_early(source):
    data = source.split("private def blocks : List Entry := ",1)[1].split("set_option",1)[0]
    blocks = [(24,23,[])] + literal_eval(data)
    require(blocks[-1][0] == 8192, "Incomplete short rows")
    for (a,p,qs), (b,_,_) in zip(blocks, blocks[1:]):
        require(a < b and prime(p) and (p > 25 or b <= 2*p), "Bad first prime")
        require(b <= 2*(len(qs)+1)*p and a%p + b-a <= 11, "Short-row first residue")
        for k,q in enumerate(qs,1):
            require(prime(q) and q > 25 and a%q+b-a <= 11 and
                    11 <= k*p%q < q-10, "Short-row auxiliary prime")
    print(f"Verified {len(blocks)-1} short intervals covering [24,8192).")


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
    for i, d in ((11,2),(13,3),(18,4),(20,5)):
        text = (root / f"AsymGraph{i}.lean").read_text(encoding="utf-8")
        rows = re.findall(r"⟨([\d, ]+)⟩",text)
        edges = [verify_seed(tuple(map(int,r.split(",")))) for r in rows]
        tree = text.split(": Tree :=",1)[1].split("private theorem",1)[0]
        caps = dict.fromkeys(primes(i),1200)
        target = len(caps)*1200-400*d-1
        nodes = verify_tree(tree, caps, edges, target)
        print(f"Verified tier {i} with {len(edges)} seeds and {nodes} tree nodes.")
    require(512**1200 <= 2**32768, "Tail constant")


def verify_middle(root):
    a = 13
    bands = nodes = inverses = 0
    for part in range(1,7):
        text = (root / f"AsymBand{part}.lean").read_text(encoding="utf-8")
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


def verify_comparison(i):
    _, d, c = max(t for t in TIERS if t[0] <= i)
    K = 2*i//3
    m = 3*K+1-i
    A = K*(K+1)//2
    ps = primes(i)
    require((3*len(ps)-d)*m <= 3*(i*m-3*A), "Degree inequality")
    B = 1
    for p in ps:
        q = p
        while q < i:
            f = m if i%q == 0 else min(m, K//q*(2*(q-1)-i%q)+max(0,3*(K%q)-(q-1+i%q)))
            B *= p**f
            q *= p
    W = prod(factorial(j) for j in range(1,K+1))**3 * 4**A
    require((8192**i * factorial(i))**m <= (2**(c*m)-1)*(8193-i)**(i*m)*B*W,
            f"Factorial comparison at {i}")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify_early((root / "AsymEarly.lean").read_text(encoding="utf-8"))
    verify_middle(root)
    verify_tail(root)
    for i in [11,13,*range(16,26)]:
        verify_comparison(i)
    print("Verified all 12 factorial comparisons.")
