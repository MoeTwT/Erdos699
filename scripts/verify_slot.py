#!/usr/bin/env python3
"""Recompute all certificate data for Erdos699.slot_columns.

Usage: python3 verify_slot.py [directory-containing-Lean-files].
Only Python's standard library and exact integer arithmetic are used.
Each branching certificate is traversed with both children required.
"""
from ast import literal_eval
from math import factorial, isqrt, prod
from pathlib import Path
import re
import sys

TIERS = [(12,4,0), (15,4,1)]
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(50000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p > 1 and all(p % x for x in range(2, isqrt(p)+1))


def primes(i):
    return [p for p in range(i) if prime(p)]


def verify_tree(text, caps, edges, target, m=None):
    tokens = iter(re.findall(r"\.split|\.leaf|\d+", text))
    nodes = 0

    def walk():
        nonlocal nodes
        nodes += 1
        kind = next(tokens)
        if kind == ".leaf":
            if m is None:
                require(sum(caps.values()) <= target, "Leaf cost exceeds bound")
            else:
                cost = m*sum(caps.values())+20
                for p,v in caps.items():
                    require(cost <= target+v, "One reduced weight")
                    for q,w in caps.items():
                        require(p == q or cost <= target or
                                cost + m*1202 <= target+m*(v+w), "Shared numerator")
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
    blocks = [(8192,8191,[])] + literal_eval(data)
    require(blocks[-1][0] == 16384, "Incomplete short rows")
    for (a,p,qs), (b,_,_) in zip(blocks, blocks[1:]):
        require(a < b and prime(p) and (p > 15 or b <= 2*p), "Bad first prime")
        require(b <= 2*(len(qs)+1)*p and a%p + b-a <= 12, "Short-row first residue")
        for k,q in enumerate(qs,1):
            require(prime(q) and q > 15 and a%q+b-a <= 12 and
                    12 <= k*p%q < q-11, "Short-row auxiliary prime")
    print(f"Verified {len(blocks)-1} short intervals covering [8192,16384).")


def verify_seed(numbers):
    p,q,u,v,A,B,D,P,Q,x,y,z,R,T,H,t,gain,a,b,c,d = numbers
    require(p > 0 and q > 0 and p**u == P and q**v == Q, "Powers in seed")
    require(A == B+D and min(B,D,x,y,z,R) > 0 and H > 1 and A%P == B%Q == 0,
            "Seed arithmetic")
    require((x+y+z)**(x+y+z) <= x**x*(y+z)**(y+z)*R, "First binomial bound")
    require((z+y)**(z+y) <= z**z*y**y*T, "Second binomial bound")
    require(t >= 160 and (gain == 1 or (x,y,z,gain) in ((2,8,8,5),(4,7,7,7))),
            "Unverified common divisor")
    S = P**(x+z) * Q**(x+y) * gain
    E = A**x * D**(y+z) * R
    G = A**(x+z)*B**y*T
    require(E*H <= S and G <= S and 2*(x+y+z)**2*D**2 <= P*Q*H, "Main term")
    require(2*33*(z+y)*A*B*G**t <= P*Q*S**t and H**t <= 2**147456, "Error term")
    for W,e,j,l,m in ((P,x+z,1,a,b),(Q,x+y,2,c,d)):
        require(W**(1200*e) <= H**l and W**(1200*(2*e+j)) <= 2**(147456*m),
                "Tail height cost")
    return ((p,a+b),(q,c+d))


def verify_tail(root):
    for i,m,D,K in ((12,13,48,8),(15,16,75,10)):
        text = (root / f"SlotGraph{i}.lean").read_text(encoding="utf-8")
        rows = re.findall(r"⟨([\d, ]+)⟩",text)
        edges = [verify_seed(tuple(map(int,r.split(",")))) for r in rows]
        tree = text.split(": Tree :=",1)[1].split("private theorem",1)[0]
        caps = dict.fromkeys(primes(i),1200)
        require(D+3*K*(K+1)//2 == i*m and m+i == 3*K+1, "Degree")
        require(i-K < len(caps) and (2**i*factorial(i))**m*factorial(K) <= 2**1000,
                "Triangle cost")
        target = D*1200
        nodes = verify_tree(tree, caps, edges, target, m)
        print(f"Verified tier {i} with {len(edges)} seeds and {nodes} tree nodes.")
    require(1000*1200 <= 147456*10, "Tail constant")
    for a,w,L in ((1,8,5),(2,7,7)):
        r = 160
        require((w*r+1)*L**r*factorial(2*a*r)*factorial(w*r) <=
                factorial(a*r)*factorial((w+a)*r), "Factorial induction base")


def verify_middle(root):
    a = 14
    bands = nodes = inverses = 0
    for part in range(1,8):
        text = (root / f"SlotBand{part}.lean").read_text(encoding="utf-8")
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
    require(a == 147456, "Incomplete dyadic cover")
    print(f"Verified {bands} bands, {inverses} modular inverses and {nodes} tree nodes.")


def verify_comparison(i):
    _, d, c = max(t for t in TIERS if t[0] <= i)
    K = 2*i//3
    m = 3*K+1-i
    A = K*(K+1)//2
    ps = primes(i)
    require((3*len(ps)-d)*m < 3*(i*m-3*A), "Degree inequality")
    B = 1
    for p in ps:
        q = p
        while q < i:
            f = m if i%q == 0 else min(m, K//q*(2*(q-1)-i%q)+max(0,3*(K%q)-(q-1+i%q)))
            B *= p**f
            q *= p
    W = prod(factorial(j) for j in range(1,K+1))**3 * 4**A
    require((8192**i * factorial(i))**m <= 2**(c*m)*(8193-i)**(i*m)*B*W,
            f"Factorial comparison at {i}")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv)>1 else Path("Erdos699")
    verify_early((root / "SlotEarly.lean").read_text(encoding="utf-8"))
    verify_middle(root)
    verify_tail(root)
    for i in [12,15]:
        verify_comparison(i)
    print("Verified both factorial comparisons.")
