#!/usr/bin/env python3
"""Check the 9/8 comparison using integer arithmetic and the Lean row."""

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
    body = rf"⟨\s*{cost}\s*,\s*{cost}(?:\s*,\s*{atom}){{14}}\s*⟩"
    pattern = (rf"\bdef\s+at23\s*:\s*Row\s*:=\s*({body})\s*"
               r"theorem\s+at23_ok\s*:\s*at23\.ok\s*:=\s*by\s+decide\s+\+kernel\b")
    matches = re.findall(pattern, source)
    require(len(matches) == 1, "Missing or malformed at23 row")
    return tuple(map(number, re.findall(atom, matches[0])))


def numeric(values):
    left, right = values[:5], values[5:10]
    A,B,D,x,y,z,M,N,E,G,H,K,t,L = values[10:]
    P,Q = (p**u for p,u,*_ in (left,right))
    require(A == B+D and min(B,D,P,Q) > 0 and A%P == B%Q == 0, "Seed and divisors")
    require(A < min(M,N) and min(E,G,K,t,L) > 0 and H > 1, "Seed arithmetic")
    require(D**(y+z)*M**(x+y+z) <= E*(M-A)**y*(M-B)**z, "First form")
    require(B**(x+y)*N**(x+y+z) <= G*(N-D)**x*(N-A)**y, "Second form")
    S = L*left[2]*right[2]
    require(E*H <= S and G <= S, "Growth budget")
    require(2*D**2*M**3 <= P*Q*min(H,K), "First prefactor")
    require(66*B**2*N**3*G**t <= P*Q*S**t, "Second prefactor")
    require(H**t <= 2**524288, "Starting height")
    for (p,u,U,a,j),e in zip((left,right),(x+z,x+y)):
        require(1 <= U <= p**(u*e), f"Block size at {p}")
        require(U**2400 * 2**j <= H**a, f"Main cost at {p}")
        require((U*p**u)**2400*K**a <= 2**(j*t), f"Rounding cost at {p}")
    return {p:a for p,u,U,a,j in (left,right)}


def verify(values):
    caps = numeric(values)
    A,B,D,x,y,z,M,N,E,G,H,K,t,L = values[10:]
    h = x//2
    require(x == 2*h and y == z and min(h,y) > 0, "Gain direction")
    V,W = (h+y)**(h+y), 4**h * L * h**h * y**y
    require(((h+y+1)*t)**2 * W**t <= V**t and (t+1)**2 * W <= t**2 * V,
            "Common divisor growth")
    require(caps == {2:1729,3:1828}, "Level bounds")
    require(all(caps[2]<a and caps[3]<b for a,b in [(1730,2175),(2007,1829)]),
            "Target vectors")
    return caps


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Erdos699")
    caps = verify(read((root/"SevenTightPair.lean").read_text(encoding="utf-8")))
    print(f"Verified tight 9/8 comparison with caps {caps}.")
