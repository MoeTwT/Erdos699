#!/usr/bin/env python3
"""Exact finite verification and arithmetic checks for SixSpectral.md.

Python 3.9+. gmpy2 is optional and is recommended for modular inverses
in the largest bands. Every modular inverse and power is checked.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


PRIMES = (2, 3, 5)
TARGET = 16_000_000


def constants():
    axis = (5,4,3,0,0,0)
    diag = (0,0,0,3,4,5)
    assert 2*sum(axis) + sum(diag) + 6 == 42
    assert 6 - F(42,10) == F(9,5)
    for r in range(6):
        for x in range(r + 1):
            y = r - x
            a = x*x + y*y - 3*x - 3*y + 2
            b = x*x + 2*x*y + 2*y*y - 7*x - 10*y + 12
            c = 2*x*x + 2*x*y + y*y - 10*x - 7*y + 12
            m = axis[x] + axis[y] + diag[r] + (a == 0) + (b == 0) + (c == 0)
            if m < 10:
                raise ArithmeticError("Multiplicities are too small")
    assert 251**6 * 2**10 > 720*256**6
    T = F(161,160)
    b = 8000
    assert 2*(T-1)/(T+1) == F(2,321)
    assert 161*(T-1)+F(11,2) < 7 and F(8,3)**11 > 160**2
    assert F(8,3)**7 > 30**2 and F(8,3)**5 > 125 and F(8,3)**3 > 10
    w = F(292,1000)
    assert 1+w+w*w/2 > F(4,3)
    H = F(2*TARGET,3)
    tau = F(1009,500)
    X = tau * H - 28005
    assert X > 2*H and (X-2*H)/T > b*(1-1/T)
    f = (F(1,321)-F(73,1000*b))/(T-1)
    assert f*X > H + 3 + F(7,4)*b and f*tau > 1


def small_rows(n):
    """Return the number of column divisibilities tested, or raise on a survivor."""
    v = comb(n, 6)
    for p in PRIMES:
        while v % p == 0:
            v //= p
    if v**10 > n**42:
        return 0
    # The sharper size bound is also valid. Test it before enumerating j.
    if (v**10 << 24) > 4*n**42:
        return 0
    if n > 10_000_000:
        raise ArithmeticError(f"Large surviving row, {n.bit_length()} bits")
    for j in range(7, n//2+1):
        if comb(j, 6) % v == 0:
            raise ArithmeticError(f"Unresolved pair {(n,j)}")
    return n//2-6


def medium_rows(lo, hi):
    # log_2 W >= 9 lo / 5 - 10 >= 14 hi / 12
    if 12*(9*lo - 50) < 70*hi:
        raise ArithmeticError("Band not covered")
    powers = {}
    for p in PRIMES:
        q = 1
        for h in range(13):
            while (q**12).bit_length() <= h*hi:
                q *= p
            powers[p,h] = q
    rows = set()
    for a in range(13):
        for b in range(13-a):
            hs = (a,b,12-a-b)
            mods = [powers[p,h] for p,h in zip(PRIMES,hs) if h]
            z = prod(mods)
            if z < 1 << hi:
                raise ArithmeticError("Modulus too small")
            coefs = [(z//p)*pow(z//p,-1,p) for p in mods]
            for ts in product(range(6),repeat=len(mods)):
                n = sum(t*q for t,q in zip(ts,coefs))%z
                if lo < n.bit_length() <= hi:
                    rows.add(n)
    return rows


def power(p, u):
    """The least power of p at least 2**u, with an initial integer estimate."""
    den = {2:1_000_000,3:1_584_963,5:2_321_929}[p]
    q = mpz(p)**(u*1_000_000//den)
    while q.bit_length() <= u:
        q *= p
    if not (q.bit_length() > u and (q//p).bit_length() <= u):
        raise ArithmeticError("Power rounding failed")
    return q


def high_band(lo):
    # P >= W**(1/3).  Split at P = 2**(11 lo / 15).
    ranges = [((9*lo-50)//15,(8*lo-150)//15),
              (11*lo//15,(4*lo-50)//10)]
    hi = min(u+v for u,v in ranges) - 28
    if not lo < hi:
        raise ArithmeticError("Band failed to increase")
    for u,v in ranges:
        first = {p:power(p,u) for p in PRIMES}
        second = {p:power(p,v) for p in PRIMES}
        for p,q in permutations(PRIMES,2):
            A,B = first[p],second[q]
            r = pow(A,-1,B)
            if A*r % B != 1:
                raise ArithmeticError("Invalid modular inverse")
            for d in range(1,6):
                z = d*r % B
                if min(z, B-z).bit_length() <= hi-u:
                    raise ArithmeticError(f"CRT residue too small at {(lo,hi,p,q,d)}")
    return hi


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    constants()
    lo = 18
    rows = 2**lo-14
    cols = sum(small_rows(n) for n in range(14,1<<lo))
    med = big = 0
    while lo < 460:
        hi = 12*(9*lo-50)//70
        if not hi > lo:
            raise ArithmeticError("Band failed to increase")
        ns = medium_rows(lo,hi)
        rows += len(ns)
        cols += sum(small_rows(n) for n in ns)
        med += 1
        lo = hi
    print(f"Small and medium ranges: {rows} rows, {cols} columns, {med} CRT bands up to {lo} bits.",flush=True)
    while lo < TARGET:
        lo = high_band(lo)
        big += 1
    print(f"Large range: {big} CRT bands, {12*big} modular inverses, cutoff {lo} bits.",flush=True)


if __name__ == "__main__":
    main()
