#!/usr/bin/env python3
"""Exact finite verification and arithmetic checks for SevenSpectral.md.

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
TARGET = 2_000_000


def constants():
    axis = (12, 10, 8, 4, 0, 0, 0)
    diag = (0, 0, 0, 4, 8, 10, 12)
    assert 2*sum(axis) + sum(diag) + 6 == 108
    assert 7 - F(108,22) == F(23,11)
    for r in range(7):
        for x in range(r + 1):
            y = r - x
            a = 2*x*x + x*y + 2*y*y - 10*x - 10*y + 12
            b = 2*x*x + 3*x*y + 3*y*y - 14*x - 18*y + 24
            c = 3*x*x + 3*x*y + 2*y*y - 18*x - 14*y + 24
            m = axis[x] + axis[y] + diag[r] + (a == 0) + (b == 0) + (c == 0)
            if m < 22:
                raise ArithmeticError("Multiplicities are too small")
    assert 250**7 * 2**13 > 5040 * 256**7
    T = F(26,25)
    b = 5000
    assert 2*(T-1)/(T+1) == F(2,51)
    assert 26*(T-1)+4 < 6 and F(8,3)**4 > 30 and F(8,3) > F(5,2)
    H = F(2*TARGET,3)
    X = F(23,11)*H - 20010
    assert X > 2*H and X/T > b*(1-1/T)
    f = (F(1,51)-F(1,b))/(T-1)
    assert f*X > H + F(3,2)*b and f*F(23,11) > 1


def small_rows(n):
    """Return the number of column divisibilities tested, or raise on a survivor."""
    v = comb(n, 7)
    for p in PRIMES:
        while v % p == 0:
            v //= p
    if v**22 > n**108:
        return 0
    # The sharper size bound is also valid. Test it before enumerating j.
    if (v**22 << 68) > 18*n**108:
        return 0
    if n > 10_000_000:
        raise ArithmeticError(f"Large surviving row, {n.bit_length()} bits")
    for j in range(8, n//2+1):
        if comb(j, 7) % v == 0:
            raise ArithmeticError(f"Unresolved pair {(n,j)}")
    return n//2-7


def medium_rows(lo, hi):
    # log_2 W >= 23 lo / 11 - 13 >= 14 hi / 12
    if 12*(23*lo - 143) < 154*hi:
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
            for ts in product(range(7),repeat=len(mods)):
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
    # Largest power >= W**(1/3), second largest >= (W/n)**(1/2).
    u = (23*lo-143)//33
    v = (12*lo-143)//22
    hi = u+v-24
    if not lo < hi:
        raise ArithmeticError("Band failed to increase")
    first = {p:power(p,u) for p in PRIMES}
    second = {p:power(p,v) for p in PRIMES}
    for p,q in permutations(PRIMES,2):
        A,B = first[p],second[q]
        r = pow(A,-1,B)
        if A*r % B != 1:
            raise ArithmeticError("Invalid modular inverse")
        for d in range(1,7):
            z = d*r % B
            if min(z, B-z).bit_length() <= hi-u:
                raise ArithmeticError(f"CRT residue too small at {(lo,hi,p,q,d)}")
    return hi


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    constants()
    lo = 16
    rows = 2**lo-16
    cols = sum(small_rows(n) for n in range(16,1<<lo))
    med = big = 0
    while lo < 300:
        hi = 12*(23*lo-143)//154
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
    print(f"Large range: {big} CRT bands, {6*big} modular inverses, cutoff {lo} bits.",flush=True)


if __name__ == "__main__":
    main()
