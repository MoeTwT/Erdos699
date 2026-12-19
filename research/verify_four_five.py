#!/usr/bin/env python3
"""Exact lower cutoff for indices four and five. See FourFive.md."""
from math import comb, gcd
try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

TARGET = 16_000_000


def constants():
    assert (253**4 * 8)**6 * 2**10 > (24 * 256**4)**6
    # Fifth powers, then sixth powers, to clear 2**(12/5) * 256**(7/30).
    assert (252**5 * 8)**30 * 2**72 * 256**7 > (120 * 256**5)**30
    for t in range(4):
        for s in range(t+1):
            x,y = s,t-s
            mx = 3*(x == 0) + 2*(x == 1)
            my = 3*(y == 0) + 2*(y == 1)
            q = (t-1)*(t-2)-x*y
            assert mx+my+(q==0)+(0,0,2,3)[t] >= 6


def small_primes_removed(m):
    m //= m & -m
    while m % 3 == 0:
        m //= 3
    return m


def small_factors(m):
    d = 5
    while d*d <= m and d <= 700_001:
        if m % d == 0:
            yield d
            while m % d == 0:
                m //= d
        d += 2
    if m > 1 and d*d > m:
        yield m


def test(n,i):
    if not (n % (32 if i == 4 else 16) == 0 or n % (81 if i == 4 else 27) == 0):
        return 0
    v = small_primes_removed(comb(n,i))
    if i == 4:
        if (v**6 << 10) > n**17:
            return 0
    elif (v**5 << 12) > n**18:
        return 0
    if n.bit_length() > 100:
        raise ArithmeticError(f"Large candidate of {n.bit_length()} bits")
    g = small_primes_removed(n)
    if i == 5 and g % 5 == 0:
        g //= 5
    lo = i//g+1
    hi = n//(2*g)
    cases = 0
    p,t = 1,0
    if n >= 1<<24 and hi > 10_000:
        p,t = max(((d,r) for r in range(1,i)
                   for d in small_factors(small_primes_removed(n-r)) if d>i),
                  default=(1,0))
    for residue in range(t+1):
        a = residue*pow(g,-1,p)%p if p != 1 else 0
        low = lo + (a-lo)%p
        for k in range(low,hi+1,p):
            j = g*k
            cases += 1
            if comb(j,i) % v == 0:
                if n >= 1<<24 or gcd(v,comb(n,j)) == 1:
                    raise ArithmeticError(f"Unresolved triple {(n,i,j)}")
    return cases


def threes(k):
    q = mpz(3)**(k*1_000_000//1_584_963)
    while q.bit_length() <= k:
        q *= 3
    if not (q.bit_length() > k and (q//3).bit_length() <= k):
        raise ArithmeticError("Power rounding failed")
    return q


def band(L):
    M = 7*L//6 - 3
    extra = 24 if L >= 700 else 0
    U = min(M, 13*L//12)
    step = M-U-extra+1
    if not (U > L and step >= 1):
        raise ArithmeticError("Band definition failed")
    rows = set()
    tests = 0
    # The distinguished 2-power is 2**a, L/6-3 <= a < U.
    for r in range(L//6-3,U,step):
        t = max(0,M-r-step+1)
        A,B = threes(t),mpz(1)<<r
        if r+t < U+extra:
            raise ArithmeticError("Modulus too small")
        tests += 1
        inv = pow(A,-1,B)
        if A*inv % B != 1:
            raise ArithmeticError("Modular inverse failed")
        if extra:
            # n = c + A h; h is positive and h < 2**(U-t) < B.
            for d in (1,2,3,4):
                k = d*inv % B
                if min(k,B-k).bit_length() <= U-t:
                    raise ArithmeticError(f"CRT residue too small, {(L,U,r,t,d)}")
        else:
            for a in range(5):
                for c in range(5):
                    n = c + int(A*((a-c)*inv % B))
                    if L < n.bit_length() <= U:
                        rows.add(n)
    return U,rows,tests


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    constants()
    L = 24
    rows = cols = count = tests = 0
    for i,p,q in [(4,32,81),(5,16,27)]:
        for k in (p,q):
            for n in range(k,1<<L,k):
                if k == q and n%p == 0:
                    continue
                rows += 1
                cols += test(n,i)
    print(f"Small ranges: {rows} rows and {cols} columns.",flush=True)
    while L < TARGET:
        hi,ns,ninv = band(L)
        for n in ns:
            for i in (4,5):
                rows += 1
                cols += test(n,i)
        tests += ninv
        count += 1
        if L < 700 <= hi:
            print(f"Medium cutoff {hi} bits, {rows} row-index pairs and {cols} columns.",flush=True)
        L = hi
    print(f"All ranges: {count} bands, {tests} modular inverses, cutoff {L} bits.",flush=True)


if __name__ == '__main__':
    main()
