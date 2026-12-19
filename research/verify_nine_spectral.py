#!/usr/bin/env python3
"""Exact constant checks for the spectral argument in NineSpectral.md."""
from fractions import Fraction as F
from math import prod

H = 5400
T = F(6, 5)
b = 100
ell = 1 - 1/T
assert 8192 * F(2, 3) > H
assert 2*(T-1)/(T+1) == F(2, 11)
z = F(7, 10)
assert 1 + z + z**2/2 + z**3/6 > 2
assert F(8, 3)**2 > 5 and F(8, 3)**3 > 14 and F(8, 3)**4 > F(97, 4)
assert 6*(T-1) + 2 < 4 and ell == F(1, 6)
for i, k, s, u, delta, limit, bound, height in [
        (9, 6, [2,3,5,7], 6, F(27,10), 621, F(129,50), F(11,10)),
        (14, 9, [2,3,5,7,11,13], 11, F(61,14), 1131, F(4), F(2))]:
    assert i - F(3*k*(k+1),2*(3*k-i+1)) == delta
    assert F(8,3)**u > prod(s)
    assert limit == 3*i + (b-1)*u and delta*H - limit > bound*H
    assert bound > 2 and b*ell < bound*H/T
    maxnorm = max(4 + F((t-4)**2,4) for t in range(i))
    assert (maxnorm == 8 and height > 3*z/2) or (maxnorm == F(97,4) and height == 2)
    assert (F(100,11) - height)*bound/T > 17
assert 17*H > b*ell*(H+b) and 17 > b*ell
print("Verified all rational constants for indices 9 and 14.")
