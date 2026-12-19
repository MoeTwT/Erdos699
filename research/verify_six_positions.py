#!/usr/bin/env python3
"""Integer multiplicity and constant checks for SixPositions.md."""
from fractions import Fraction as F

A = (1,-2,3,-1,-3,0)
B = (1,-1,1,-1,-1,0)
C = (1,0,1,-3,-3,2)
D = (1,-1,4,-3,-6,2)
E = (3,2,3,-12,-12,9)
J = (3,4,3,-15,-15,12)


def flip(c):
    a,b,d,h,k,f = c
    return d,b,a,k,h,f


def check(axis,diag,forms,degree,mu):
    assert 2*sum(axis)+sum(diag)+2*sum(forms.values()) == degree
    for t in range(6):
        row = []
        for x in range(t+1):
            y = t-x
            w = axis[x]+axis[y]+diag[t]
            for (a,b,c,d,e,f),count in forms.items():
                assert (2*a-1)*(2*c-1) >= b*b
                assert sum(map(abs,(a,b,c,d,e,f))) <= 64
                if a*x*x+b*x*y+c*y*y+d*x+e*y+f == 0:
                    w += count
            row.append(w)
        assert min(row) == mu[t]
    assert 7*sum(mu)+6*sum(forms.values()) < 16_000


if not __debug__:
    raise RuntimeError("Run with assertions enabled")
check([4,2,0,0,0,0],[0,0,0,0,0,2],{A:1,flip(A):1,B:2,C:1},24,[12,11,4,4,4,4])
check([21,18,8,0,0,0],[0,0,0,0,4,5],{D:3,flip(D):3,C:4,E:5,J:1},135,[42,55,36,26,26,26])
check([2,2,1,0,0,0],[0,0,0,0,1,1],{E:1},14,[4,5,3,3,3,3])
tau = F(1009,500)
assert (15-F(1,1000)-4*tau)/8 > F(86,100)
assert (76-F(1,1000)-26*tau-16)/10 > F(75,100)
assert (76-F(1,1000)-26*tau-16*F(99,100))/10 > F(765,1000)
assert F(3*60**3*101,1024*100) < 7**4 and F(3*30**3*101,1024*100) < 7**3
assert F(1024,1019)**14 < F(11,10)
assert F(2**20,2**20-5)**14 < F(101,100)
assert 15**4 * 257**2 < 2**254
print("Verified multiplicity vectors, weighted inequalities and cofactor constants.")
