"""Rational enclosures for the integer-noise column of Table 2 (Appendix D.5)."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, floor, ceil

SCALE = 10**30


def bracket_q(eps):
    x = F(eps, 2)
    assert 0 < x <= 2
    partial = sum(x**k / factorial(k) for k in range(41))
    upper = partial + x**41 / factorial(41) / (1 - x/42)
    return floor(SCALE/upper), ceil(SCALE/partial)


@lru_cache(None)
def poly(m):
    # sum_{r>=0} (2r+1)^m q^r = B_m(q)/(1-q)^(m+1).
    b = [1]
    for j in range(m):
        c = [0]*(j+2)
        for i, v in enumerate(b):
            c[i] += (2*i+1)*v
            c[i+1] += (2*j+1-2*i)*v
        b = c
    return b


def bounds(m, q):
    lo = hi = 0
    a, b = q
    for v in reversed(poly(m)):
        lo = v*SCALE + lo*a//SCALE
        hi = v*SCALE + (hi*b + SCALE-1)//SCALE
    return lo, hi


def interval(eps, t, n):
    q = bracket_q(eps)
    a, b = bounds(t, q)
    c, d = bounds(t+2, q)
    lower = F(c*SCALE**2, b*(SCALE-q[0])**2)
    upper = F(d*SCALE**2, a*(SCALE-q[1])**2)
    return (lower-1)/(48*n), (upper-1)/(48*n)


if __name__ == "__main__":
    # Independent check at q=1/2 by summing 200 cube weights.
    for m in range(7):
        val = sum(F((2*r+1)**m, 2**r) for r in range(200))
        exact = 2**(m+1)*sum(F(c, 2**i) for i,c in enumerate(poly(m)))
        assert 0 < exact-val < F(1, 10**40)
    for e,t,n in [(4,256,2**16),(4,512,2**18),(4,1024,2**20),
                  (1,256,2**20),(2,256,2**20),(4,256,2**20)]:
        a,b = interval(e,t,n)
        assert 0 <= b-a < F(1,10**24)
        print(e,t,n, "MSE x 1000", float(1000*a), "upper", ceil(10**6*b)/1000)
