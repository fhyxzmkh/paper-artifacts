"""Independent finite check for the two-bit example in the introduction."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

signs = list(product((1, -1), repeat=2))
A, B = ((1, 1), (-1, -1)), ((1, -1), (-1, 1))


def report_law(x, law):
    return {tuple(i*j for i, j in zip(x, u)): p for u, p in law.items()}


def summed(data, law):
    ans = defaultdict(F)
    for (y, p), (z, q) in product(*(report_law(x, law).items() for x in data)):
        ans[tuple(i+j for i, j in zip(y, z))] += p*q
    assert sum(ans.values()) == 1
    return ans


def tv(p, q):
    return sum(abs(p[x]-q[x]) for x in p.keys() | q.keys()) / 2


def check(s):
    R = s**2
    g = (R-1)/(R+3)
    b = (s-1)/(s+1)
    correlated = {u: (R if u == (1, 1) else 1)/(R+3) for u in signs}
    independent = {(i, j): (1+b*i)*(1+b*j)/4 for i, j in signs}
    for law, gain in ((correlated, g), (independent, b)):
        assert max(law.values()) == R*min(law.values())
        assert all(sum(u[t]*p for u,p in law.items()) == gain for t in [0, 1])
    a, c = summed(A, correlated), summed(B, correlated)
    cross = lambda p: sum(i*j*v for (i,j),v in p.items())
    rho = g*(1-g)
    assert g > b and cross(a) == 2*rho and cross(c) == -2*rho
    assert tv(a,c) == rho/2 > 0
    assert summed(A,independent) == summed(B,independent)
    return R, g, b, rho, tv(a,c)


if __name__ == "__main__":
    print("R, correlated gain, product gain, rho, two-population TV")
    for s in [F(3,2), F(2), F(3), F(4), F(10)]:
        print(*(str(v) for v in check(s)))
