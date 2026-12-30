"""Independent checks of Propositions 3 and 4 and of the certified masks. Does not reuse the certificate formulas."""
import itertools
import numpy as np
from fractions import Fraction as F
from math import comb, exp, log, sqrt, asin, pi, atanh, prod
import leak, compare

# Proposition 3: exact correlation formula against the lattice computation, and brute-force D for tiny cases.
for eps in (1., 2., 4.):
    for T in (17, 65):
        q, mu, _ = leak.mask(T, exp(eps), 1); v, w = (T+1)//2, (T-1)//2
        r = sqrt(v*w)*mu*mu/sqrt((1-v*mu*mu)*(1-w*mu*mu)); k = np.arange(T+1)
        assert abs(q@((2*k-T)**2)-T) < 1e-9                                  # E(sum U)^2 = T
        acc = leak.accuracy(T, exp(eps), 1, 1000, 1024)[0]; assert abs(acc-.5-asin(r)/pi) < 6e-4, (acc, .5+asin(r)/pi)
def brute(T, n, R, thr):
    cube = list(itertools.product((-1, 1), repeat=T)); z = [R if sum(u) >= thr else 1. for u in cube]; z = np.array(z)/sum(z)
    def law(rows):
        d = {(0,)*T: 1.}
        for x in rows:
            e = {}
            for s, p in d.items():
                for u, a in zip(cube, z):
                    t = tuple(s[i]+x[i]*u[i] for i in range(T)); e[t] = e.get(t, 0)+p*a
            d = e
        return d
    A = law([(1,)*T]*(n//2)+[(-1,)*T]*(n//2)); b = tuple([1]*((T+1)//2)+[-1]*((T-1)//2)); B = law([b]*(n//2)+[tuple(-i for i in b)]*(n//2))
    return .5*sum(abs(A.get(s, 0)-B.get(s, 0)) for s in set(A) | set(B))
for n in (2, 4, 8, 16): print('T=3 eps=4 n=%d: exact TV between the two populations %.4f, block test gives %.4f' % (n, brute(3, n, exp(4), 1), 2*leak.accuracy(3, exp(4), 1, n, 64)[0]-1))

# Proposition 4: the stated constants, evaluated exactly in floating point.
worst = [0, 0]
for eps in (.25, 1, 2, 4, 8):
    c = min(.5, eps/8)
    for T in (1, 2, 5, 16, 64, 256, 1024):
        i, w, _ = compare.levels(T); s = T-2*i
        for n in (2, 100, 10**4):
            for d in (1, .1, 1e-3, 1e-6):
                l = log(4*n/d); mu = c/sqrt(T*l); a = atanh(mu); base = T/2*np.log1p(-mu*mu); f = np.exp(base+a*s)
                g = np.exp(base+np.clip(a*s, -eps/2, eps/2)); q = g/(w@g); tv = .5*(w@abs(q-f)); worst[0] = max(worst[0], 2*n*tv/d)
        for d0 in (.5, .1, 1e-3, 1e-6):
            l = max(1, log(1/d0)); mu = c/sqrt(T*l); p, m = (1+mu)/2, (1-mu)/2
            P = np.array([comb(T, k)*F(1, 2**T) for k in range(T+1)], float)*(2*p)**(T-i)*(2*m)**i
            worst[1] = max(worst[1], np.maximum(0, P-exp(eps)*P[::-1]).sum()/d0)
print('Proposition 4: max of 2n*TV/delta %.3g, max of delta(eps)/delta0 %.3g (both must be <= 1)' % tuple(worst)); assert max(worst) <= 1

# Certified masks: moments of distinct signs by the hypergeometric formula, likelihood ratio, and total mass.
for T, n, eps, h in ((256, 2**16, 4, 8), (256, 2**20, 1, 6)):
    mu, lo = compare.search(T, h, float(compare.ELOW[eps])); r = compare.certify(T, n, h, eps, mu*.997, lo); f = r['dens']; m = r['gain']
    for j in range(h+2):
        e = sum(comb(T, i)*f[i]*F(sum((-1)**a*comb(i, a)*comb(T-i, j-a) for a in range(j+1)), comb(T, j)) for i in range(T+1))/2**T
        assert (e == m**j) == (j <= h), j
    print('mask T=%d eps=%d: distinct-sign moments equal mu^j exactly for j<=%d and not for j=%d; ratio/e^eps=%.6f' % (T, eps, h, h+1, float(max(f)/min(f))/exp(eps)))
