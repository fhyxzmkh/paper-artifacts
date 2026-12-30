"""Equal-total test accuracy of a pairwise independent mask (floating-point weights from compare.search/match)."""
import sys
import numpy as np
from math import comb, exp, sqrt, lgamma
import leak, compare
for eps in (1., 2., 4.):
    for T in (65, 129):
        R = exp(eps); mu, lo = compare.search(T, 2, R); mu *= .999
        i, w, _ = compare.levels(T); P = compare.basis(T, 2); FF = np.exp(i*np.log1p(-mu)+(T-i)*np.log1p(mu))
        f = compare.match(P, w, np.clip(FF, lo, lo*R), P@(w*FF), lo, lo*R, np.zeros(3))[0]
        q = (w*f)[::-1]; lb = np.array([lgamma(T+1)-lgamma(k+1)-lgamma(T-k+1) for k in range(T+1)])
        leak.mask = lambda *_: (q, mu, lb)
        print(eps, T, 'gain*sqrt(T) %.4f' % (mu*sqrt(T)), 'density ratio/e^eps %.4f' % (f.max()/f.min()/R),
              'accuracy', ['%.5f' % leak.accuracy(T, R, 0, n, s)[0] for n, s in ((100, 1024), (1000, 2048))], flush=True)
