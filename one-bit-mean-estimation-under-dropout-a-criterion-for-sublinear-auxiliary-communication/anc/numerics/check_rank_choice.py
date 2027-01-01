"""Exact sign-dependent rank test. Cells are numbered from one."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"checks"))
from multiscale import gamma


def audit(k, a):
    m = len(a)
    z = sum((Q(2*i-k-1,2*k) for i in a), Q())/max(1,m)
    counts = Counter(a)
    signal = first = second = uniform = mass = Q()
    old_signal = Q()
    for r in range(m+1):
        g = gamma(k,m,r)
        h = a[min(r,m-1) if z >= 0 else max(r-1,0)] if m else 1
        l = sum(i<h for i in a)
        b = counts[h]
        assert l <= r <= l+b
        p = Q(1, k*(b+1))
        w = 4*z*g/p
        assert abs(w) <= 4*k
        mass += g
        first += p*abs(w)
        second += p*w*w/4
        assert p*w/4 == z*g
        # Worst permissible conditional target in the selected cell.
        y = h-1 if z >= 0 else h
        signal += z*g*(y-Q(k,2))
        old = a[min(r,m-1)] if m else 1
        old_signal += z*g*(old-int(z>=0)-Q(k,2))
        uniform += z*(h-Q(k+1,2))/(m+1)
    assert mass == 1 and first == 4*abs(z)
    assert uniform >= k*z*z
    assert signal >= k*z*z-2*abs(z)
    assert signal >= old_signal
    if m:
        theta = Q(max(counts.values()),m)
        assert second <= 16*theta*k*z*z
    return signal > old_signal, old_signal < k*z*z-2*abs(z), z < 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    rows = []
    for k, mmax in [(8, 6), (12, 4), (16, 4), (32, 3)]:
        for m in range(mmax+1):
            for a in combinations_with_replacement(range(1,k+1),m):
                rows.append(audit(k,a))
        for a in [[1]*36,[k]*36,[1]*18+[k]*18,[2,2,3,k-2,k-2], [1,k//2]]:
            rows.append(audit(k,a))
    improved, old_fails, neg = map(sum,zip(*rows))
    print("PASS layouts",len(rows),"negative",neg,"strict gain",improved,"old bound failures",old_fails)
    assert 0 < old_fails <= improved <= neg
