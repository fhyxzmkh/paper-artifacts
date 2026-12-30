"""Recompute Table 1 and the D.1 endpoints with the floating-point routines."""
from math import exp,lgamma
import math
import numpy as np
import leak,compare
standard = leak.mask
truth = ['1.821 52.3 1.583 50.7 1.618 50.0','0.668 57.3 0.399 50.4 0.404 50.0','0.415 64.0 0.105 50.1 0.109 50.0']
extrema = []
for idx,eps in enumerate([1,2,4]):
    R=exp(eps)
    row=[]
    for T in [17,129,65]:
        best=max(range(-1,T,2),key=lambda c:standard(T,R,c)[1])
        if T !=65:
            val=leak.accuracy(T,R,best,1000,2048)[0]
            extrema.append(val)
            print(T,eps,best,val)
            continue
        for c in (1,best):
            acc,mu,_=leak.accuracy(T,R,c,1000,2048)
            row.extend([f'{(mu**-2-1)/(4*T):.3f}',f'{100*acc:.1f}'])
        mu,lo=compare.search(T,2,R)
        mu*=.999
        i,w,_=compare.levels(T)
        P=compare.basis(T,2)
        f0=np.exp(i*np.log1p(-mu)+(T-i)*np.log1p(mu))
        f=compare.match(P,w,np.clip(f0,lo,lo*R),P@(w*f0),lo,lo*R,np.zeros(3))[0]
        lb=np.array([lgamma(T+1)-lgamma(j+1)-lgamma(T-j+1) for j in range(T+1)])
        leak.mask=lambda *_: ((w*f)[::-1],mu,lb)
        acc=leak.accuracy(T,R,0,1000,2048)[0]
        leak.mask=standard
        row.extend([f'{(mu**-2-1)/(4*T):.3f}',f'{100*acc:.1f}'])
        print('Table 1',eps,' '.join(row))
        assert ' '.join(row)==truth[idx]
assert f'{min(extrema):.3f}'=='0.503' and f'{max(extrema):.3f}'=='0.530'
print('Table 1 and D.1 rounded values match.')
