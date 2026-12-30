"""Finite scalar minimax bounds for estimating an empirical bit proportion."""
import numpy as np
from scipy.stats import binom
from scipy.optimize import minimize
import csv
from pathlib import Path

root=Path(__file__).resolve().parent
prev=root.parent/'FL-joint'

def experiment(n,mu):
    # row r is the distribution of number of positive reports given r positives
    P=np.zeros((n+1,n+1))
    for r in range(n//2+1):
        a=binom.pmf(np.arange(r+1),r,(1+mu)/2)
        b=binom.pmf(np.arange(n-r+1),n-r,(1-mu)/2)
        P[r]=np.convolve(a,b)
        P[n-r]=P[r,::-1].copy()
    t=np.arange(n+1)/n
    assert np.max(abs(P.sum(1)-1))<1e-12
    assert np.max(abs(P@t-(.5+mu*(t-.5))))<1e-12
    return t,P

def minimax(n,mu):
    t,P=experiment(n,mu)
    def risk(d):
        return t*t - 2*t*(P@d) + P@(d*d)
    # Any prior gives a lower bound. Its posterior mean gives an upper bound.
    h=n//2+1
    def eval_prior(w):
        pi=np.pad(w,(0,n+1-h))
        pi=.5*(pi+pi[::-1])
        z=pi@P
        d=np.divide((pi*t)@P,z,out=np.full_like(t,.5),where=z>0)
        r=risk(d)
        r=(r+r[::-1])*.5
        return pi@r,r
    support=[0,n//2]
    w=np.zeros(h);w[support]=.5
    for _ in range(45):
        def fun(u):
            a=np.zeros(h);a[support]=u
            score,r=eval_prior(a)
            return -score,-r[support]
        fit=minimize(fun,w[support],jac=True,method='SLSQP',bounds=[(0,1)]*len(support),
                     constraints=[dict(type='eq',fun=lambda u:u.sum()-1,jac=lambda u:np.ones_like(u))],
                     options={'ftol':1e-14,'maxiter':500})
        w[:]=0;w[support]=np.maximum(fit.x,0);w/=w.sum()
        low,r=eval_prior(w)
        top=int(r[:h].argmax())
        if r.max()-low<2e-9 or top in support:break
        support.append(top)
    raw=.5+(t-.5)/mu
    V=(1/mu**2-1)/(4*n)
    assert abs(risk(raw).max()-V)<1e-10
    assert -1e-12<=r.max()-low<1e-6
    return dict(mu=mu,unbiased=V,clipped=risk(np.clip(raw,0,1)).max(),
            linear=V/(1+4*V),lower=low,upper=r.max(),gap=r.max()-low)

if __name__=='__main__':
    rows=[]
    with (prev/'channels.csv').open() as f:
        tab=[a for a in csv.DictReader(f) if a['eps']=='4.0']
    with (prev/'orders.csv').open() as f:
        four={int(a['T']):float(a['m']) for a in csv.DictReader(f) if a['order']=='4'}
    for T in [16,64,256]:
        gains={a['method']:float(a['m'])/np.sqrt(T) for a in tab if int(a['T'])==T}
        gains['four']=four[T]/np.sqrt(T)
        assert len(gains)==5
        for n in [32,128,512,1024]:
            group=[dict(n=n,T=T,eps=4,method=k,**minimax(n,v)) for k,v in gains.items()]
            rows.extend(group)
            print(n,T,' '.join(a['method']+' %.7f'%a['upper'] for a in group),flush=True)
    with (root/'minimax.csv').open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0]);out.writeheader();out.writerows(rows)
    print('max gap',max(r['gap'] for r in rows))
