"""Matched comparison, with a callback that exposes only purchased coefficients."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import csv
from pathlib import Path
import numpy as np
from scipy.stats import t as student
from diagnostics import spectrum, polar

def policy(p,t,read,adaptive,rng):
    h=p//t
    m=min(t//4,(p-t)//h) if adaptive else 0
    n=p-h*m
    assert n>=t and h*t<=p
    W=np.zeros((p,p))
    I=np.eye(p)
    for j in range(h if m else 0):
        V=I[:,j*t:(j+1)*t]
        A=np.array([read(i,V) for i in range(j*m,(j+1)*m)])
        W[j*m:(j+1)*m]=polar(A)@V.T
    if m:
        H=np.linalg.qr(W[:-n].T,mode='complete')[0][:,-n:]
        Q,R=np.linalg.qr(rng.normal(size=(n,n)))
        H=H@(Q*np.sign(np.diag(R)))
        assert np.linalg.norm(W[:-n]@H)<1e-9
    else:H=I
    Z=np.zeros((n,n))
    for i in range(n):
        indices=(i+np.arange(t))%n
        Z[i,indices]=read(p-n+i,H[:,indices])
    W[-n:]=polar(Z)@H.T
    assert np.linalg.norm(W@W.T-I)<1e-8
    return W

def run():
    p=256
    rng=np.random.default_rng(539151)
    q=spectrum(p)
    out=[]
    for j in range(24):
        G=rng.normal(size=(p,p))/np.sqrt(p)
        U,d,V=np.linalg.svd(G)
        for name,X,opt in [('Gaussian',G,d.sum()),('Quantile',(U*q)@V,q.sum()),('Flat',U@V,p)]:
            for t in [16,32,64,128,192,240]:
                results=[]
                for adaptive in [False,True]:
                    seen=[]
                    def read(i,B):
                        seen.append((i,B.shape[1]))
                        return X[i]@B
                    W=policy(p,t,read,adaptive,rng)
                    assert seen==[(i,t) for i in range(p)]
                    results.append(1-(X*W).sum()/opt)
                out.append([j,name,t/p,p*t,*results,results[0]-results[1]])
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['draw','law','u','cost','fixed','two_batch','gain'])
        w.writerows(out)
    for name in ['Gaussian','Quantile','Flat']:
        for u in sorted(set(a[2] for a in out)):
            z=np.array([a[-3:] for a in out if a[1]==name and a[2]==u])
            avg=z.mean(0)
            radius=student.ppf(.975,len(z)-1)*z[:,-1].std(ddof=1)/np.sqrt(len(z))
            print(name,u,*np.round([*avg,avg[-1]-radius,avg[-1]+radius],6),int((z[:,-1]>0).sum()))
if __name__=='__main__':run()
