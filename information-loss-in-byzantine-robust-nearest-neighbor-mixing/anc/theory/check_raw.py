"""Small finite diagnostics for raw.tex. Run with Python 3 and NumPy."""
import numpy as np
from itertools import combinations
from functools import lru_cache
rng=np.random.default_rng(512617)

def norm(x,q):
    return np.linalg.norm(np.linalg.svd(x,compute_uv=False),ord=q,axis=-1)

def near(d,h):
    d=d.copy()
    np.fill_diagonal(d,-1)
    return np.argsort(d,axis=1,kind='stable')[:,:h]

@lru_cache(None)
def subsets(n,f):
    return [np.array(list(combinations(range(n),g))) for g in range(n-f,n+1)]

def scores(x,f,q):
    vals=[]
    for J in subsets(len(x),f):
        g=J.shape[1]
        block=x[J]
        mu=block.mean(axis=1)
        worst=np.zeros(len(J))
        for l in range(1,f+1):
            drop=np.array(list(combinations(range(g),l)))
            change=(block[:,drop].sum(axis=2)-l*mu[:,None])/(g-l)
            worst=np.maximum(worst,norm(change,q).max(axis=1))
        vals.append((worst,mu))
    return np.concatenate([a for a,b in vals]),np.concatenate([b for a,b in vals])

def apply(A,x):
    return (A@x.reshape(len(x),-1)).reshape(x.shape)

count=changed=0
ratios=np.zeros(6)
for n in range(3,10):
 for f in range(1,n//3+1):
  h,m=n-f,n-2*f
  delta=f/n
  for g in range(h,n+1):
   for q,r in [(1,2),(1,np.inf),(2,2),(2,np.inf),(np.inf,np.inf)]:
    for scale in [0,0.03,1,100]:
     H=rng.permutation(n)[:g]
     X=rng.normal(size=(n,3,4))
     if scale==0: X[H]=X[H[0]]
     X[np.setdiff1d(np.arange(n),H)]*=rng.choice([1,10,100])
     M=X[H].mean(axis=0)
     dist=norm(X[:,None]-X[None],q)
     R=dist[np.ix_(H,H)].sum()/(g*(g-1))
     V=np.mean(norm(X[H]-M,q)**2)
     W=np.zeros((n,n))
     W[np.arange(n)[:,None],near(norm(X[:,None]-X[None],r),h)]=1/h
     E=rng.normal(size=X.shape)
     E*=scale/norm(E,q)[:,None,None]
     rho,means=scores(X,f,q)
     idx=np.where((np.concatenate([np.pad(j,((0,0),(0,n-j.shape[1])),constant_values=-1) for j in subsets(n,f)])==np.r_[np.sort(H),np.full(n-g,-1)]).all(axis=1))[0].item()
     assert abs(means[idx]-M).max()<1e-9
     assert norm(means[rho.argmin()]-M,q)<=2*rho[idx]+1e-9
     assert rho[idx]<=(h-1)/(2*m)*R+1e-9 and rho[idx]**2<=f/m*V+1e-9
     for s in [1.01*delta,2*delta,delta**.5,1]:
        A=s*np.eye(n)+(1-s)*W
        Y=apply(A,X)+E
        Xp=np.linalg.solve(A,Y.reshape(n,-1)).reshape(X.shape)
        Z=Xp-X
        D=norm(Z[:,None]-Z[None],q).max()
        meanerr=max(norm(Z[j].mean(axis=1),q).max() for j in subsets(n,f))
        u,v=scores(Xp,f,q)
        err=norm(v[u.argmin()]-M,q)
        d=norm(Xp[:,None]-Xp[None],q)
        N=near(d,h)
        i=np.take_along_axis(d,N,axis=1)[:,-f:].sum(axis=1).argmin()
        fast=norm(Xp[N[i]].mean(axis=0)-M,q)
        changed+=int(np.any(np.sort(N)!=np.sort(near(dist,h))))
        T=np.sort(dist[np.ix_(H,H)],axis=1)[:,-f:].sum(axis=1).min()
        obs=np.array([D,meanerr,abs(rho-u).max(),err,fast,fast])
        bounds=np.array([2*scale*(1-delta)/(s-delta),scale+(1-s)*f/h*D,f/h*D,2*rho[idx]+(1+2*(3-s)*delta/(s-delta))*scale,2*(1/h+1/g)*T+scale+(5-s)*f/h*D,min(5*R,7*np.sqrt(f/m*V) if g==h else np.inf)+(1+2*(5-s)*delta/(s-delta))*scale])
        if np.any(obs>bounds+1e-8): raise AssertionError((n,f,g,s,q,r,obs,bounds))
        ratios=np.maximum(ratios,obs/(bounds+1e-8))
        count+=1
print('PASS',count,'cases,',changed,'with changed target neighbor sets')
print('Max observed / bound for diameter, subset mean, resilience drift, exhaustive, fast intermediate, fast final',ratios)
