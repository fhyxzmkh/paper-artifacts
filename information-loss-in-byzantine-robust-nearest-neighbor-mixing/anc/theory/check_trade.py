"""Checks of the stability/spread tradeoff, avoiding any learning task."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import json,numpy as np
from pathlib import Path
from verify_v2 import weights
from math import sqrt,radians,sin,cos,hypot
rng=np.random.default_rng(971)
c=sqrt(1.0004)
assert c*sin(radians(5.25))<.092
assert hypot(c*sin(radians(47.75)),sqrt(2)*.42)<.951
assert c*cos(radians(5.25))>.995
assert c*(cos(radians(.25))-cos(radians(4.75)))>.003
assert c*c*(sin(radians(47.25))**2-sin(radians(42.75))**2)>.078
assert 1.02*sin(radians(37.25))+.42>1.037
assert 1.02*sin(radians(.125))<.003
def norm(x,r):
    return np.linalg.norm(np.linalg.svd(x,compute_uv=False),ord=r,axis=-1)
def spread(n,f,r):
    h=n-f;delta=f/n;s=sqrt(delta)
    X=rng.normal(size=(n,3,5))
    X[h:]*=10**rng.uniform(-2,2)
    D=norm(X[:,None]-X[None,:],r)
    W,_=weights(D,h)
    A=s*np.eye(n)+(1-s)*W
    M=X[:h].mean(0)
    def disp(Y):
        return np.mean(norm(Y[:h]-M,r)**2)
    mixed=np.einsum('ij,jkl->ikl',A,X)
    ratio=disp(mixed)/disp(X)
    assert ratio<(s+4*(1-s)*sqrt(f/h))**2+1e-9
    assert ratio<=25*f/h+1e-9
    Z=np.linalg.inv(A)
    coeff=np.max(np.abs(Z[:,None]-Z[None,:]).sum(-1))/2
    assert coeff<=1+1/s+1e-9
    u=np.zeros(n);u[0]=1
    W2,_=weights(np.abs(u[:,None]-u[None,:]),h)
    val=(s*np.eye(n)+(1-s)*W2)@u
    observed=np.mean((val[:h]-1/h)**2)/np.var(u[:h])
    assert abs(observed-(1+(h-1)*s**2)/h)<1e-9
    return ratio/(f/h),coeff/(1+1/s)
results=[spread(n,f,r) for n in range(3,26) for f in range(1,n//3+1) for r in (1,1.5,2,3,np.inf)]
report=dict(trials=len(results),max_spread_over_fh=max(x for x,y in results),max_observed_inverse_over_bound=max(y for x,y in results))
print(report)
Path(__file__).with_name('trade_checks.json').write_text(json.dumps(report,indent=2))
