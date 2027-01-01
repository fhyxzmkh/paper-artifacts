"""Independent numerical falsification tests. No files from the user's checks are read."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,json,itertools
from pathlib import Path
rng=np.random.default_rng(20261231)
pairs=[(3,1),(4,1),(11,1),(6,2),(10,3),(20,4),(21,7)]
orders=[(1,1),(1,2),(1.5,3),(2,2),(1,np.inf),(np.inf,np.inf)]
def norm(x,r):return np.linalg.norm(np.linalg.svd(x,compute_uv=False),ord=r,axis=-1)
def dist(x,r):
    i,j=np.triu_indices(len(x),1);d=np.zeros((len(x),len(x)))
    d[i,j]=norm(x[i]-x[j],r)
    return d+d.T
def mix(x,h,r):
    d=dist(x,r);np.fill_diagonal(d,-1)
    ix=d.argsort(1,kind='stable')[:,:h]
    cutoff=np.diff(np.sort(d)[:,h-1:h+1]).min()
    return x[ix].mean(1),ix,d,cutoff
def check(n,f,p,q,r,jitter):
    h=n-f;m=h-f;P=p-1
    B=np.eye(p);B[-1,-1]=0;B/=np.sqrt(P)
    theta=1 if np.isinf(r) else (1-.5**r)**(1/r)
    t=.99*theta if jitter else .25
    beta=t/norm(B,r);a=f*beta/h
    X=np.r_[np.full(h,a),np.full(f,a-beta)][:,None,None]*B
    X[:,-1,-1]=np.r_[np.zeros(m),np.ones(f),np.full(f,.5)]
    if jitter:
        X[:,-1,-1]+=rng.uniform(-.0005,.0005,n)
        X[:,-1,0]+=rng.uniform(-.0005,.0005,n)
    X2=X.copy();X2[:,:P]*=-1
    y,i,d,gap=mix(X,h,r)
    y2,i2,d2,_=mix(X2,h,r)
    assert ((i>=h).sum(1)==f).all() and np.array_equal(i,i2)
    assert np.array_equal(d,d2) or np.allclose(d,d2)
    if jitter:assert gap>0
    z=X.reshape(n,-1);z2=X2.reshape(n,-1)
    assert np.allclose(z@z.T,z2@z2.T)
    assert np.allclose(np.linalg.svd(X,compute_uv=False),np.linalg.svd(X2,compute_uv=False))
    err=np.max(abs(y-y2));assert err<1e-10
    M=X[:h].mean(0)
    radius=norm(M-X2[:h].mean(0),q)/2
    R=dist(X[:h],q).sum()/h/(h-1)
    V=(norm(X[:h]-M,q)**2).mean()
    if not jitter:
        e=1/q-1/r
        assert np.isclose(radius/R,(h-1)/(8*m)*P**e)
        assert np.isclose(radius**2/V,f/(16*m)*P**(2*e))
    return float(err),float(gap)
def upper():
    n=int(rng.integers(3,22));f=int(rng.integers(1,n//3+1));h=n-f;m=h-f
    q,r=orders[rng.integers(len(orders))]
    p=int(rng.integers(2,7));e=1/q-1/r
    x=rng.standard_normal((n,p,p+1));x[h:]*=10**rng.uniform(-2,2)
    y,*_=mix(x,h,r)
    med=y[dist(y,r).sum(1).argmin()]
    M=x[:h].mean(0)
    R=dist(x[:h],q).sum()/h/(h-1)
    V=(norm(x[:h]-M,q)**2).mean()
    err=norm(med-M,q)
    A=2*(2+n/h)*(h-1)/m*p**e
    B=16*(2+n/h)**2*(h/m)*(f/m)*p**(2*e)
    assert err<=A*R+1e-9 and err**2<=B*V+1e-9
    assert (norm(y[:h]-M,r)**2).mean()<=16*(f/h)*V+1e-9
    g=int(rng.integers(h,n+1))
    assert norm(med-x[:g].mean(0),q)<=14*p**e*dist(x[:g],q).sum()/g/(g-1)+1e-9
def equal(n,f,P):
    h=n-f;m=h-f;a=f/(4*h);b=.25
    def diff(g):return np.sqrt(P)*(np.hypot(g,b-a)-np.hypot(g,a))
    g=0.
    while diff(g)>.5:g=g*2+.125
    s=.5-diff(g)
    J=np.kron(np.eye(P//2),[[0,-1],[1,0]])
    X=np.zeros((n,P+2,P+2))
    X[:,:P,:P]=(g*J+np.r_[np.full(h,a),np.full(f,a-b)][:,None,None]*np.eye(P))/np.sqrt(P)
    X[:m,P,P]=-.5;X[m:h,P,P]=.5;X[h:,P+1,P+1]=s
    X2=X.copy();X2[:,:P,:P]=X[:,:P,:P].transpose(0,2,1)*-1
    assert np.ptp(norm(X,1))<1e-10
    assert np.allclose(mix(X,h,2)[0],mix(X2,h,2)[0])
    y,ix,*_=mix(X,h,1)
    assert (ix[:h]<h).all()
    assert np.allclose(y[:h],X[:h].mean(0))
    return float(np.ptp(norm(X,1)))
if __name__=='__main__':
    values={}
    for jitter in (False,True):
        results=[check(n,f,p,q,r,jitter) for (n,f),p,(q,r) in itertools.product(pairs,[2,4,9],orders)]
        values['strict' if jitter else 'exact']=dict(count=len(results),max_error=max(v[0] for v in results),min_cutoff=min(v[1] for v in results))
    for _ in range(1500):upper()
    values['random_upper_passed']=1500
    z=[equal(n,f,P) for n,f in pairs for P in (6,18,40)]
    values['equal_nuclear']=dict(count=len(z),max_spread=max(z))
    print(values);Path('checks.json').write_text(json.dumps(values,indent=2))
