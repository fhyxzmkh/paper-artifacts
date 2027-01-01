"""Finite diagnostics for Appendix D. No model training or external data."""
import numpy as np
rng=np.random.default_rng(7923)
tet=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/np.sqrt(3)
tri=np.array([[1,0],[-.5,np.sqrt(.75)],[-.5,-np.sqrt(.75)]])
count=0
smallest=1.
for n in list(range(4,65))+[81,99,129]:
    k=n//2
    ell=n-k
    z=np.repeat([2*ell/n,-2*k/n],[k,ell])
    X=np.zeros((n,6))
    X[:k,:3]=tet[np.arange(k)%4]
    X[k:,3:5]=tri[np.arange(ell)%3]
    X[:,:5]+=rng.normal(size=(n,5))*1e-3
    X[:,5]=z/4
    Y=X.copy()
    Y[:,5]*=-1
    assert np.max(np.sum(X**2,1))<2
    assert np.allclose(X@X.T,Y@Y.T)
    d=np.linalg.norm(X[:,None]-X[None],axis=2)
    assert np.array_equal(d,np.linalg.norm(Y[:,None]-Y[None],axis=2))
    order=d.argsort(axis=1)
    ds=np.sort(d,axis=1)
    for f in range(1,n//3+1):
        h=n-f
        delta=f/n
        gap=np.min(ds[:,h]-ds[:,h-1])
        assert gap>0
        smallest=min(smallest,gap)
        assert np.all(z[order[:,h:]]==z[:,None])
        assert abs(z[f:].mean())>1e-8
        H=np.r_[0:h//2,k:k+h-h//2]
        assert np.var(z[H])>=8/9-1e-12
        V=np.var(X[H],axis=0).sum()
        def avg(A): return A[order[:,:h]].mean(axis=1)
        Z=avg(X)
        for s in [0,delta,np.sqrt(delta),1]:
            lam=(s-delta)/(1-delta)
            out=s*X+(1-s)*Z
            alt=s*Y+(1-s)*avg(Y)
            assert np.max(abs(out-alt-lam*(X-Y)))<1e-12
            D=np.sum((out[H]-X[H].mean(axis=0))**2)/h
            assert D>=lam**2/18-1e-12
            if D<=25*f/h*V: assert abs(lam)<=37*np.sqrt(delta)
            if s==np.sqrt(delta): assert D<=25*f/h*V+1e-12
        count+=1
print('PASS',count,'(n,f) pairs, 4 weights each. Smallest cutoff gap',smallest)
