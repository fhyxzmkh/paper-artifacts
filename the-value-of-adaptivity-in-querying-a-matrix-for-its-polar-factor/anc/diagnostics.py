"""No data downloads. All masks and bases are chosen without reading the target unless paid."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import csv
import numpy as np
from scipy.optimize import brentq
from pathlib import Path
root=Path(__file__).resolve().parent
def widths(p,k):
    assert 0<=k<=p*(p+1)//2
    b=0
    while b<p and (b+1)*p-b*(b+1)//2<=k:b+=1
    extra=k-b*p+b*(b-1)//2
    return [min(b+(i<extra),p-i) for i in range(p)]

def sequential(p,k,read):
    W=np.zeros((p,p))
    estimate=np.zeros_like(W)
    B=np.eye(p)
    used=0
    for i,d in enumerate(widths(p,k)):
        assert 1<=d<=p-i
        V=B[:,:d]
        ans=read(i,V)
        used+=len(ans)
        estimate[i]=V@ans
        x=ans/np.linalg.norm(ans) if np.linalg.norm(ans)>0 else np.eye(1,d).ravel()
        W[i]=V@x
        # Reflect the chosen direction onto the first frame vector and discard it.
        z=x.copy()
        z[0]+=1 if z[0]>=0 else -1
        z/=np.linalg.norm(z)
        B[:,:d]-=2*np.outer(V@z,z)
        B=B[:,1:]
    assert used==k
    assert np.max(abs(W@W.T-np.eye(p)))<1.e-9
    return W,estimate


def polar(A):
    U,_,V=np.linalg.svd(A,full_matrices=False)
    return U@V

def near(X,m,rng):
    p=len(X); n=p//2
    k=p*p-m*m
    ids=rng.permutation(p*p)[:k]
    C=np.zeros_like(X);C.flat[ids]=X.flat[ids]
    yield 'random',polar(C)
    corner=np.zeros_like(X)
    corner[:-m]=X[:-m];corner[-m:,:-m]=X[-m:,:-m]
    yield 'corner',polar(corner)
    A=X[:-m]
    V=np.linalg.svd(A,full_matrices=True)[2]
    for name,rows in [('top',np.arange(m,p)),('weak',np.r_[0:p-2*m,p-m:p])]:
        R=V[rows].T
        ans=X[-m:]@R
        assert A.size+ans.size==k
        yield name,polar(np.vstack((A,ans@R.T)))
    L=X[:n,:n];R=X[n:,n:]
    U,d,V=np.linalg.svd(L); H,e,K=np.linalg.svd(R)
    C=U.T@X[:n,n:]@K.T; D=H.T@X[n:,:n]@V.T
    # Dense simulator. Pass through the unpaired entries and one linear answer per pair.
    assert L.size+R.size+2*(n*n-m*m)+m*m==k
    for name,sgn in [('difference',-1),('sum',1)]:
        ans=(C[:m,:m]+sgn*D[:m,:m].T)/2
        B=C.copy();F=D.copy()
        B[:m,:m]=ans;F[:m,:m]=sgn*ans.T
        yield name,polar(np.block([[L,U@B@K],[H@F@V,R]]))

def quarter(X):
    p=len(X)
    i=np.arange(p)
    mask=(i[None,:]-i[:,None])%p < p//4
    assert mask.sum()==p*p//4
    yield 'balanced',polar(np.where(mask,X,0))
    # This block has a complete left frame and potentially nonunique polar.
    A=X[:p//4]
    B=np.zeros_like(X);B[:p//4]=polar(A)
    yield 'rows',B
    W,_=sequential(p,p*p//4,lambda i,V:X[i]@V)
    yield 'sequential',W

def spectrum(p):
    return np.array([2*np.cos(brentq(lambda t:t-np.sin(2*t)/2-np.pi*(i+.5)/(2*p),0,np.pi/2)) for i in range(p)])

def check_offset():
    rng=np.random.default_rng(1434)
    for n in [4,8,16,32]:
        X=rng.normal(size=(2*n,2*n))
        U,d,V=np.linalg.svd(X[:n,:n]);H,e,K=np.linalg.svd(X[n:,n:])
        Y=np.block([[U.T@X[:n,:n]@V.T,U.T@X[:n,n:]@K.T],[H.T@X[n:,:n]@V.T,H.T@X[n:,n:]@K.T]])
        for i in range(n):
            for j in range(n,2*n):
                a=np.eye(2*n)[i];b=np.eye(2*n)[j]
                z=(a+b)@Y@(b-a)-e[j-n]+d[i]
                assert abs(z-(Y[i,j]-Y[j,i]))<1e-11

def run():
    check_offset()
    rng=np.random.default_rng(428719)
    with (root/'trials.csv').open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(['p','draw','law','cost','rule','loss'])
        for p,N in [(64,24),(128,24),(256,24),(512,8)]:
            q=spectrum(p)
            for draw in range(N):
                G=rng.normal(size=(p,p))/np.sqrt(p)
                U,s,V=np.linalg.svd(G)
                for name,X,opt in [('Gaussian',G,s.sum()),('Quantile',(U*q)@V,q.sum()),('Flat',U@V,p)]:
                    for m in [0,p//8,p//16]:
                        K=p*p//4 if not m else p*p-m*m
                        for rule,W in (quarter(X) if not m else near(X,m,np.random.default_rng(112*p+draw+2000*m))):
                            loss=1-np.sum(W*X)/opt
                            assert abs(loss-1)<=1+1e-10
                            writer.writerow([p,draw,name,K,rule,loss])
            print('finished',p,flush=True)
            f.flush()

if __name__=='__main__':run()
