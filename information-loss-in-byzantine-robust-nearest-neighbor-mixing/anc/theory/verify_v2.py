"""Deterministic tests of the strict isospectral and residual-mixing propositions.
Run with Python + NumPy. No classifier training or data access.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
import itertools,csv
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parent
def save(name,rows):
    with (root/name).open('w', newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader();w.writerows(rows)
def weights(D,h):
    n=len(D)
    ranked=D.copy();np.fill_diagonal(ranked,-np.inf)
    r=ranked.argsort(axis=1,kind='stable')
    W=np.zeros_like(D)
    W[np.arange(n)[:,None],r[:,:h]]=1/h
    assert np.all(np.diag(W)>0)
    return W,(D[np.arange(n),r[:,h]]-D[np.arange(n),r[:,h-1]])
def norm(a):
    return np.linalg.svd(a,compute_uv=False).sum(-1)
def split(n,f,P,seed):
    rng=np.random.default_rng(seed)
    h=n-f;m=h-f;p=2*P+2
    beta=.42;a=f*beta/h
    t=np.r_[np.zeros(f),np.full(h-2*f,10.),np.full(f,180.),np.full(f,85.)]
    t=np.deg2rad(t+rng.uniform(-1,1,n)*.25*f/h)
    R=np.stack([np.cos(t),-np.sin(t),np.sin(t),np.cos(t)],1).reshape(n,2,2)
    T=R@np.diag([.5,.01])
    X=np.zeros((n,p,p))
    B=np.eye(P)/np.sqrt(P)
    X[:h,:P,:P]=a*B;X[h:,:P,:P]=(a-beta)*B
    X[:h,P:2*P,P:2*P]=(beta-a)*B;X[h:,P:2*P,P:2*P]=a*B
    X[:,-2:,-2:]=T
    Y=X.copy();Y[:,:P]*=-1
    L=np.linalg.qr(rng.normal(size=(p,p)))[0]
    V=np.linalg.qr(rng.normal(size=(p,p)))[0]
    truth=[]
    for x in [L@X@V,L@Y@V]:
        spec=np.linalg.svd(x,compute_uv=False)
        assert spec.min()>1e-10 and np.ptp(spec,axis=0).max()<1e-10
        i,j=np.triu_indices(n,1)
        sv=np.linalg.svd(x[i]-x[j],compute_uv=False)
        D=np.zeros((n,n));D[i,j]=np.linalg.norm(sv,axis=1);D+=D.T.copy()
        assert D[i,j].min()>1e-12
        W,g=weights(D,h)
        assert g.min()>.003 and np.linalg.matrix_rank(W)==2
        assert np.all(W[:,h:]>0)
        exp=np.zeros_like(W);exp[:m,:m]=1/h;exp[h:,:m]=1/h
        exp[:,h:]=1/h;exp[m:h,f:h]=1/h
        assert np.array_equal(W,exp)
        D[:]=0;D[i,j]=sv.sum(1);D+=D.T.copy()
        A,ng=weights(D,h)
        assert ng[:h].min()>.017
        assert (A[:h,h:]==0).all()
        z=x.reshape(n,-1);mu=x[:h].mean(0)
        assert np.max(abs((A@z)[:h]-mu.ravel()))<1e-11
        truth.append((mu,[z@z.T,sv,W,W@z]))
    (M,obs),(N,alt)=truth
    err=max(np.max(abs(x-y)) for x,y in zip(obs,alt))
    assert err<1e-10
    r=norm(T[:h,None]-T[None,:h]).sum()/h/(h-1)
    v=(norm(T[:h]-T[:h].mean(0))**2).mean()
    assert r<=5*f/h and v<=9*f/h
    loss=1-norm((M+N)/2)/norm(M)
    target=a*np.sqrt(P)/(beta*np.sqrt(P)+norm(T[:h].mean(0)))
    assert abs(loss-target)<1e-10
    return dict(n=n,f=f,P=P,seed=seed,cutoff=g.min(),honest_nuc_gap=ng[:h].min(),
                observation_err=err,spread=np.ptp(spec,0).max(),rank=np.linalg.matrix_rank(W),
                action_loss=loss,asymptote=f/h,first=norm(M-N)/2/r,second=(norm(M-N)/2)**2/v)
def shift(n,f,seed):
    h=n-f
    rng=np.random.default_rng(seed)
    sizes=(n//2,n-n//2)
    assert min(sizes)>f
    V=np.zeros((n,n+1))
    i=0
    for k in sizes:
        V[i:i+k,i:i+k]=(np.eye(k)-np.ones((k,k))/k)*np.sqrt(k/(k-1))
        i+=k
    V[:,:n]+=rng.uniform(-1,1,(n,n))*1e-4/n
    s=np.r_[np.ones(sizes[0]),-np.ones(sizes[1])]
    s-=s.mean()
    a=.3/np.sqrt(n)
    X=V.copy();X[:,-1]=a*s
    Y=V.copy();Y[:,-1]=-a*s
    W,gap=weights(np.linalg.norm(X[:,None]-X[None,:],axis=2),h)
    assert gap.min()>1e-13
    assert np.allclose(W@s,-f/h*s)
    assert np.allclose(X@X.T,Y@Y.T)
    assert np.allclose(W,weights(np.linalg.norm(Y[:,None]-Y[None,:],axis=2),h)[0])
    def layer(w):return w*np.eye(n)+(1-w)*W
    crit=f/n
    assert np.linalg.matrix_rank(layer(crit))<n
    assert np.allclose(layer(crit)@(X-Y),0)
    assert np.linalg.norm((X-Y)[:h].mean(0))>0
    errs=[];ratios=[]
    for w in (crit+1e-4,np.sqrt(crit),.75,1.):
        A=layer(w);c=(n*w-f)/h
        errs.append(np.max(abs(np.linalg.solve(A,A@X)-X)))
        ratios.append(np.linalg.norm(A@(X-Y))/np.linalg.norm(X-Y)/c)
        assert abs(ratios[-1]-1)<1e-9
        assert errs[-1]<1e-8
    return dict(n=n,f=f,seed=seed,cutoff=min(gap),threshold=crit,
                singular_rank=np.linalg.matrix_rank(layer(crit)),inverse_error=max(errs),
                sharpness=max(abs(v-1) for v in ratios))
if __name__=='__main__':
    a=[split(n,f,P,s) for n,f in [(3,1),(4,1),(6,2),(9,1),(11,3),(20,4),(21,7),(31,2)]
       for P,s in itertools.product([1,2,8,24],range(4))]
    b=[shift(n,f,s) for n in range(4,35) for f in range(1,n//3+1) for s in range(3)]
    save('strict.csv',a);save('residual.csv',b)
    print(len(a),min(r['cutoff'] for r in a),min(r['honest_nuc_gap'] for r in a),max(r['observation_err'] for r in a))
    print(len(b),max(r['inverse_error'] for r in b),max(r['sharpness'] for r in b))


