"""Fixed-graph square witnesses. Each report is (n+4) by (n+4) at one block."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from motivation import gram,root,manifest,exact_rank
import numpy as np, csv,json,hashlib

def complete(z,g):
    # Opposite phases cancel including the odd final singleton.
    r=np.sqrt(1-z*z)
    count=(g+1)//2
    target=r[g-1] if g%2 else 1.
    q=np.zeros((len(z),2))
    q[g:,0]=r[g:]
    for k in range(count):
        theta=2*np.pi*k/count
        u=np.array([np.cos(theta),np.sin(theta)])
        i=2*k
        if i==g-1:
            q[i]=r[i]*u
        else:
            l=(r[i]**2-r[i+1]**2+target**2)/(2*target)
            q[i]=l*u+np.sqrt(r[i]**2-l**2)*np.array([-u[1],u[0]])
            q[i+1]=target*u-q[i]
    assert np.linalg.norm(q[:g].sum(axis=0))<1e-10
    assert np.allclose(np.linalg.norm(q,axis=1),r)
    return q
def block(x,y,z):
    return np.array([[x,-y,-z,0],[y,x,0,z],[z,0,x,-y],[0,-z,y,x]])
def test(B,g):
    n=len(B)
    w=(np.arange(n)<g)/g
    rank=exact_rank(B)
    if exact_rank(np.vstack([B,np.arange(n)<g]))==rank:return
    K=np.linalg.svd(B)[2][rank:].T
    z=K@(K.T@w)
    z/=2*abs(z).max()
    Q=complete(z,g)
    G=gram(B)
    V=np.linalg.cholesky((1+G)/2)
    H=(np.eye(n)-2*V[:,:,None]*V[:,None,:])/np.sqrt(n)
    d0=np.sum((H[:,None]-H[None])**2,axis=(2,3))
    def gap(d):
        return (np.where(B==0,d,np.inf).min(1)-np.where(B==1,d,-np.inf).max(1)).min()
    margin=gap(d0)
    assert margin>0
    t=np.sqrt(margin/8)
    X=np.zeros((n,n+4,n+4))
    X[:,:n,:n]=H
    X[:,n:,n:]=t/2*np.stack([block(x,*q) for x,q in zip(z,Q)])
    Y=X.copy()
    Y[:,n:,n:]-=t*z[:,None,None]*np.eye(4)
    S=np.linalg.svd(np.concatenate([X,Y]),compute_uv=False)
    assert S.min()>0 and np.max(abs(S-S[0]))<1e-12
    def d(U):
        U=U.reshape(n,-1)
        return U@U.T
    assert np.max(abs(d(X)-d(Y)))<1e-12
    delta=gap(np.sum((X[:,None]-X[None])**2,axis=(2,3)))
    assert delta>=margin/2-1e-12
    err=np.max(abs(B@(X-Y).reshape(n,-1)/16))
    assert err<1e-10
    C=np.linalg.svd(H[:g].mean(axis=0),compute_uv=False).sum()
    a=t*(w@z)
    assert a>0 and abs(np.linalg.svd(X[:g].mean(0),compute_uv=False).sum()-C-2*a)<1e-11
    return err,delta,C,a
if __name__=='__main__':
    rng=np.random.default_rng(20270101)
    for g in range(3,101):
        for _ in range(10):complete(rng.uniform(-.5,.5,g+2),g)
    rows=[]
    for line in (root/'analysis/motivation.sha256').read_text().splitlines():
        key=line[66:]
        if '-nnm' not in key:continue
        raw=(root/key).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==manifest[key]==line[:64]
        r=json.loads(raw)
        for rd,B in zip([1,10,20,30,40],r['nnm']):
            v=test(np.array(B,int),20-r['actual_bad'])
            if v:rows.append([key,rd,*v])
    assert len(rows)==1160
    with (root/'analysis/square_graph.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['file','round','mix_error','squared_gap','common','signal'])
        writer.writerows(rows)
    err,d,c,a=np.array([r[2:] for r in rows]).T
    print(len(rows),err.max(),d.min(),'median pair loss, one block',np.median(2*a/(c+2*a)))

