"""Direct checks with dense changes of basis, using row norms of the computed reports."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import itertools,csv,numpy as np
from pathlib import Path
R=np.random.default_rng(319)
def mix(x,h,nuclear=False):
    n=len(x);K=np.zeros((n,n))
    i,j=np.triu_indices(n,1)
    s=np.linalg.svd(x[i]-x[j],compute_uv=False)
    K[i,j]=s.sum(1) if nuclear else np.linalg.norm(s,axis=1)
    K+=K.T.copy()
    np.fill_diagonal(K,-1.)
    # Theorem uses an index-based tie rule. Only ties within 1e-10 are grouped.
    u=np.argsort(K.round(10),axis=1,kind='stable')[:,:h]
    return x[u].mean(1),u,K
def test(n,f,P,b):
    h=n-f;m=h-f;p=2*P+2
    a=f*b/h
    L=np.linalg.qr(R.normal(size=(p,p)))[0];V=np.linalg.qr(R.normal(size=(p,p)))[0]
    def world(sig):
        amb=np.zeros((n,p))
        amb[:h,:P]=sig*a/np.sqrt(P);amb[:h,P:2*P]=(b-a)/np.sqrt(P)
        amb[h:,:P]=sig*(a-b)/np.sqrt(P);amb[h:,P:2*P]=a/np.sqrt(P)
        amb[:m,-2]=-.5;amb[m:h,-2]=.5;amb[h:,-1]=.5
        x=(L[None]*amb[:,None,:])@V.T
        spec=np.linalg.svd(x,compute_uv=False)
        z=x.reshape(n,-1);mu=x[:h].mean(0)
        y,i,d=mix(x,h)
        w,j,t=mix(x,h,True)
        assert ((i>=h).sum(1)==f).all() and (j[:h]<h).all()
        assert np.max(abs(w[:h]-mu))<1e-10
        return mu,[spec,z@z.T,y,i,d,t]
    M,u=world(1);N,v=world(-1)
    diff=max(np.max(abs(x-y)) for x,y in zip(u,v))
    spread=np.ptp(u[0],axis=0).max()
    assert max(diff,spread)<1e-10
    nu=lambda x:np.linalg.svd(x,compute_uv=False).sum()
    loss=1-nu((M+N)/2)/nu(M)
    assert abs(loss-a*np.sqrt(P)/(b*np.sqrt(P)+(h-2*f)/(2*h)))<1e-10
    k=(nu((M-N)/2)**2)/(m*f/h**2)
    assert abs(k-b*b*f*P/m)<1e-9
    return dict(n=n,f=f,P=P,beta=b,spectrum_spread=spread,observable_error=diff,kappa_lower=k,action_loss=loss)
if __name__=='__main__':
    rows=[test(n,f,P,b) for (n,f),P,b in itertools.product([(3,1),(4,1),(7,1),(9,3),(11,3),(20,4),(21,7)],[1,2,4,16,40],[.25,.49])]
    with Path(__file__).with_suffix('.csv').open('w',newline='') as fp:
        w=csv.DictWriter(fp,rows[0]);w.writeheader();w.writerows(rows)
    print(len(rows),max(r['spectrum_spread'] for r in rows),max(r['observable_error'] for r in rows))
    print([r['action_loss'] for r in rows if r['n']==20 and r['beta']==.49])
