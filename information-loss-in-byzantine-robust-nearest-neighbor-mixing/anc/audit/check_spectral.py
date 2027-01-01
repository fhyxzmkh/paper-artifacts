"""Evaluate the weak dual from observations; no search procedure or proxy singular values."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from pathlib import Path
import csv,numpy as np
root=Path(__file__).resolve().parents[1]
def sv(X):return np.linalg.svd(X,compute_uv=False)
def check(X,G,A,w,spec,H,G0,B,t,reference=None):
    # D is the (unscaled) feasible spectral-ball action, B defines an affine nuclear majorant.
    D=G0+t*B
    scale=max(1,sv(D)[0])
    assert 0<=t<=1
    K=np.linalg.norm(1+sv(B))
    J=np.outer(w,G0.ravel())+A.T@H
    cost=(spec*sv(H.reshape(-1,10,196))).sum()
    # X = projected reports. The residual reports have prescribed Frobenius Gram R.
    r,Gv=np.linalg.eigh(G-X@X.T)
    mask=sv(X)>1e-10*sv(X)[0]
    Q=np.linalg.svd(X,full_matrices=False)[2][mask]
    T=J-(J@Q.T)@Q
    penalty=sv(np.sqrt(np.maximum(r,0))[:,None]*(Gv.T@T)).sum()
    if reference is not None:
        assert np.linalg.norm(X-(reference@Q.T)@Q)<1e-7
        # Thin SVD of actual residuals checks eigen factor without cancellation.
        L,s,_=np.linalg.svd(reference-X,full_matrices=False)
        exact=sv(s[:,None]*(L.T@T)).sum()
        assert abs(exact-penalty)<2.e-5,(exact,penalty)
        assert exact<=penalty+1e-6
    slack=(J*X).sum()-penalty-cost-t*K
    val=t+min(slack,slack/np.sqrt(10))
    return 1-val/scale
def main():
    import sys
    ref=np.load(root/'analysis/spectral_reference.npy',mmap_mode='r') if '--cross-check' in sys.argv else None
    data=np.load(root/'analysis/spectral_inputs.npz')
    P,G,spec,h=[data[k] for k in ['P','G','spec','h']]
    E=np.eye(20)
    ii,jj=np.triu_indices(20,1)
    E=np.vstack([E,E[ii]-E[jj]])
    rows=list(csv.DictReader((root/'analysis/conditional.csv').open()))
    skew=list(csv.DictReader((root/'analysis/skew.csv').open()))
    for prefix in ['spectral','active']:
        run=list(csv.DictReader((root/f'analysis/{prefix}_search.csv').open()))
        assert len(run)==len(rows)==len(skew)==300
        for i,row in enumerate(rows):
            assert all(row[k]==run[i][k]==skew[i][k] for k in ('cond','seed','alpha','rd'))
            old=float(row['gram_hi'])
            ub=old
            if float(run[i]['search'])<old:
                v=np.load(root/f'analysis/{prefix}_witness'/f'{i}.npz')
                idx=v['idx']
                w=(np.arange(20)<h[i])/h[i]
                ub=check(P[i],G[i],E[idx],w,spec[i,idx],v['H'],v['G0'],v['B'],v['t'],None if ref is None else ref[i])
                assert ub>=float(run[i]['search'])-2.e-6,(i,ub)
            row[prefix]=min(old,ub)
    for i,row in enumerate(rows):
        ub=min(row['spectral'],row['active'])
        row.update(verified=ub,gain=float(row['gram_hi'])-ub,skew=float(skew[i]['lower']),new_gap=ub-float(skew[i]['lower']))
        assert row['new_gap']>=-1.e-7
    for sub in [rows[i:i+75] for i in range(0,300,75)]+[rows]:
        print(sub[0]['cond'],len(sub),*[round(np.mean([float(r[k]) for r in sub])*100,6) for k in ['skew','gram_hi','spectral','active','verified','gain']],sum(r['gain']>.0001 for r in sub),round(max(r['gain'] for r in sub)*100,5))
    print('max gain',max(rows,key=lambda r:r['gain']))
    print('still above 10%',sum(r['verified']>.1 for r in rows))
    with (root/'analysis/spectral_verified.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader();w.writerows(rows)
if __name__=='__main__':main()

