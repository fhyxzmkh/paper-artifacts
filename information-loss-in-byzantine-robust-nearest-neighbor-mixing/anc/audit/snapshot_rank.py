"""Only reads historical NNM snapshots. No model or training imports."""
from pathlib import Path
import numpy as np,csv,json,itertools,hashlib
root=Path(__file__).resolve().parents[1]
manifest={a[66:]:a[:64] for a in (root/'analysis/manifest.sha256').read_text().splitlines()}
def exact_rank(A):
    # n=20 rows with 16 ones: every square minor has magnitude <= 4^20 by Hadamard.
    # exact integer fraction-free row operations with Python arbitrary-precision ints.
    from math import gcd
    a=np.asarray(A,dtype=int).tolist()
    r=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(r,len(a)) if a[i][j]),None)
        if pivot is None:continue
        a[r],a[pivot]=a[pivot],a[r]
        for i in range(r+1,len(a)):
            if not a[i][j]:continue
            c=a[r][j];b=a[i][j]
            row=[c*u-b*v for u,v in zip(a[i],a[r])]
            div=gcd(*row) or 1
            a[i]=[v//div for v in row]
        r+=1
    return r
def analyze():
    rows=[]
    for ds,cond,seed,alpha in itertools.product([10,100],['clean','structured','label'],[907,911,919,929,937],[.1,.5,1.]):
        path=root/'results'/str(ds)/f'{seed}-{alpha}-{cond}-nnm.json'
        assert hashlib.sha256(path.read_bytes()).hexdigest()==manifest[path.relative_to(root).as_posix()]
        r=json.loads(path.read_text())
        assert r['method']=='nnm' and len(r['nnm'])==5
        for t,B in zip([1,10,20,30,40],r['nnm']):
            B=np.asarray(B);W=B/16
            assert (B.sum(1)==16).all() and (B.diagonal()==1).all()
            w=(np.arange(20)<(20 if cond=='clean' else 16)).astype(int)
            rk=exact_rank(B)
            outside=exact_rank(np.vstack([B,w]))-rk
            assert (rk==np.linalg.matrix_rank(W))
            # At s=1/5 the residual matrix is (4I+B)/20.
            crit=exact_rank(B+4*np.eye(20,dtype=int))
            s=np.sqrt(.2)
            inv=np.linalg.inv(s*np.eye(20)+(1-s)*W)
            c=.5*np.max(np.abs(inv[:,None,:]-inv[None,:,:]).sum(-1))
            assert c<=1+1/s+1e-10
            rows.append(dict(dataset=ds,attack=cond,alpha=alpha,seed=seed,rd=t,rank=rk,outside=outside,critical_rank=crit,diameter_inverse=c))
    return rows
if __name__=='__main__':
    rows=analyze()
    with (root/'analysis'/'stability.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,rows[0]);w.writeheader();w.writerows(rows)
    for cond in ('all','clean','structured','label'):
        a=[z for z in rows if cond=='all' or z['attack']==cond]
        print(cond,len(a),np.percentile([r['rank'] for r in a],[0,50,100]),sum(r['outside'] for r in a),
              sum(r['critical_rank']<20 for r in a),np.percentile([r['diameter_inverse'] for r in a],[0,50,100]))
