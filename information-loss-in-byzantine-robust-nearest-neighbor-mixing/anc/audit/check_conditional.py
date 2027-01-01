"""Independent of the search algorithm. Check affine majorants and realize paired worlds."""
import os,sys,csv,json,hashlib,itertools
from pathlib import Path
root=Path(__file__).resolve().parents[1]
os.environ.setdefault('CIFAR_ROOT',str(root/'data'))
sys.path.insert(0,str(root/'src'))
import fashion as F
import numpy as np
from snapshot_rank import exact_rank
manifest={r[66:]:r[:64] for r in (root/'analysis/manifest.sha256').read_text().splitlines()}
def sv(A):return np.linalg.svd(A,compute_uv=False)
def nuc(A):return sv(A).sum()
checks=[]
intervals=list(csv.DictReader((root/'analysis/conditional.csv').open()))
cert=np.load(root/'analysis/conditional_witness.npz',allow_pickle=False)
def audit(x,h):
    i=len(checks)
    rec=intervals[i]
    assert (rec['cond'],int(rec['seed']),float(rec['alpha']),int(rec['rd']))==(cond,seed,alpha,[1,10,20,30,40][i%5])
    W=F.mix(x)
    Y=W@x
    H=(np.arange(20)<h)
    rank=exact_rank((W*16).astype(int))
    if exact_rank(np.vstack([16*W,H]).astype(int))==rank:
        assert float(rec['gram_hi'])==float(rec['gram_lo'])==0
        checks.append((0.,)*6)
        return None
    _,_,Q=np.linalg.svd(Y,full_matrices=False)
    Q=Q[:rank]
    m=x[H].mean(0); scale=np.linalg.norm(m);m=m/scale
    B=cert['B'+str(i)]
    D=cert['D'+str(i)]
    Z=(cert['z'+str(i)]@Q).reshape(m.size//196,196)
    # ||O-B||_F <= sqrt(sum (1+sigma_i(B))^2) for every spectral-ball O.
    off=Z.ravel()@m
    k=np.linalg.norm(1+sv(B))
    assert off>0
    action=B+Z*k/off
    ub=1-1/sv(action)[0]
    # Build two actual matrix targets with identical fixed observations.
    _,s,V=np.linalg.svd(Y.reshape(-1,196),full_matrices=True)
    r=(s>1e-10*s[0]).sum()
    assert r+10<=196
    orth=V[r:r+10]
    u,d,v=np.linalg.svd(D,full_matrices=False)
    left,right=0.,1.
    for _ in range(70):
        tau=(left+right)/2
        if np.linalg.norm(np.maximum(d,tau))>1:right=tau
        else:left=tau
    T=(u*np.sqrt(np.maximum(0,left*left-d*d)))@orth
    plus,minus=D+T,D-T
    lb=1-nuc(D)/((nuc(plus)+nuc(minus))/2)
    assert abs(nuc(plus)-nuc(minus))<1e-7
    assert abs(lb-float(rec['gram_lo']))<1e-7 and ub<=float(rec['gram_hi'])+1e-7
    assert ub>=lb-1e-7 and np.linalg.norm(Q@(D.ravel()-m))<1e-8
    stats=[abs(ub-float(rec['gram_hi'])),abs(lb-float(rec['gram_lo'])),0.,0.,0.,0.]
    for M in [plus,minus]:
        e=m-M.ravel()
        e/=np.linalg.norm(e)
        A=x-2*np.outer(x@e,e)
        assert np.array_equal(F.mix(A),W)
        errs=[np.linalg.norm(A@A.T-x@x.T)/np.linalg.norm(x@x.T),
              np.linalg.norm(W@A-Y)/np.linalg.norm(Y),
              np.linalg.norm(A[H].mean(0)/scale-M.ravel()),
              max(0.,nuc(M)-np.sum(action*M))]
        stats[2:]=np.maximum(stats[2:],errs)
    assert max(stats)<1e-6,stats
    checks.append(tuple(stats))
F.certificate=audit
data=F.load()
for cond in ['clean','label','flip','structured']:
 for seed,alpha in itertools.product([907,911,919,929,937],[.1,.5,1.]):
    key=f'results/fashion/{seed}-{alpha}-{cond}-nnm.json'
    raw=(root/key).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==manifest[key]
    old=json.loads(raw)
    assert old['code']==hashlib.sha256(Path(F.__file__).read_bytes()).hexdigest()
    trial=F.go(data,seed,alpha,cond,'nnm')
    assert trial['acc']==old['acc'] and trial['batch_id']==old['batch_id']
 print(cond,len(checks),np.max(checks,axis=0),flush=True)
assert len(checks)==len(intervals)==300
np.savetxt(root/'analysis/conditional_check.csv',checks,delimiter=',',comments='',
 header='upper_delta,lower_delta,gram_relative,mix_relative,mean_error,majorant_violation')

