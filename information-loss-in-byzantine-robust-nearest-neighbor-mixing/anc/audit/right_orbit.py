"""Replay historical paths with a right-orthogonal diagnostic, no optimizer change."""
from pathlib import Path
import os,sys,csv,json,hashlib,itertools
root=Path(__file__).resolve().parents[1]
os.environ.setdefault('CIFAR_ROOT',str(root/'data'))
sys.path.insert(0,str(root/'src'))
import fashion as F
import numpy as np
from snapshot_rank import exact_rank
manifest={r[66:]:r[:64] for r in (root/'analysis/manifest.sha256').read_text().splitlines()}
old=F.certificate
pairs=np.triu_indices(20,1)
def nuc(a):return np.linalg.svd(a,compute_uv=False).sum()
def audit(x,h):
    orig=old(x,h)
    W=F.mix(x)
    Y=(W@x).reshape(200,-1)
    X=x.reshape(20,10,-1)
    M=X[:h].mean(axis=0)
    u,s,v=np.linalg.svd(Y,full_matrices=False)
    mask=s>s[0]*1e-10
    V=v[mask]
    common=(M@V.T)@V
    def reflect(A):return 2*((A@V.T)@V)-A
    U=reflect(X)
    x2=U.reshape(x.shape)
    rel=lambda a,b:float(np.linalg.norm(a-b)/np.linalg.norm(a))
    gram=rel(x@x.T,x2@x2.T)
    yerr=rel(W@x,W@x2)
    assert np.array_equal(W,F.mix(x2))
    def spectra(Z):
        return np.linalg.svd(np.concatenate((Z,Z[pairs[0]]-Z[pairs[1]])),compute_uv=False)
    se=rel(spectra(X),spectra(U))
    loss=1-nuc(common)/nuc(M)
    lo,hi=[1-nuc((M@v[s>s[0]*tol].T)@v[s>s[0]*tol])/nuc(M) for tol in [1e-8,1e-12]]
    assert max(gram,se,yerr,abs(loss-lo),abs(loss-hi))<1e-8
    # An action supported on span(Y) attains the pair bound.
    a,b,c=np.linalg.svd(common,full_matrices=False)
    act=(a@c@V.T)@V
    reward=max(abs(np.sum(act*Z)/nuc(M)-(1-loss)) for Z in [M,U[:h].mean(0)])
    assert reward<1e-9
    rk=exact_rank((W*16).astype(int))
    out=exact_rank(np.vstack([16*W,np.arange(20)<h]).astype(int))>rk
    if not out:assert abs(loss)<1e-9
    # This comparison only uses the current reports, not future trajectories.
    def regret(B):
        b=B.reshape(M.shape)
        U0,s0,V0=np.linalg.svd(b,full_matrices=False)
        keep=s0>s0[0]*1e-10
        return 1-np.sum((U0[:,keep]@V0[keep])*M)/nuc(M)
    rowscores={}
    for key,inputs in [('raw',x),('mixed',W@x)]:
        rowscores[key+'_ctm']=regret(F.tm(inputs))
        rowscores[key+'_rfa']=regret(F.rfa(inputs))
        rowscores[key+'_mean']=regret(inputs.mean(axis=0))
    history.append(dict(**rowscores,rank=rk,outside=int(out),rowdim=int(mask.sum()),residual=rel(M,common),
             loss=loss,gramerr=gram,spectrumerr=se,mixerr=yerr,rewarderr=reward,
             threshold_diff=max(abs(loss-lo),abs(loss-hi))))
    return orig
F.certificate=audit
data=F.load()
rows=[]
for cond in ['clean','label','flip','structured']:
 for s,alpha in itertools.product([907,911,919,929,937],[.1,.5,1.]):
    path=f'results/fashion/{s}-{alpha}-{cond}-nnm.json'
    raw=(root/path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==manifest[path]
    expected=json.loads(raw)
    assert expected['code']==hashlib.sha256(Path(F.__file__).read_bytes()).hexdigest()
    history=[]
    actual=F.go(data,s,alpha,cond,'nnm')
    assert all(expected[k]==actual[k] for k in ['batch_id','sizes','split_seed','acc','rounds']),path
    diff=np.max(abs(np.asarray(actual['trace'])-expected['trace']))
    assert diff<1e-7,(path,diff)
    for rd,r in zip([1,10,20,30,40],history):
        rows.append(dict(cond=cond,seed=s,alpha=alpha,rd=rd,old_delta=diff,**r))
 chunk=rows[-75:]
 print('mean regrets (%)',[(key,round(np.mean([row[key] for row in chunk])*100,4)) for key in chunk[0] if key.startswith(('raw_','mixed_'))])
 l=np.array([r['loss'] for r in chunk])
 print(cond,'outside',sum(r['outside'] for r in chunk),'positive',sum(l>1e-8),'pct mean/median/max',100*l.mean(),100*np.median(l),100*l.max(),flush=True)
assert len(rows)==300
for k in ['old_delta','gramerr','spectrumerr','mixerr','rewarderr','threshold_diff']:
 print(k,max(x[k] for x in rows))
with (root/'analysis/right_orbit.csv').open('w',newline='') as file:
    writer=csv.DictWriter(file,fieldnames=rows[0].keys())
    writer.writeheader()
    writer.writerows(rows)
