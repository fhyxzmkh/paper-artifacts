"""Replay unmodified historical reports once. No raw arrays are written to disk."""
from pathlib import Path
import os,sys,hashlib,json,itertools
root=Path(__file__).resolve().parents[1]
os.environ.setdefault('CIFAR_ROOT',str(root/'data'))
sys.path.insert(0,str(root/'src'))
import fashion as F
import numpy as np
from snapshot_rank import exact_rank
manifest={r[66:]:r[:64] for r in (root/'analysis/manifest.sha256').read_text().splitlines()}
# The cached subspace basis and projection are sufficient statistics from (W,WX,G,H).
def project(x,h):
    W=F.mix(x)
    Y=W@x
    G=x@x.T
    w=(np.arange(20)<h)/h
    denom=np.sqrt(w@G@w)
    rk=exact_rank((16*W).astype(int))
    outside=exact_rank(np.vstack([16*W,w>0]).astype(int))>rk
    u,s,v=np.linalg.svd(Y,full_matrices=False)
    assert s[rk-1]>1e-12*s[0] and (rk==20 or s[rk]<1e-12*s[0])
    # Frobenius projection using Gram data, excluding all spectra.
    Q=v[:rk]
    c=((u[:,:rk].T@(W@G@w))/s[:rk])/denom
    M=w@x/denom
    assert np.linalg.norm(c-Q@M)<1e-7
    r=np.linalg.norm(M-(Q@M)@Q)
    assert abs(1-c@c-r*r)<1e-7
    if not outside:assert r<1e-8
    d=Y.reshape(200,196)
    sv=np.linalg.svd(d,compute_uv=False)
    assert (sv>sv.max()*1e-10).sum()<=176
    # Known projections of all clients via G and Y. Validate against direct projection.
    proj=((G@W.T@u[:,:rk])/s[:rk])@Q/denom
    assert np.linalg.norm(proj-(x@Q.T)@Q/denom)<1e-7
    pairs=np.triu_indices(20,1)
    spec=np.linalg.svd(np.concatenate([x,x[pairs[0]]-x[pairs[1]]]).reshape(-1,10,196),compute_uv=False)/denom
    return proj,G/(denom**2),spec,W,h,x/denom
F.certificate=project
data=F.load()
obs=[]
for cond in ['clean','label','flip','structured']:
 for s,alpha in itertools.product([907,911,919,929,937],[.1,.5,1.]):
    key=f'results/fashion/{s}-{alpha}-{cond}-nnm.json'
    raw=(root/key).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==manifest[key]
    base=json.loads(raw)
    assert base['code']==hashlib.sha256(Path(F.__file__).read_bytes()).hexdigest()
    trial=F.go(data,s,alpha,cond,'nnm')
    assert all(trial[k]==base[k] for k in ('acc','batch_id','split_seed','sizes'))
    obs.extend(trial['trace'])
 print(cond,len(obs),flush=True)
proj,G,spec,W,h,X=map(np.asarray,zip(*obs))
np.savez(root/'analysis/spectral_inputs.npz',P=proj,G=G,spec=spec,W=W,h=h)
# Separate offline witness construction, never used by the upper bound.
np.save(root/'analysis/spectral_reference.npy',X)

