"""Exact graph-level diagnostics for one extra global average. No training."""
import csv, json, hashlib
from pathlib import Path
from statistics import mean,median
from collections import Counter
from snapshot_rank import exact_rank
import numpy as np
root=Path(__file__).resolve().parents[1]
def table(f):
    with (root/'analysis'/f).open(encoding='utf-8-sig') as fp:
        return list(csv.DictReader(fp))
manifest={s[66:]:s[:64] for s in (root/'analysis/manifest.sha256').read_text().splitlines()}
out=[]
for d in table('motivation_graphs.csv'):
    m={'ctm':'nnm','cm_ns':'nnm_cm_ns','rfa_ns':'nnm_rfa_ns'}[d['backend']]
    f="results/{dataset}/{seed}-{alpha}-{condition}-".format(**d)+m+'.json'
    raw=(root/f).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==manifest[f]
    run=json.loads(raw)
    B=np.array(run['nnm'][[1,10,20,30,40].index(int(d['rd']))])
    assert B.shape==(20,20) and np.isin(B,[0,1]).all() and (B.sum(axis=1)==16).all()
    w=(np.arange(20)<20-run['actual_bad']).astype(int)
    A=np.vstack([B,np.ones(20,dtype=int)])
    rank=exact_rank(B)
    before=exact_rank(np.vstack([B,w]))-rank
    after=exact_rank(np.vstack([A,w]))-exact_rank(A)
    assert (rank,before)==(int(d['rank']),int(d['outside'])) and after<=before
    assert exact_rank(A)==rank+1
    for obs,expected in [(B,before),(A,after)]:
        residual=np.linalg.norm(w-obs.T@np.linalg.lstsq(obs.T,w,rcond=1e-10)[0])
        assert residual<1e-9 if not expected else residual>1e-6
    out.append({k:d[k] for k in ['dataset','condition','seed','alpha','backend','rd']}|
        dict(before=before,after=after,deficit=20-rank))
assert len(out)==1350
with (root/'analysis/extra_mean.csv').open('w',newline='') as fp:
    writer=csv.DictWriter(fp,fieldnames=out[0])
    writer.writeheader()
    writer.writerows(out)
print("condition N before after restored median-nullity")
for col in ['condition','alpha','backend','dataset']:
    for v in sorted(set(d[col] for d in out)):
        t=[d for d in out if d[col]==v]
        print(col,v,len(t),sum(d['before'] for d in t),sum(d['after'] for d in t),sum(d['before']-d['after'] for d in t),median(d['deficit'] for d in t))
print(Counter(d['deficit'] for d in out))
ss=table('spectral_verified.csv')
print("spectral: n, mean Gram lower %, >0.01pp, >1pp")
for v in sorted(set(d['cond'] for d in ss)):
    t=[d for d in ss if d['cond']==v]
    delta=[float(d['gram_lo'])-float(d['verified']) for d in t]
    print(v,len(t),mean(float(d['gram_lo']) for d in t)*100,sum(x>.0001 for x in delta),sum(x>.01 for x in delta))
print("NNM minus raw in percentage points")
for ds in ['10','100']:
    for method in ['cm_ns','rfa_ns']:
        print(ds,method,[(c,round(mean(float(d['diff']) for d in table('motivation_pairs.csv') if d['dataset']==ds and d['backend']==method and d['condition']==c),3)) for c in ('clean','label','structured')])

