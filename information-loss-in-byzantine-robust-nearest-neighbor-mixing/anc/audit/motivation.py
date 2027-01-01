"""Recheck paired adapters, then test fixed-graph witnesses. No training."""
from pathlib import Path
import csv, json, hashlib, itertools
import numpy as np
from snapshot_rank import exact_rank
root=Path(__file__).resolve().parents[1]
manifest={a[66:]:a[:64] for a in (root/'analysis/manifest.sha256').read_text().splitlines()}
def gram(B):
    # i selects j, j omits i => threshold distance at i is larger.
    n=len(B)
    edge=(B>B.T)
    rank=np.zeros(n,dtype=int)
    for _ in range(n):
        new=np.max(np.where(edge,rank[None,:]+1,0),axis=1)
        if np.array_equal(new,rank):break
        rank=new
    else:raise ValueError('cycle')
    u=(rank+1)/(rank.max()+2)
    sim=np.where(B+B.T==2,1.,np.where(B+B.T==0,-1.,1-u[:,None]-u[None,:]))
    np.fill_diagonal(sim,0.)
    return np.eye(n)+sim/(2*np.linalg.norm(sim,2))
def cutoff(G,B):
    d=np.sqrt(np.maximum(2-2*G,0))
    return np.min(np.where(B==0,d,np.inf).min(1)-np.where(B==1,d,-np.inf).max(1))
def check(B,g):
    n=len(B)
    assert (B.sum(1)==16).all() and (B.diagonal()==1).all()
    w=(np.arange(n)<g).astype(int)
    r=exact_rank(B)
    missing=exact_rank(np.vstack([B,w]))>r
    G=gram(B)
    margin=cutoff(G,B)
    assert margin>1e-7 and np.linalg.eigvalsh(G).min()>.49
    v=w/g
    U=np.linalg.svd(B)[2][r:].T
    z=U@(U.T@v)
    assert (np.linalg.norm(z)>1e-9)==missing
    if not missing:return r,0,margin,0,0,0
    z/=2*abs(z).max()
    a=1-z*z
    C=np.eye(g)-np.ones((g,g))/g
    weights=(a[:g]-a[:g].sum()/(g*(g-1)))/(1-2/g)
    assert weights.min()>0
    Q=np.diag(np.sqrt(a))
    Q[:g,:g]=C@np.diag(np.sqrt(weights))
    t=1/(2*np.sqrt(n))
    F=np.column_stack([z,Q])
    L=np.linalg.cholesky(G-t*t*F@F.T)
    assert np.max(abs(np.linalg.norm(F,axis=1)-1))<1e-10
    assert np.linalg.norm(v@Q)<1e-10 and v@z>0
    A=np.column_stack([L,t*F])
    D=A.copy()
    D[:,n]*=-1
    gap=np.max(abs(B@(A-D)/16))
    assert gap<1e-10 and np.max(abs(A@A.T-G))<1e-10
    assert np.max(abs(D@D.T-G))<1e-10 and cutoff(A@A.T,B)>0
    # Explicit matrix lift for P=3 using q_i tensor I_P.
    P=3
    def lift(Y):
        x=np.zeros((n,1+P,n+(n+1)*P))
        x[:,0,:n]=Y[:,:n]
        x[:,1:,n:]=np.kron(Y[:,None,n:],np.eye(P)/np.sqrt(P))
        return x
    X,Y=lift(A),lift(D)
    assert np.max(abs(B@(X-Y).reshape(n,-1)/16))<1e-10
    sv=np.linalg.svd(np.concatenate([X,Y]),compute_uv=False)
    assert sv.min()>0 and np.max(abs(sv-sv[0]))<1e-10
    M=np.mean(X[:g],axis=0)
    common=np.linalg.norm(v@L)
    assert abs(np.linalg.svd(M,compute_uv=False).sum()-common-t*(v@z)*np.sqrt(P))<1e-10
    return r,1,margin,gap,t*(v@z),common
def save(name,rows):
    with (root/'analysis'/name).open('w',newline='') as out:
        w=csv.DictWriter(out,fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
def main():
    graphs=[];pairs=[];files=[]
    for ds,cond,seed,alpha in itertools.product([10,100],['clean','label','structured'],[907,911,919,929,937],[.1,.5,1.]):
        def get(m):
            key=f'results/{ds}/{seed}-{alpha}-{cond}-{m}.json'
            raw=(root/key).read_bytes()
            assert manifest[key]==hashlib.sha256(raw).hexdigest()
            files.append(key)
            x=json.loads(raw)
            assert x['method']==m and x['rounds']==40 and x['actual_bad']==(0 if cond=='clean' else 4)
            return x
        fields=dict(dataset=ds,condition=cond,alpha=alpha,seed=seed)
        for m in ['cm_ns','rfa_ns','ctm']:
            if m=='ctm': y=get('nnm')
            else:
                x,y=get(m),get('nnm_'+m)
                assert all(x[k]==y[k] for k in ['batch_id','split_seed','sizes','hist','actual_bad'])
                pairs.append(dict(**fields,backend=m,raw=x['acc'],mixed=y['acc'],diff=y['acc']-x['acc']))
            assert len(y['nnm'])==5
            for rd,B in zip([1,10,20,30,40],y['nnm']):
                r,o,margin,gap,signal,base=check(np.array(B,dtype=int),20-y['actual_bad'])
                graphs.append(dict(**fields,backend=m,rd=rd,rank=r,outside=o,synthetic_gap=margin,mixing_error=gap,signal=signal,common=base))
    save('motivation_pairs.csv',pairs)
    save('motivation_graphs.csv',graphs)
    assert len(set(files))==450
    (root/'analysis/motivation.sha256').write_text(''.join(manifest[k]+'  '+k+'\n' for k in sorted(files)))
    for m in ['cm_ns','rfa_ns','ctm']:
        ss=[x for x in graphs if x['backend']==m]
        print(m,len(ss),sum(x['rank']<20 for x in ss),[sum(x['outside'] for x in ss if x['condition']==c) for c in ['clean','label','structured']])
    print('min synthetic margin',min(x['synthetic_gap'] for x in graphs),'max mixing discrepancy',max(x['mixing_error'] for x in graphs))
    for d,c,m in itertools.product([10,100],['clean','label','structured'],['cm_ns','rfa_ns']):
        ss=[x for x in pairs if x['dataset']==d and x['condition']==c and x['backend']==m]
        print(d,c,m,*[round(np.mean([x[k] for x in ss]),3) for k in ['raw','mixed','diff']],sum(x['diff']>0 for x in ss))
if __name__=='__main__':main()
