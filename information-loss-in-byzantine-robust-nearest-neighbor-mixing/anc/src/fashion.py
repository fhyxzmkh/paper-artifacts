"""CPU Fashion-MNIST supplement, deterministic full float64. Standalone linear classifier."""
import os
os.environ['OMP_NUM_THREADS']=os.environ['MKL_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,sys,gzip,json,hashlib,time,itertools
from pathlib import Path
C=10
H=np.array([[1,1,1],[-1,1,-1],[1,-1,-1],[-1,-1,1]])/2
SUB=np.array(list(itertools.combinations(range(20),16)))
def load():
    p=Path(os.environ['CIFAR_ROOT'])/'fashion'
    def split(s):
        x=np.frombuffer(gzip.decompress((p/(s+'-images-idx3-ubyte.gz')).read_bytes()),np.uint8,offset=16)
        y=np.frombuffer(gzip.decompress((p/(s+'-labels-idx1-ubyte.gz')).read_bytes()),np.uint8,offset=8).astype(int)
        x=x.reshape(-1,14,2,14,2).mean((2,4)).reshape(-1,196)/255
        return (x-.286)/.353,y
    return *split('train'),*split('t10k')
def parts(y,a,s):
    for j in range(1000):
        rng=np.random.default_rng(s+10000*j)
        p=[[] for _ in range(20)]
        for label in range(10):
            ids=np.where(y==label)[0];rng.shuffle(ids)
            w=rng.dirichlet(np.full(20,a))
            for r,chunk in zip(p,np.split(ids,(w.cumsum()*len(ids)).astype(int)[:-1])):r.extend(chunk)
        if min(map(len,p))>=32:return p,s+10000*j
    raise ValueError()
def svd(x):return np.linalg.svd(x,full_matrices=False)
def polar(x):
    u,s,v=svd(x);return u@v
def nuc(x):return np.linalg.svd(x,compute_uv=False).sum()
def tm(x):return np.sort(x,axis=0)[4:-4].mean(0)
def rfa(x):
    g=x.mean(0)
    for i in range(6):g=np.average(x,axis=0,weights=1/np.maximum(1e-6,np.linalg.norm(x-g,axis=1)))
    return g
def mix(x):
    q=x@x.T;t=q.diagonal()
    ids=(t[:,None]+t[None,:]-2*q).argsort(1,kind='stable')[:,:16]
    W=np.zeros((20,20));W[np.arange(20)[:,None],ids]=1/16
    return W
def cert(x):
    u,s,v=svd(rfa(x).reshape(C,-1))
    X=x.reshape(20,C,-1)
    l,_,r=svd(tm((u.T@X)@v.T))
    l,r=u@l,r@v
    z=np.sort(((l.T@X)*r).sum(2),axis=0)
    t=z[4:-4].mean(0)
    tau=(np.clip(z,z[4],z[-5]).std(0)+1e-8)/np.sqrt(3)+1e-7
    return (l*(np.sign(t)*np.clip(abs(t)/tau-1,0,1)))@r
def agg(x,m,perm,gen):
    if m=='rfa_dz':return cert(x)
    if m=='nnm_cert':return cert(mix(x)@x)
    if m=='nnm':g=tm(mix(x)@x)
    elif m=='tm_polar':g=tm(x)
    elif m=='nnm_rfa':g=rfa(mix(x)@x)
    elif m=='brfa_polar':g=rfa(x[perm].reshape(10,2,-1).mean(1))
    elif m=='arc_nnm':
        t=np.linalg.norm(x,axis=1);y=x*np.minimum(1,np.sort(t)[13]/np.maximum(t,1e-20))[:,None]
        g=tm(mix(y)@y)
    elif m=='annm':
        v,u=np.linalg.eigh(x@x.T)
        y=(u*np.sqrt(np.maximum(v,0)))@gen.standard_normal((20,64))/8
        g=tm(mix(y)@x)
    elif m=='tq':
        c=np.median(x,0);var=(np.median(abs(x-c),0)**2).sum();g=c
        for i in range(10):
            z=x-g
            g=g+z[(z*z).sum(1)<=4*(var+((g-c)**2).sum())].sum(0)/20
    elif m=='prodigy':
        q=x@x.T;t=q.diagonal()
        D=np.maximum(0,t[:,None]+t[None,:]-2*q)**.5;np.fill_diagonal(D,np.inf)
        idx=D.argsort(1)
        near=np.eye(20);near[np.arange(20)[:,None],idx[:,:3]]=1;near/=4
        z=((near@q)*near).sum(1)
        score=np.sqrt(np.maximum(near@t-z,0)/np.maximum(1e-24,z))/np.sort(D,axis=1)[:,3:15].sum(1)
        score[score<=np.sort(score)[3]]=0
        g=np.average(x,axis=0,weights=score)
    elif m=='smea':
        q=x@x.T
        A=q[SUB[:,:,None],SUB[:,None,:]]
        a=A.mean(1)
        A+=a.mean(1)[:,None,None]-a[:,None,:]-a[:,:,None]
        ix=np.linalg.eigvalsh(A)[:,-1].argmin()
        g=x[SUB[ix]].mean(0)
    else:raise ValueError(m)
    return polar(g.reshape(C,-1))
def structure(x):
    m=x[:16].mean(0);r=np.median(np.linalg.norm(x[:16]-m,axis=1))
    u,s,v=svd(m.reshape(C,-1))
    t=-u[:,1:]@v[1:];t-=t.mean(0)
    t=t.ravel()/np.linalg.norm(t)
    z=x[16:19]-m;z-=(z@t)[:,None]*t
    q=np.linalg.qr(z.T)[0].T
    dirs=.5*t+H@q
    assert abs(dirs@dirs.T-np.eye(4)).max()<1e-8
    return np.vstack([x[:16],m+r*dirs])
def certificate(x,h):
    W=mix(x);Y=W@x
    weights=np.zeros(20);weights[:h]=1/h
    mu=weights@x
    _,s,v=svd(Y)
    v=v[s>s.max()*1e-10]
    c=(mu@v.T)@v
    delta=mu-c
    if np.linalg.norm(delta)<1e-9*np.linalg.norm(mu):return [len(v),0.,0.,0.]
    e=delta/np.linalg.norm(delta)
    other=x-2*(x@e)[:,None]*e
    assert np.linalg.norm(other@other.T-x@x.T)<1e-8*max(1,np.linalg.norm(x)**2)
    assert np.linalg.norm(W@other-Y)<1e-6*max(1,np.linalg.norm(Y))
    same=np.array_equal(mix(other),W)
    scale=nuc(mu.reshape(C,-1))+nuc((2*c-mu).reshape(C,-1))
    return [len(v),float(np.linalg.norm(delta)/np.linalg.norm(mu)),float(1-2*nuc(c.reshape(C,-1))/scale),int(not same)]
def go(data,s,a,cond,m):
    x,y,te,ty=data;p,ss=parts(y,a,s)
    rr=np.random.default_rng(s)
    idx=np.stack([rr.choice(g,(40,2,32)) for g in p],axis=2)
    truth=y[idx].copy()
    if cond=='label':truth[:,:,16:]=9-truth[:,:,16:]
    target=np.eye(10)[truth]
    w=rr.normal(0,.005,(10,196));mom=np.zeros((20,10,196))
    trace=[];gen=np.random.default_rng(177*s+49)
    for i in range(40):
        local=np.broadcast_to(w,mom.shape).copy()
        for j in range(2):
            b=x[idx[i,j]]
            l=b@local.transpose(0,2,1)
            z=np.exp(l-l.max(2,keepdims=True));z/=z.sum(2,keepdims=True)
            local-=.02*(z-target[i,j]).transpose(0,2,1)@b/32
        mom=.9*mom+.1*(local-w)
        X=mom.reshape(20,-1)
        if cond=='structured':X=structure(X)
        if cond=='flip':X=X.copy();X[16:]*=-1
        if i in [0,9,19,29,39]:trace.append(certificate(X,20 if cond=='clean' else 16))
        w=.999*w+.05*agg(X,m,rr.permutation(20),gen)
    return dict(seed=s,alpha=a,cond=cond,method=m,acc=float(((te@w.T).argmax(1)==ty).mean()*100),
                trace=trace,sizes=list(map(len,p)),split_seed=ss,batch_id=hashlib.sha256(idx.tobytes()).hexdigest(),rounds=40)
if __name__=='__main__':
    data=load()
    root=Path('../results/fashion');root.mkdir(exist_ok=True)
    methods=['rfa_dz','nnm','brfa_polar','nnm_rfa','tm_polar','arc_nnm','tq','annm','prodigy','nnm_cert','smea']
    for s,a,c,m in itertools.product([907,911,919,929,937],[.1,.5,1.],['structured','clean','label','flip'],methods):
        dst=root/f'{s}-{a}-{c}-{m}.json'
        if dst.exists():continue
        r=go(data,s,a,c,m)
        r.update(code=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        dst.write_text(json.dumps(r,allow_nan=False))
        print(time.strftime('%T'),s,a,c,m,r['acc'],flush=True)
