import os
os.environ['OPENBLAS_NUM_THREADS']=os.environ['MKL_NUM_THREADS']='1'
import numpy as np,csv
from pathlib import Path
from conditional import prox,root
from scipy.optimize import isotonic_regression
def sv(A):return np.linalg.svd(A,compute_uv=False)
def nuc(A):return sv(A).sum()
def support_residual(A,spec):
    A=A.reshape(-1,10,196)
    q,U=np.linalg.eigh(A@A.transpose(0,2,1))
    s=np.sqrt(np.maximum(q[:,::-1],0))
    U=U[:,:,::-1]
    w=np.zeros_like(s)
    for j in np.where(np.max(np.cumsum(s-spec,axis=1),axis=1)>1e-10)[0]:
        w[j]=np.maximum(isotonic_regression(s[j]-spec[j],increasing=False).x,0)
    return (((U*(w/np.maximum(s,1e-10))[:,None,:])@U.transpose(0,2,1))@A).reshape(len(A),-1),w
def setup(i):
    w=(np.arange(20)<h[i])/h[i]
    X=P[i]
    rank=int(rows[i]['rank'])
    S=np.linalg.svd(X,full_matrices=False)[2][:rank]
    J=G[i]-X@X.T
    eig,v=np.linalg.eigh(J)
    L=v[:,-(20-rank):]*np.sqrt(np.maximum(eig[-(20-rank):],0))
    a=w@L
    C=w@X
    return X,S,L,a,C
def init():
    global P,G,spec,W,h,rows,gram,E
    data=np.load(root/'analysis/spectral_inputs.npz')
    P,G,spec,W,h=[data[k] for k in ['P','G','spec','W','h']]
    rows=list(csv.DictReader((root/'analysis/conditional.csv').open()))
    gram=np.load(root/'analysis/conditional_witness.npz')
    I=np.eye(20)
    ii,jj=np.triu_indices(20,1)
    E=np.vstack([I,I[ii]-I[jj]])
def candidates(i):
    X,S,L,a,C=setup(i)
    r=np.linalg.norm(a)
    D=gram['D'+str(i)].ravel()
    R=np.outer(a,(D-C)/r**2)
    width=np.linalg.norm(E@L,axis=1)
    y=E@(X+L@R)
    res,w=support_residual(y,spec[i])
    score=np.linalg.norm(w,axis=1)/np.maximum(width,1e-10)
    return score,R

def run(i,N=250,top=16,step=.08,verbose=False):
    score,R=candidates(i)
    X,S,L,a,C=setup(i)
    r=np.linalg.norm(a)
    compat=np.abs((E@L)@a)/(np.maximum(np.linalg.norm(E@L,axis=1),1e-10)*r)
    idx=np.argsort(-score*compat)[:top]
    b=np.linalg.norm(E[idx]@L,axis=1)
    idx=idx[b>1e-8]
    b=b[b>1e-8]
    T=E[idx]@X
    F=np.vstack([a/r,(E[idx]@L)/b[:,None]])
    n=len(F)
    T0=np.vstack((F,np.eye(len(a))))
    proj=T0@np.linalg.pinv(T0,rcond=1e-8)
    off=np.vstack([C/r,T/b[:,None]])
    z=T0@R
    z=z-(z@S.T)@S
    lam=r*step
    best=t=1-float(rows[i]['gram_hi'])
    bundle=None
    for k in range(N):
        if k in (18,40,70,105):
            width=np.linalg.norm(E@L,axis=1)
            _,g=support_residual(E@(X+L@U[n:]),spec[i])
            violation=np.linalg.norm(g,axis=1)/np.maximum(width,1e-9)
            violation[width<1e-8]=0
            violation[idx]=0
            ix=np.argsort(-violation)[:5]
            ix=ix[violation[ix]>1e-5][:len(idx)]
            if len(ix):
                sel=np.argsort(np.linalg.norm(dual[1:],axis=1))[:len(ix)]
                idx[sel]=ix
                b[sel]=width[ix]
                T[sel]=E[ix]@X
                F[sel+1]=(E[ix]@L)/b[sel,None]
                T0[:n]=F
                proj=T0@np.linalg.pinv(T0)
                z[sel+1]=F[sel+1]@U[n:]
        d=(r*z[0]+C).reshape(10,-1)
        D,B,K=prox(d,lam,t)
        G0=(d-D)/lam
        # spectrum corrections in normalized coordinates
        res,sig=support_residual(T+b[:,None]*z[1:n],spec[i,idx])
        dual=np.vstack([r*G0.reshape(1,-1),res*(r*r/lam/b[:,None])])
        U=z.copy()
        U[:n]-=lam/r**2*dual
        eig,v=np.linalg.eigh(z[n:]@z[n:].T)
        U[n:]=((v/np.sqrt(np.maximum(1,eig)))@v.T)@z[n:]
        y=proj@(2*U-z)
        y-=(y@S.T)@S
        z+=1.65*(y-U)
        if k%5==4 or k==N-1:
            grad=F.T@dual
            grad-=(grad@S.T)@S
            H=dual[1:]/b[:,None]
            cost=(spec[i,idx]*sig*(r*r/lam/b[:,None]**2)).sum()
            surplus=(G0.ravel()@C)-t*K+(H*T).sum()-cost-nuc(grad)
            val=t+min(surplus,surplus/np.sqrt(10))
            if val>best:
                bundle=(idx.copy(),G0.copy(),B.copy(),float(t),H.copy())
                best=val
            if verbose and (k%50==49 or k==N-1):
                print(k,round(t,4),round(best,5),round(surplus,4),round(nuc(grad),5))
            t=best
    return 1-best,bundle

def worker(i):
    upper=float(rows[i]['gram_hi'])
    bundle=None
    if upper>.02:
        upper,bundle=run(i,240,22,.055)
    if bundle is not None:
        idx,G0,B,t,H=bundle
        np.savez_compressed(root/'analysis/active_witness'/f'{i}.npz',idx=idx,G0=G0,B=B,t=t,H=H)
    return upper
def main():
    import concurrent.futures
    init()
    (root/'analysis/active_witness').mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for j,new in enumerate(pool.map(worker,range(len(rows)))):
            rows[j]['search']=new
            if j%25==24:
                print(j+1,np.mean([float(a['gram_hi'])-a['search'] for a in rows[:j+1]]),flush=True)
    with (root/'analysis/active_search.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
if __name__=='__main__':main()

