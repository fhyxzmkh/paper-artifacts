"""Stronger oracle with all individual and difference left Grams. Verify skew perturbations."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from pathlib import Path
import numpy as np,csv
root=Path(__file__).resolve().parents[1]
def nuc(X):return np.linalg.svd(X,compute_uv=False).sum()
def trial(x,W,h,rank):
    w=(np.arange(20)<h)/h
    # Lossless restriction to the softmax contrast subspace up to centering roundoff.
    T=np.linalg.qr(np.eye(10)[:,:9]-np.eye(10)[:,9:])[0]
    X=(T.T@x.reshape(20,10,196)).reshape(180,196)
    assert np.linalg.norm(X)**2>0 and np.linalg.norm(x.reshape(20,10,196)-T@X.reshape(20,9,196))<1e-10
    H,s,V=np.linalg.svd(X,full_matrices=False)
    if min(s)<1e-9*max(s):return None
    U=np.linalg.svd(W)[2][:rank]
    z=w-U.T@(U@w)
    z/=np.linalg.norm(z)
    O=np.kron(U,np.eye(9))
    M=np.kron(w,np.eye(9))
    Y=O@X
    A,f,R=np.linalg.svd(Y,full_matrices=False)
    P=A/f
    B=M@X@R.T
    u,s0,v=np.linalg.svd(B,full_matrices=False)
    J=(u@v@P.T).reshape(9,rank,9)
    J=J.transpose(1,0,2)
    L=-(J-J.transpose(0,2,1))/2
    dir1=np.einsum('ia,ijk->jak',U,L).reshape(9,180)
    Z=np.kron(z[:,None],np.eye(9))@dir1
    Z+=Z.T.copy()
    scale=-.92/np.linalg.eigvalsh((H/s).T@Z@(H/s))[0]
    Z*=scale
    alt=M@Z@O.T@P
    mult=1.
    while mult>1e-10 and nuc(B+mult*alt)>=nuc(B):mult*=.5
    if mult<=1e-10:return None
    Z*=mult
    # Complete on the orthogonal complement with a factor of the Schur complement.
    K=X@X.T+Z
    projected=K@O.T@P
    Qperp=np.linalg.svd(U,full_matrices=True)[2][rank:]
    null=np.kron(Qperp.T,np.eye(9))
    D=null.T@(K-projected@projected.T)@null
    q,V0=np.linalg.eigh(D)
    if q.min()<-1e-10:return None
    Vperp=np.linalg.qr(R.T,mode='complete')[0][:,len(R):len(R)+len(q)]
    base=projected@R
    noise=(null@V0*np.sqrt(np.maximum(q,0)))@Vperp.T
    def left(A):
        a=A.reshape(20,9,196)
        ii,jj=np.triu_indices(20,1)
        b=np.vstack((a,a[ii]-a[jj]))
        return b@b.transpose(0,2,1)
    err=max(np.linalg.norm(left(B1)-left(X))/np.linalg.norm(left(X)) for B1 in [base+noise,base-noise])
    E=np.kron(W,np.eye(9))
    mix=max(np.linalg.norm(E@(B1-X))/np.linalg.norm(E@X) for B1 in [base+noise,base-noise])
    assert max(err,mix)<1e-7,(err,mix)
    return 1-nuc(M@base)/nuc(M@X),err,mix
def main():
    X=np.load(root/'analysis/spectral_reference.npy',mmap_mode='r')
    data=np.load(root/'analysis/spectral_inputs.npz')
    W,h=data['W'],data['h']
    rows=list(csv.DictReader((root/'analysis/conditional.csv').open()))
    for i,r in enumerate(rows):
        v=trial(X[i],W[i],h[i],int(r['rank'])) if float(r['gram_hi'])>0 else None
        lo,err,mix=v if v is not None else (float(r['orbit']),0.,0.)
        r.update(tried=int(v is not None),lower=max(float(r['orbit']),lo),left_error=err,mix_error=mix)
    with (root/'analysis/skew.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys())
        w.writeheader();w.writerows(rows)
    gains=[x['lower']-float(x['orbit']) for x in rows]
    print('verified',sum(x['tried'] for x in rows),'max gain',max(gains),'mean',np.mean(gains),'worst numerical error',max(max(x['left_error'],x['mix_error']) for x in rows))
if __name__=='__main__':main()
