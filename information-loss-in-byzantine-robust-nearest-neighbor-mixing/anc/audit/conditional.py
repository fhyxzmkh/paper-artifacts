"""Primal and dual bounds for the conditional Gram-only polar game."""
import os
os.environ['OPENBLAS_NUM_THREADS']=os.environ['MKL_NUM_THREADS']='1'
from pathlib import Path
import csv,numpy as np
root=Path(__file__).resolve().parents[1]
def water(d,r2):
    # Fill from the smallest singular value up with unused squared mass.
    tiny=np.cumsum((d[::-1]**2))
    tau=np.sqrt(np.min((tiny+max(0,r2))/np.arange(1,len(d)+1)))
    return np.maximum(d,tau)
def ratio(D,budget):
    d=np.linalg.svd(D,compute_uv=False)
    return d.sum()/water(d,budget).sum()
def prox(z,lam,t):
    # prox of lam*(nuclear - t*water_value). q_i=max(tau,d_i).
    u,a,v=np.linalg.svd(z,full_matrices=False)
    tail=np.maximum(a-lam*(1-t),0)
    lo,hi=0.,1/np.sqrt(len(a))
    for _ in range(42):
        tau=(lo+hi)*.5
        q=np.maximum(tau,tail*(tau/(tau+lam*t)))
        if q@q>1:hi=tau
        else:lo=tau
    tau=(lo+hi)*.5
    d=np.where(a>lam+tau,tail*(tau/(tau+lam*t)),np.maximum(0,a-lam))
    # B = -U diag((d/tau-1)+) V^T, K chosen for unit Frobenius radius.
    b=np.maximum(d/tau-1,0.)
    K=.5*(1/tau + tau*((1+b)@(1+b)))
    return (u*d)@v,(u*(-b))@v,K
def solve(Q,c,p=10,limit=1500,tol=2e-6,witness=None):
    # Q has orthonormal rows in the flattened report space, C=Q^T c.
    C=(c@Q).reshape(p,-1)
    r=np.sqrt(max(0,1-c@c))
    def project(D):return ((Q@D.ravel())@Q).reshape(C.shape)
    assert np.linalg.norm(project(C)-C)<1e-9
    if r<1e-10:return 0.,0.,0,0.,0.
    if np.linalg.norm(c)<1e-12:return 1.,1.,0,1.,1.
    z=C.copy()
    best=ratio(C,r*r)
    Dbest=C.copy()
    initial=1-best
    lam=max(r*0.055,1e-6)
    low=0.
    for i in range(limit):
        D,B,K=prox(z,lam,best)
        # Affine majorant K+<B,M> and a correction in the observed span.
        G=(z-D)/lam
        coeff=Q@G.ravel()
        den=coeff@c
        if den>1e-15:
            act=B+((K/den*coeff)@Q).reshape(C.shape)
            lower=1/np.linalg.svd(act,compute_uv=False)[0]
            if lower>low:
                Bbest=B.copy(); zbest=K/den*coeff
                low=lower
        # Feasible barycenter, computed separately from the dual.
        R=D-project(D)
        nr=np.linalg.norm(R)
        if nr>r:R*=r/nr
        feasible=ratio(C+R,r*r-np.sum(R*R))
        if feasible<best:
            best=feasible
            Dbest=C+R
        if low>best+2e-8:raise ArithmeticError((i,best,low,r))
        if best-low<tol:break
        z+=1.7*(D-z+C-project(2*D-z))
    if witness is not None:witness.update(D=Dbest,B=Bbest,z=zbest)
    return 1-best,1-low,i+1,initial,r
def main():
    data=np.load(root/'analysis/conditional_inputs.npz')
    rows=list(csv.DictReader((root/'analysis/right_orbit.csv').open()))
    out=[];witnesses={}
    import sys
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 1500
    for i,row in enumerate(rows):
        rank=int(data['k'][i])
        assert rank==int(row['rank']) and int(data['out'][i])==int(row['outside'])
        if data['out'][i]:
            cert={}
            lb,ub,it,init,r=solve(data['B'][i,:rank],data['c'][i,:rank],limit=limit,witness=cert)
            for key,v in cert.items():witnesses[key+str(i)]=v
        else:lb=ub=it=init=r=0
        right=max(0,float(row['loss']))
        assert right<=ub+2e-8,(right,ub)
        out.append(dict(**{k:row[k] for k in ('cond','seed','alpha','rd','rank','rowdim')},orbit=right,gram_lo=lb,gram_hi=ub,solver_gap=ub-lb,full_gap=ub-right,steps=it,center=init,radius=r))
        if i%75==74:
            print(row['cond'],flush=True)
            for k in ('orbit','gram_lo','gram_hi','solver_gap','full_gap','steps'):
                vals=[v[k] for v in out[-75:]]
                print(k,*np.round([np.mean(vals),np.median(vals),max(vals)],8),flush=True)
    np.savez_compressed(root/'analysis/conditional_witness.npz',**witnesses)
    with (root/'analysis/conditional.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=out[0])
        w.writeheader()
        w.writerows(out)
if __name__=='__main__':main()
