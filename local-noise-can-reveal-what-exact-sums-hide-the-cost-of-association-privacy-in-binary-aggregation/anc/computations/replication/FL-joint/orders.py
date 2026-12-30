"""Finite moment frontier with primal checks and numerical separation on the other side."""
from channels import design,save,ROOT,basic
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
import csv,json

def frontier(t,k,e):
    h,b,f=design(t);z=f[0]
    basis=[np.ones(t+1),z]
    for l in range(2,k+1):
        basis.append((z*basis[-1]-(l-1)*basis[-2])/(1-(l-1)/t))
    F=np.array(basis[1:])
    scale=np.maximum(np.sqrt(b),1e-7)
    N=t+1
    A=sparse.hstack((sparse.eye(N),-scale[:,None]),format='csr')
    bounds=np.c_[np.r_[scale,1.],np.full(N+1,np.inf)]
    def diff(m):return F-m**np.arange(1,k+1)[:,None]
    def solve(m):
        eq=diff(m)*(b/scale)
        return linprog(np.r_[np.zeros(N),1.],A_ub=A,b_ub=np.zeros(N),
            A_eq=np.c_[eq,np.zeros(k)],b_eq=np.zeros(k),bounds=bounds,method='highs',
            options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    lo,hi=0.,z@basic(t,e)['cap']
    E=np.exp(e)
    v=None
    for _ in range(29):
        mid=(lo+hi)/2
        opt=solve(mid)
        if opt.success and opt.fun<=E:lo=mid;v=opt
        else:hi=mid
    assert v is not None
    prob=np.clip(v.x[:-1]/scale,1,E)*b;prob/=prob.sum()
    err=np.max(abs(diff(lo)@prob))
    assert err<1e-6,(t,k,err)
    # If y dot (F_i - m^j) has positive expectation for every allowed density,
    # this m is impossible. Independent extra flips imply nesting in m.
    upper=lo+1e-5
    oth=solve(upper)
    assert oth.success,(t,k,lo,oth.message)
    z=oth.eqlin.marginals@diff(upper)
    gap=max(b@np.minimum(z,E*z),b@np.minimum(-z,-E*z))
    assert gap>1e-9,(t,k,gap)
    return prob,dict(T=t,order=k,eps=e,m=lo,m_hi=upper,
                     V=(t/lo**2-1)/4,residual=err,margin=gap)
def main():
    rows=[];laws={}
    ref={(int(r['T']),r['method']):float(r['m']) for r in
         csv.DictReader((ROOT/'channels.csv').open()) if float(r['eps'])==4}
    for t in [8,16,32,64,128,256,512,1024]:
        v0=None
        for k in range(1,7):
            q,row=frontier(t,k,4.)
            if k<=3:assert abs(ref[t,['cap','pair','triple'][k-1]]-row['m'])<1e-6
            if v0 is None:v0=row['V']
            row['ratio']=row['V']/v0
            rows.append(row)
            if k==4:laws[t]=q.tolist()
        print(t,[round(r['ratio'],6) for r in rows[-6:]],flush=True)
    save('orders.csv',rows)
    (ROOT/'four.json').write_text(json.dumps(laws))
if __name__=='__main__':main()
