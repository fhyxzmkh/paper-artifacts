"""Normalized moment channels. Each vector returned is mass on flip *counts*."""
import numpy as np
from scipy.optimize import brentq, least_squares, linprog
from scipy.special import ndtr
from scipy.stats import binom
from scipy import sparse
import json, csv
from pathlib import Path

ROOT=Path(__file__).resolve().parent
def save(name,rows):
    with (ROOT/name).open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fieldnames=list(dict.fromkeys(k for row in rows for k in row)))
        w.writeheader();w.writerows(rows)

def gaussian(eps):
    s=np.expm1(eps)
    phi=lambda u: np.exp(-u*u/2)/np.sqrt(2*np.pi)
    c=brentq(lambda u:s*(phi(u)-u*ndtr(-u))-u,0,10)
    def facts(v):
        a,b,d,m=v
        r=v[:3]; sg=np.array([1.,-1.,1.])
        den=1+s*(ndtr(-r)@sg)
        A=s*sg*phi(r)
        he=np.array([np.ones(3),r,r*r-1])
        moments=he@A/den
        # E[P(G+m)] for P(z)=(z-a)(z-b)(z-d)
        dual=np.prod(m-r)+(m-r).sum()
        return np.r_[moments-m**np.arange(1,4),dual]
    options=[]
    for start in [[-2,c,c+1,.8*c],[-1,c-1,c+1,.9*c],[.6*c,1+c,2+c,.9*c],
                  [c-2,c+.5,c+2,.8*c],[c-.5,c+.5,c+1.7,.9*c]]:
        fit=least_squares(facts,start,gtol=1e-14,ftol=1e-14,xtol=1e-14,max_nfev=1000)
        a,b,d,m=fit.x
        if a<b<d and 0<m<c and max(abs(fit.fun))<1e-9:
            # dual objective is strictly positive from m up to c
            der=np.polyder(np.poly([a,b,d]))+np.array([0.,0.,3.])
            low=np.polyval(der,np.clip((a+b+d)/3,m,c))
            if low>0:
                options.append(dict(eps=eps,c=c,m=m,a=a,b=b,d=d,
                    gap_pct=100*((c/m)**2-1),derivative_min=low,
                    residual=max(abs(fit.fun))))
                break
    if not options:raise ValueError(('No cubic certificate',eps))
    return options[0]

def design(t):
    h=np.arange(t+1);b=binom.pmf(h,t,.5);b/=b.sum()
    z=(t-2*h)/np.sqrt(t)
    f=np.stack([z,(z*z-1)/(1-1/t),(z**3-(3-2/t)*z)/((1-1/t)*(1-2/t))])
    return h,b,f

def basic(t,e):
    h,b,f=design(t);u=np.expm1(e)
    m=brentq(lambda m:u*(b@np.maximum(0,f[0]-m))-m,0,np.sqrt(t))
    ball=b*(1+u*(f[0]>m));ball/=ball.sum()
    def solve(r,output=False):
        k=min(t-1,int(np.floor(r))+1)
        a=r-k+1
        w=b*(1+u*np.clip(k+a-h,0.,1.));w/=w.sum()
        L=(1-a)*k;H=a*(t-k)
        return w if output else (k-1+H/(L+H))/(t-1)-w@h/t
    pair=solve(brentq(solve,0,t-1,xtol=1e-14),True)
    m2=f[0]@pair
    assert abs(f[1]@pair-m2*m2)<1e-9
    return {'cap':ball,'pair':pair,'iid':binom.pmf(h,t,1/(1+np.exp(e/t)))}

def triple(t,e):
    # Use symmetric-count unnormalized likelihood in [1,R]. The LP minimizes
    # R for fixed m; independent extra XOR gives the feasibility nesting.
    h,b,f=design(t);N=t+1
    scale=np.maximum(np.sqrt(b),1e-7)
    I=sparse.hstack((sparse.eye(N),-scale[:,None]),format='csr')
    limits=np.c_[np.r_[scale,1.],np.full(N+1,np.inf)]
    def solve(m):
        A=(f-m**np.arange(1,4)[:,None])*(b/scale)
        z=linprog(np.r_[np.zeros(N),1.],A_ub=I,b_ub=np.zeros(N),
            A_eq=np.c_[A,np.zeros(3)],b_eq=np.zeros(3),bounds=limits,method='highs',
            options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not z.success:return None
        return z
    lo=0.;hi=basic(t,e)['pair']@f[0];R=np.exp(e);best=None
    for _ in range(34):
        mid=(lo+hi)/2;z=solve(mid)
        if z is not None and z.fun<=R:
            lo=mid;best=z
        else:hi=mid
    assert best is not None
    w=np.clip(best.x[:-1]/scale,1,R)*b;w/=w.sum()
    err=np.max(abs(f@w-lo**np.arange(1,4)))
    assert err<1e-7,(t,e,err)
    # Independently verify the infeasible side via a separating polynomial.
    other=solve(hi+1e-5)
    if other is None:raise ValueError(('infeasible solver',t,e))
    diff=f-(hi+1e-5)**np.arange(1,4)[:,None]
    y=other.eqlin.marginals
    sep=max(b@np.minimum(y@diff,R*(y@diff)),b@np.minimum(-y@diff,-R*(y@diff)))
    assert sep>0,(t,e,sep)
    return w,dict(triple_error=err,sep_margin=sep,upper_m=hi+1e-5)

def main():
    cert=[];table=[];data={}
    for e in (1.,2.,4.,8.):
        g=gaussian(e);cert.append(g);print(g,flush=True)
        for t in (4,8,16,32,64,128,256,512,1024,2048):
            h,b,f=design(t)
            v=basic(t,e)
            v['triple'],info=triple(t,e)
            data[f'{t}_{int(e)}']={k:w.tolist() for k,w in v.items()}
            for k,w in v.items():
                m,s2,s3=f@w
                v2=(s2-m*m)*np.sqrt((1-1/t)/2)
                v3=(s3-3*m*s2+2*m**3)*np.sqrt((1-1/t)*(1-2/t)/6)
                table.append(dict(T=t,eps=e,method=k,m=m,mean_flip=w@h/t,
                    V=(t/m**2-1)/4,F2=abs(v2),F3=abs(v3),**(info if k=='triple' else {})))
    save('gaussian.csv',cert);save('channels.csv',table)
    (ROOT/'weights.json').write_text(json.dumps(data))
if __name__=='__main__':main()
