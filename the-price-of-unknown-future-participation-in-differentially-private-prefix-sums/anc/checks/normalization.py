"""Adversarial checks for Sections 2, 3 and 6 and Appendix C. Run with Python, NumPy, CVXPY, CLARABEL."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[key]='1'
from math import log, log2, sqrt
from itertools import product
import numpy as np


def compare_two_rounds():
    """Use all sign corners. For support size two, they also maximize vector energy."""
    import cvxpy as cp
    # Each column here already includes the prefix workload.
    AA = np.array([[1.,1.],[2.,0.]])
    AB = np.array([[1.,0.],[1.,1.]])
    def solve(paths, denominators, shared):
        cost = cp.Variable()
        bases = [cp.Variable((2,2),symmetric=True) for _ in paths]
        cons=[]
        for V,G,d in zip(bases,paths,denominators):
            cons += [V >> np.outer(x,x) for x in G.T]
            cons.append(cp.trace(V)<=cost*d)
        if shared:
            cons += [V[0,0]==bases[0][0,0] for V in bases[1:]]
        problem=cp.Problem(cp.Minimize(cost),cons)
        problem.solve(solver='CLARABEL',tol_gap_abs=1e-10,tol_feas=1e-10,tol_gap_rel=1e-10)
        assert problem.status in ('optimal','optimal_inaccurate')
        for V,G in zip(bases,paths):
            assert min(np.linalg.eigvalsh(V.value-np.outer(x,x))[0] for x in G.T)>-1e-7
        return cost.value, bases[0].value[0,0]
    a,b=3+2*sqrt(2),(3+sqrt(5))/2
    assert abs(solve([AA],[1],False)[0]-a)<1e-7
    assert abs(solve([AB],[1],False)[0]-b)<1e-7
    worst=solve([AA,AB],[1,1],True)[0]
    rel,v=solve([AA,AB],[a,b],True)
    f=lambda x:(2*x+x/(x-1))/a
    g=lambda x:(3*x-2*sqrt(x*(x-1)))/b
    lo=.5+1.5/sqrt(5)
    hi=1+1/sqrt(2)
    for _ in range(65):
        z=(lo+hi)/2
        if f(z)>g(z):
            lo=z
        else:
            hi=z
    assert abs(worst/a-1)<1e-7 and abs(rel-f(z))<1e-7 and abs(v-z)<1e-5
    print('Two-round SDP: C/O=%.9f, pathwise=%.9f, first variance=%.9f'%(worst/a,rel,v))


def bands():
    # Integer count of bad binary strings via binomial recurrence.
    import math
    occupied=set()
    for i in range(4,15):
        J=2**i
        depths=list(range(J//2,J-3,3))
        assert depths[-1]+3<=J-1 and len(depths)>=J/16
        assert not occupied.intersection(depths)
        occupied.update(depths)
        r=len(depths)
        bad=sum(math.comb(r,j)*7**(r-j) for j in range((r+15)//16))
        assert log(bad)-r*log(8)<=-r/64+1e-9
    # Test a mutually orthogonal selection of y vectors at feasible depths.
    rng=np.random.default_rng(142)
    for _ in range(1500):
        d,e=sorted(rng.choice(sorted(occupied),2,replace=False))
        offset=int(rng.integers(0,4)) % (2**min(e-d,2))
        # Constant on the smaller support if nested with depth difference >=2.
        big = ([-1,1,1,-1][offset] * np.ones(4) if e-d>=2 else
               np.repeat([-1,1,1,-1][2*offset:2*offset+2],2))
        assert big @ np.array([-1,1,1,-1])==0
    print('Haar bands: 11 disjoint bands, exact bad-string counts passed')


def charges():
    # B_* may be any lower scale here. Its required comparison to oracle trace
    # is analytic. The test exercises the deterministic charging inequalities.
    rng=np.random.default_rng(8372)
    cases=0
    for t in (65,511,1024,5099,16384,65536):
        L=t.bit_length()
        tau=np.arange(t,0,-1,dtype=float)
        for k in (L,2*L,t//2,t):
            P=1+max(0,log2(k/L))
            for trial in range(6):
                actual=min(k,int(rng.integers(L,t+1)))
                # A returning user and otherwise fresh singletons.
                times=np.zeros(t,bool)
                if trial==0:
                    times[-actual:]=True
                elif trial==1:
                    times[:actual]=True
                else:
                    times[rng.choice(t,actual,replace=False)]=True
                floor=L*sqrt(t)
                W=np.maximum(floor,np.cumsum(np.sqrt(tau)*times)/3)
                B=floor*2.**np.ceil(np.log2(W/floor))
                delta=(W[-1]/floor)**2
                Q=min(P,1+log2(delta))
                start=np.maximum.accumulate(np.where(np.r_[True,B[1:]!=B[:-1]],np.arange(t),0))
                age=np.log(tau[start]/tau)
                early=tau>t*(L/k)**2
                b=16*np.where(early,np.minimum(k,B*Q/np.sqrt(tau)/(1+age*Q/(4*P))),k)
                assert np.all(np.diff(b)>=-1e-10) and np.sum(1/b[times])<=1
                for value in np.unique(B[early]):
                    sel=early&(B==value)
                    assert np.sum((b[sel]/(16*value))**2)<=Q**2+4*P*Q+1e-8
                assert np.dot(b,b)<=256*(L*L*t+(Q**2+4*P*Q)*16*W[-1]**2/3)*(1+1e-10)
                cases+=1
    print('Adaptive prices:',cases,'streams passed monotonicity, budget and norm checks')


def stopped_widths():
    cases=0
    for i in range(11):
        p=2**i
        for j in range(i+1):
            g=2**j
            q=p//g
            h=[1<<a for a in range(p)]
            widths=[2*8**(p-1)*2**(a//q)//4**a for a in range(p)]
            suffix=0
            for a in reversed(range(p)):
                w=widths[a]
                suffix+=w
                assert w>=2*h[a] and suffix<=2*w
                assert w*h[a]**2==widths[0]*2**(a//q)
            for r in range(g):
                # Sum of weights divided by the geometric shares, normalized.
                z=sum(2.**(-u/2) for u in range(r+1))
                assert z*z<12
            cases+=1
    # A regression case for the rejected smaller base width.
    p,g=4,2
    assert 2*4**(p-1)*2**(g-1)//4**(p-1)<2*2**(p-1)
    print('Variable widths:',cases,'(p,g) pairs passed. Using base width 2*4**(p-1) fails for p=4,g=2.')


def toeplitz(r):
    c=np.r_[1.,np.cumprod(1-.5/np.arange(1,r))]
    C=np.tril(c[np.subtract.outer(np.arange(r),np.arange(r))])
    return C


def check_reconstruction(stop, p, groups):
    """Construct signal and covariance independently from the full release maps.
    Use D=2. Stage labels come from two groups of four. Include fresh padding.
    """
    D=2
    M=D**2
    q=p//groups
    d=D//p
    w=[2*8**(p-1)*2**(a//q)//4**a for a in range(p)]
    n=3
    early=3
    T=early+n*M*d*sum(w)
    rows=[]
    block=[]
    for l in range(D):
        a=l//d
        for j in range(M):
            users=range(4*j,4*j+4) if l==0 else [4+j]
            for scan in range(n):
                rows.extend([set((u,scan) for u in users)]*(2**a)+[set()]*(w[a]-2**a))
            block.append((early+len(rows)-n*w[a],early+len(rows)))
    rows=[set() for _ in range(early)]+rows
    end=block[(stop+1)*q*d*M-1][1]
    for i in range(T):
        if i>=end or not rows[i]:
            rows[i]={('fresh',i)}
    A=np.tri(T)
    signal=np.zeros_like(A)
    cov=np.zeros_like(A)
    def channel(B,E,energy):
        C=toeplitz(E.shape[0])
        H=B@C
        signal[:] += H@(C@E)
        cov[:] += (C[:,0]@C[:,0])/energy*(H@H.T)
    def local(i,j,energy):
        E=np.eye(T)[i:j]
        channel(E.T,E,energy)
    def carry(i,j,energy):
        channel((np.arange(T)>=j)[:,None],np.ones((1,j-i))@np.eye(T)[i:j],energy)
    local(0,early,.5)
    carry(0,early,.5)
    alphas=2.**(np.arange(stop+1)/2)
    alphas/=alphas.sum()
    for l in range((stop+1)*q*d):
        a=l//d
        alpha=alphas[a//q]
        h=2**a
        e=alpha/(3*q*d*h*h)
        E=np.zeros((M,T))
        B=np.zeros((T,M))
        for j in range(M):
            i,k=block[l*M+j]
            # Uniform on q*d layers is feasible for this small test.
            local(i,k,e)
            E[j,i:k]=1.
            if j>0:
                B[i:k,j-1]=1.
        channel(B,E,e)
        carry(block[l*M][0],block[l*M+M-1][1],e)
    if end<T:
        local(end,T,1.)
    assert np.max(abs(signal-A))<1e-10
    assert np.linalg.eigvalsh(cov)[0]>0
    precision=A.T@np.linalg.solve(cov,A)
    largest=0.
    for user in set.union(*rows):
        ix=[i for i,r in enumerate(rows) if user in r]
        Msub=precision[np.ix_(ix,ix)]
        for v in product((-1,1),repeat=len(ix)):
            largest=max(largest, v@Msub@v)
    assert largest<=1+1e-8
    print('Reconstruction: p=%d g=%d stop=%d T=%d, max scalar energy %.6f'%(p,groups,stop,T,largest))


if __name__=='__main__':
    compare_two_rounds()
    bands()
    charges()
    stopped_widths()
    for p,g in [(1,1),(2,1),(2,2)]:
        for r in range(g):
            check_reconstruction(r,p,g)
