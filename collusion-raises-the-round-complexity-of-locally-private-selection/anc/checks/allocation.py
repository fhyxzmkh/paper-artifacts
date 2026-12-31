"""Finite checks for the disclosure schedule. No outside packages, no protocol simulations."""
from itertools import product
from math import ceil, log, log2, exp, isclose
from fractions import Fraction as F
from functools import lru_cache

assert __debug__, "Enable assertions"
def weight(v):
    return F(int("".join(map(str,v)),2),2**len(v)-1)

def schedule(n,v,L):
    # n is the binary log of the padded number of leaves.
    a=n/(2**len(v)-1)
    w=float(weight(v))
    D=log2(1+a/L)
    U=u=0
    plan=[]
    for j,b in enumerate(v,1):
        h=U+a+(w-b)*D
        assert 0<=h<=2**(j-1)*(a+D)+1e-8
        if u<n:
            m=min(n-u,ceil(h+1.5**(j-1)))
            assert m-u<=a+(w-b)*D+3-1.5**(j-1)+1e-8
            plan.append(m)
            u+=m
        U+=h
    assert abs(U-n)<1e-7 and u==n
    return plan

# Exact integer optimization of a stylized upper-cost expression.
# Empty passes cost zero. This is not a minimax user estimate.
def cost(n,u,m,b,j,L):
    return (1 << (n-u+m))*(L+j+b*m) if m else 0

@lru_cache(None)
def minimum(n,u,tail,j,L):
    if u==n: return 0
    if len(tail)==1: return cost(n,u,n-u,tail[0],j,L)
    return min(cost(n,u,m,tail[0],j,L)+minimum(n,u+m,tail[1:],j+1,L)
               for m in range(n-u+1))

def compare(n,v,L):
    u=tot=0
    for j,m in enumerate(schedule(n,v,L),1):
        tot+=cost(n,u,m,v[j-1],j,L)
        u+=m
    opt=minimum(n,0,v,1,L)
    assert tot>=opt>0
    return tot/opt

nc=ns=nd=0
largest=0
for r in range(1,11):
    p=2**r-1
    for v in product((0,1),repeat=r):
        nc+=1
        w=weight(v)
        count=sum(v)
        assert F(2**count-1,p)<=w<=F(2**r-2**(r-count),p)
        # Independent forward expansion of the lower recursion in log space.
        base=1009.
        Xlog=base+17
        Y=base
        penalty=0
        for j,b in enumerate(v,1):
            Y=2*Y-Xlog+log(17 if b else 3)-4*log(j)
            penalty=2*penalty+4*log(j)
        direct=base+p*((1-float(w))*log(3)+float(w)*log(17)-17)-penalty
        assert isclose(Y,direct,abs_tol=1e-8)
        for n in [1,5,17,71,512,4096]:
            for L in [log(20),13,1e7]:
                schedule(n,v,L)
                ns+=1
        if r<=6:
            for n in [4,16,36]:
                for L in [3,41]:
                    largest=max(largest,compare(n,v,L))
                    nd+=1
print('Calendars:',nc,'rounded schedules:',ns,'exact DP comparisons:',nd)
print('Largest observed schedule / DP surrogate cost:',round(largest,5))
print('Two-slot surrogate optimum PH / HP at L=3. n is log2 padded R.')
for n in [12,24,48,96,192,384,768]:
    print(n, round(minimum(n,0,(1,0),1,3)/minimum(n,0,(0,1),1,3),6))
# Slot-order cross-check using n=3k and L~n^gamma.
for gam in [0,0.5,1]:
    for v in product((0,1),repeat=2):
        power=gam+(1-gam)*float(weight(v))
        n=768
        assert isclose(power,(gam*3+(1-gam)*(2*v[0]+v[1]))/3)
# At the smallest L the KL lower bound divided by L is minimal.
a=.17
entropy=-a*log(a)-(1-a)*log(1-a)
ratio=a-(entropy+a*log(1.01))/log(20)
assert ratio>1/200
print('Minimum KL lower bound / L:',round(ratio,8))
# Ceilings in the hidden step and terminal scalar implication.
for n in range(1,100):
    for X in [3*n,7*n,100*n]:
        for j in range(1,6):
            t=F(3*n*n,13*j*j*X)
            k=ceil(t)
            assert 1<=k<=n and k-1<t<=k
for R in (100,10**6,10**12):
    for X in (100*R,10**6*R,10**100*R):
        G=1+log(X/R)
        logs=.5*(log(X)-log(G))
        assert logs>=G/3
print('All finite checks passed. No claim about actual sample sizes.')
