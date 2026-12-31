"""Independent stress checks for the proposition on approaching the transition. Python 3.10+, standard library.
The optimization only concerns the block cost recurrence, not all protocols.
"""
from fractions import Fraction as F
from math import ceil
from random import Random

if not __debug__: raise RuntimeError('Assertions required')

# An LP in exponents on a fixed mesh, with the candidate growth s scaled
# by a fixed integer D. Each binary merge can eliminate h units of s.
# We test feasibility using only the budget and actions, without passing
# a conjectured threshold or a mesh adapted to that threshold.
def fit(den, r, a, budget):
    live=den
    for _ in range(r):
        if live+2*a<=budget or 2*live<=budget:
            return True
        gain=budget-live
        if gain<0:return False
        live-=gain
    return False

def first(den,r,a):
    lo=den-1;hi=den*2
    while lo+1<hi:
        mid=(lo+hi)//2
        if fit(den,r,a,mid):hi=mid
        else:lo=mid
    return hi

def brute(d,r,a):
    # Compare greed to an exhaustive reachable-set DP on small meshes.
    costs={d:0}
    for _ in range(r):
        new={}
        for u,old in costs.items():
            for k in range(u+1):
                val=max(old,2*u-k)
                new[k]=min(new.get(k,val),val)
            val=max(old,u+2*a)
            new[0]=min(new[0],val)
        costs=new
    return costs[0]

def exponent():
    cnt=rounded=small=0
    for d in [4,7,13,16,25,47,101,997,10000,10007]:
        for r in range(1,11):
            for a in sorted(set([1,d//2,d-1,d]+[1+d*i//41 for i in range(41)])):
                value=first(d,r,a)
                target=d+min(F(d,2**r-1),F(2*a,2**(r-1)))
                assert value==ceil(target)
                assert fit(d,r,a,value) and not fit(d,r,a,value-1)
                if d<=25:
                    assert brute(d,r,a)==value
                    small+=1
                cnt+=1
                rounded+=int(value!=target)
    print('Preselected meshes: 10. Feasibility cases:',cnt,'Rounded:',rounded,'Full DP:',small)

def levels():
    rnd=Random(66175)
    count=0
    for r in range(1,9):
        for _ in range(60):
            # Both limiting terms: sampled real scales beyond the Psi>=4 cutoff.
            psi=F(rnd.randint(400,1000),100)
            R=ceil(psi**(2**r-1))*rnd.randint(1,3)
            g2=psi**(-2**(r-1))
            n=[int(4**j*R*psi**(1-2**j)) for j in range(r+1)]
            assert n[0]==R and n[-1]>=4**r
            assert 4*n[-2]**2>=R
            for j in range(1,r+1):
                assert n[j-1]>=n[j]
                assert F(n[j],n[j-1]**2)*R*psi<=F(4)**(3-j)
                assert g2*R*psi<=2*n[j-1]
                count+=1
    print('Rational nested-subset transitions:',count)

def margin():
    # L/N chosen as an exact square, so even the mark count margin is rational.
    d1=F(9,20)
    tested=0; equal=0
    for bstar in (d1,F(3,5)):
        K=4*(1+bstar)**2
        for b in (d1/2,F(1,3),d1-F(1,10**6),d1,bstar):
            for t in (150,301,997,10000):
                for multiple in (4,10,10**6):
                    for jump in (-1,0,1,7,13):
                        H=t*t*multiple+jump
                        B=int(H*b);N=H+B
                        L=F(N,t*t);d=min(b,d1)-K/t
                        assert d>=d1/4 and L>=3
                        assert B-N*d/(1+d)>=3*F(N,t)
                        assert B-N*b/(1+b)==(B-H*b)/(1+b)
                        tested+=1; equal+=int(b==d1)
    print('Exact cap margins:',tested,'at b=d1:',equal)

if __name__=='__main__':
    exponent();levels();margin()
    print('Passed. Bounds on continuous channels and histories require the proof.')

