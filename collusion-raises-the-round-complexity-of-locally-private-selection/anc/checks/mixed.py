"""Exact two-slot toy test of switching the two reference transitions.
A single public edge, a fixed two-class rule and no global budget correction.
Not a simulation of the asymptotic coloring or the optimal protocol.
"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict
from functools import cache
from math import fsum, log
assert __debug__
worlds=tuple(range(7))
d=F(1,2)
rho=F(1,64)
# Preselect both flags for every identity, including the unused one.
def coin(bit,p):
    return p if bit else 1-p
masks=[]
for bits in product([0,1],repeat=6):
    p=F(1)
    for j,b in enumerate(bits):
        p*=coin(b,rho if j%2 else F(1,3))
    masks.append((bits,p))
assert sum(m for _,m in masks)==1
@cache
def row(edge,i):
    a,b=edge
    x=F(1) if i==a else F(1,4)
    y=F(1) if i==b else F(1,4)
    return tuple((1+3*z)/6 for z in (x,(1-x)*y,(1-x)*(1-y)))
@cache
def choices(S,i,edge,public,flag):
    if public:
        # Split off one endpoint of an unerased internal edge before choosing by i.
        if not flag and set(edge)<=set(S):
            return ((tuple(a for a in S if (a==edge[0])==(i==edge[0])),F(1)),)
        return ((S,F(1)),)
    choices=[T for T in combinations(S,max(1,len(S)-1)) if i in T]
    return tuple((T,F(1,len(choices))) for T in choices)
@cache
def kernel(T,i,e,public,flag):
    if public and flag:
        return ((F(1),F(),F()),)*4
    h=row(e,i)
    null=row(e,-1)
    hi=[max(row(e,k)[y] for k in T) for y in range(3)]
    excess=sum(hi)-1
    if excess<=d:
        f=[a+(d-excess)*b for a,b in zip(hi,null)]
        m=tuple((z-a)/d for z,a in zip(f,h))
        ref=tuple(z/(1+d) for z in f)
    else:
        assert not public
        ref=m=null
    real=tuple((a+d*b)/(1+d) for a,b in zip(h,m))
    assert min(m)>=0 and sum(m)==sum(real)==sum(ref)==1
    if public: assert real==ref
    return h,m,real,ref

@cache
def full_mass(u,flags,pairs):
    total=F()
    for bits,p in masks:
        if (bits[1],bits[2*u+1])==flags:
            total+=p*pairs[0][bits[0]]*pairs[1][bits[2*u]]
    return total

for v in [(0,1),(1,0)]:
    posterior=defaultdict(dict)
    joint=[]; chain=[]; norm=F(); baseline=F()
    for i in worlds:
        for f0,f1 in product([0,1],repeat=2):
            e=(0,1)
            for S,a in choices(worlds,i,e,v[0],f0):
                k0=kernel(S,i,e,v[0],f0)
                for y in range(3):
                    if not k0[3][y]: continue
                    u=1+(y%2)
                    edge=(y+2,y+3)
                    for T,b in choices(S,i,edge,v[1],f1):
                        k1=kernel(T,i,edge,v[1],f1)
                        for z in range(3):
                            if not k1[3][z]: continue
                            prior=a*b/len(worlds)
                            marginal=prior*coin(f0,rho)*coin(f1,rho)
                            ref=marginal*k0[3][y]*k1[3][z]
                            real=marginal*k0[2][y]*k1[2][z]
                            pairs=((k0[0][y],k0[1][y]),(k1[0][z],k1[1][z]))
                            assert prior*full_mass(u,(f0,f1),pairs)==real
                            posterior[f0,f1,y,z,S,T][i]=ref
                            norm+=real;baseline+=ref
                            joint.append(float(ref)*log(float(ref/real)))
                            chain.append(float(ref)*sum(log(float(K[3][r]/K[2][r])) for K,r in [(k0,y),(k1,z)]))
    assert norm==baseline==1
    assert all(set(row)==set(key[-1]) and len(set(row.values()))==1 for key,row in posterior.items())
    assert 0<fsum(joint) and abs(fsum(joint)-fsum(chain))<1e-13
    print('calendar',v,'joint atoms',len(joint),'posterior histories',len(posterior),'reverse KL',round(fsum(joint),10))
print('Both orders passed. All pre-drawn mask masses and posterior identities checked exactly.')
