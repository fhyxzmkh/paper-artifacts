"""Rational audit of the critical-odds argument. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, log, fsum, isclose
from collections import Counter, defaultdict
from functools import lru_cache

if not __debug__: raise RuntimeError("Keep assertions enabled.")
E=4
p=F(1,4)
d1=F(9,20)
d2=F(21,32)
channels=Counter()
branches=Counter()

def row(table, i, outcomes):
    raw=[F() for _ in range(outcomes)]
    for x,label in zip(product(range(2),repeat=3),table):
        raw[label]+=prod(prob if bit else 1-prob for prob,bit in
                         zip((1 if j==i else p for j in range(3)),x))
    return tuple((1+(E-1)*z)/(E+outcomes-1) for z in raw)

def make(table,k):
    return tuple(row(table,i,k) for i in range(4)) # last row is null

def excess(Q,T):
    return sum(max(Q[i][a] for i in T) for a in range(len(Q[-1])))-1

def chi(q,null):
    return sum((a-b)**2/b for a,b in zip(q,null))

def kernel(Q,T,d):
    null=Q[-1]
    J=range(len(null))
    w={i:chi(Q[i],null) for i in T}
    W=sum(w.values())
    M={}
    if W<=d*d:
        D=excess(Q,T)
        assert D<=d
        unscaled=tuple(max(Q[i][a] for i in T)+(d-D)*null[a] for a in J)
        for i in T:M[i]=tuple((unscaled[a]-Q[i][a])/d for a in J)
        branches['exact']+=1
    else:
        h=max(T,key=w.get)
        a=sum(abs(x-y) for x,y in zip(Q[h],null))/2
        assert 0<a<=d1
        c=min(F(1),d/a)
        assert 1-c<=(d1-d)/d1
        plus=tuple((max(F(),Q[h][j]-null[j])*c+(d-c*a)*null[j])/d for j in J)
        minus=tuple((max(F(),null[j]-Q[h][j])*c+(d-c*a)*null[j])/d for j in J)
        for i in T:M[i]=minus if i==h else plus
        unscaled=tuple(null[j]+d*plus[j] for j in J)
        branches['clipped' if a>d else 'saturated']+=1
    ref=tuple(x/(1+d) for x in unscaled)
    assert sum(ref)==1 and min(ref)>0
    A={i:tuple((Q[i][j]+d*M[i][j])/(1+d) for j in J) for i in T}
    for i in T:
        assert min(M[i])>=0 and sum(M[i])==1
        assert min(A[i])>0 and sum(A[i])==1
        if W<=d*d:assert A[i]==ref
    # Test the stronger reverse chi-square inequality before replacing it by KL.
    reverse=sum(chi(ref,A[i]) for i in T)
    cross=sum(w[i]*w[j] for i,j in combinations(T,2))
    cap=E/(1+d)*(((d1-d)/d1)**2*W+2*cross/d**2)
    assert reverse<=cap
    return ref,A,M,reverse

def audit_one(Q):
    I=range(len(Q)-1)
    w=[chi(Q[i],Q[-1]) for i in I]
    for d in (d1/4,F(2,5),d1):
        for k in (1,2,3):
            sets=list(combinations(I,k))
            val=sum(kernel(Q,T,d)[-1] for T in sets)/(k*len(sets))
            cap=E/(1+d)*(((d1-d)/d1)**2*sum(w)/3+
                2*sum(a*b for a,b in combinations(w,2))*(k-1)/(6*d*d))
            assert val<=cap
            channels['averages']+=1

def exhaustive():
    # Restricted growth strings enumerate all partitions, modulo response names.
    for k in [2,3]:
        for rest in product(range(k),repeat=7):
            table=(0,)+rest
            if k==3 and 2 in table and (1 not in table or table.index(2)<table.index(1)):
                continue
            audit_one(make(table,k))
            channels['binary' if k==2 else 'ternary']+=1
    print('RR after deterministic maps on all three bits:',dict(channels))
    print('Subsets by branch:',dict(branches))
    assert all(branches[i]>0 for i in ['exact','clipped','saturated'])

def laws(i,e):
    a,b=e
    x=F(1) if i==a else p
    y=F(1) if i==b else p
    raw=(x*(1-y/2),y*(1-x/2),(1-x)*(1-y))
    return tuple((1+3*z)/6 for z in raw)

def mixture():
    binary=make([x[0] for x in product(range(2),repeat=3)],2)
    ternary=tuple(laws(i,(0,1)) for i in range(4))
    assert excess(binary,range(3))==d1 and excess(ternary,range(3))==d2
    for expo in [1,3,9,30,100]:
        t=F(1,10**expo)
        q=tuple(tuple((1-t)*a for a in r)+tuple(t*b for b in s)
                for r,s in zip(binary,ternary))
        assert excess(q,range(3))==d1+(d2-d1)*t>d1
        assert chi(q[1],q[-1])==t*chi(ternary[1],ternary[-1])
        assert chi(q[2],q[-1])==0
        audit_one(q)
    print('Five exact counterexamples to a zero-slack heavy-label test, down to weight 1e-100.')

def adaptive():
    # Two batches. The second identity and its channel both depend on reply one.
    # The entire three-identity roster is sampled first. Compare both laws
    # by enumerating all masks, including masks on an unqueried identity.
    d=F(2,5)
    alpha=d/(1+d)
    ids=tuple(range(5))
    q=lambda e:tuple(laws(i,e) for i in ids+(-1,))
    masks=[(m,alpha**sum(m)*(1-alpha)**(3-sum(m))) for m in product(range(2),repeat=3)]
    assert sum(v for _,v in masks)==1
    refmass=defaultdict(dict)
    a,b=F(),F()
    direct=[];chain=[]
    for S in combinations(ids,4):
        Q1=q((0,1))
        U,A1,M1,_=kernel(Q1,S,d)
        for y in range(3):
            u=1+y%2
            for T in combinations(S,3):
                Q2=q(((y+1)%5,(y+3)%5))
                V,A2,M2,_=kernel(Q2,T,d)
                for i in T:
                    # I uniform on five, then 4-set and 3-set conditioned on I.
                    mu=F(1,5*4*3)
                    for z in range(3):
                        fixed=mu*sum(v*(M1[i] if m[0] else Q1[i])[y]*
                                       (M2[i] if m[u] else Q2[i])[z] for m,v in masks)
                        assert fixed==mu*A1[i][y]*A2[i][z]
                        ref=mu*U[y]*V[z]
                        a+=fixed;b+=ref
                        refmass[S,T,y,z][i]=ref
                        direct.append(float(ref)*log(float(ref/fixed)))
                        chain.append(float(ref)*(log(float(U[y]/A1[i][y]))+log(float(V[z]/A2[i][z]))))
    assert a==b==1
    assert all(set(v)==set(key[1]) and len(set(v.values()))==1 for key,v in refmass.items())
    assert isclose(fsum(direct),fsum(chain),abs_tol=1e-13) and fsum(direct)>0
    print('Adaptive roster check:',len(direct),'joint atoms,',len(refmass),'uniform posteriors.')
    print('Direct and chain reverse KL:',fsum(direct),fsum(chain))
if __name__=='__main__':
    exhaustive();mixture();adaptive()

