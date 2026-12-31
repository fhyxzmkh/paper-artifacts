"""Finite checks of conditioning, edge exposure and pruning in the round lower bound.
No project imports. All equalities use integers or fractions, except the KL logarithms.
"""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from collections import Counter, defaultdict
from functools import cache
from math import prod, log, fsum
if not __debug__: raise RuntimeError("Assertions must be enabled")

# A multigraph with duplicate channels, overlapping triangles, three independent
# flags per identity, three colors and a nontrivial original-degree eligibility test.
V=range(6)
C=range(3)
graphs=((0,4,5),(0,4,5),(0,2,4),(1,3,5))
edges=tuple(tuple(combinations(g,2)) for g in graphs)
original=Counter(e for clique in edges for e in clique)
rho=F(1,4)
z=6
drop={v for v in V if sum(m for e,m in original.items() if v in e)>z}
def eligible(prefix):
    v=len(prefix)
    if v in drop:return {}
    return {c:k for c in C if 3*(k:=sum(original[(i,v)] for i,t in enumerate(prefix) if t==c))<=2*z}
@cache
def elections(prefix):
    return eligible(prefix)
def choices(p):
    return p if p else (-1,)
@cache
def eager(blocked):
    out=Counter()
    stack=[((),1)]
    while stack:
        t,w=stack.pop()
        if len(t)==len(V):
            out[t]+=w;continue
        v=len(t)
        cand=choices(tuple(c for c in elections(t) if all((i,v) not in blocked for i,j in enumerate(t) if j==c)))
        stack.extend((t+(c,),w*(6//len(cand))) for c in cand)
    return out
def before():
    # All 12 flags exist before coloring. Use only the multiset and own reserve edges.
    blocked_law=Counter()
    incorrect=Counter()
    duplicate=0
    for flags in product((0,1),repeat=12):
        mass=3**(12-sum(flags))
        erased=Counter()
        direct=set();bad=set()
        for a,g in enumerate(edges):
            f=flags[3*a:3*a+3]
            if any(f):
                for e,bit in zip(g,f):erased[e]+=bit
            else:bad.update(g)
            direct.update(e for e,bit in zip(g,f) if bit==0)
        residual=original-erased
        assert set(residual)==direct
        if any(0<erased[e]<original[e] for e in original):duplicate+=1
        blocked_law[frozenset(direct)]+=mass
        incorrect[frozenset(bad)]+=mass
    def expand(dist):
        out=Counter()
        for B,m in dist.items():
            for k,v in eager(B).items():
                for i,j in B:assert k[i]<0 or k[i]!=k[j]
                out[k]+=v*m
        assert sum(out.values())==4**12*6**len(V)
        return {k:F(v,4**12*6**len(V)) for k,v in out.items()}
    print('Partially erased parallel-edge patterns:',duplicate)
    return expand(blocked_law),expand(incorrect)
def deferred():
    # No flags are supplied. Integrate local availability by its product law.
    dist={():F(1)}
    for v in V:
        after=defaultdict(F)
        for t,mass in dist.items():
            cand=elections(t)
            for mask in product((0,1),repeat=len(cand)):
                avail=choices(tuple(c for c,b in zip(cand,mask) if b))
                p=prod(rho**j if b else 1-rho**j for j,b in zip(cand.values(),mask))
                if not p:continue
                for c in avail:after[t+(c,)]+=mass*p/len(avail)
        dist=after
    return dict(dist)
def tv(a,b):
    return sum(abs(a.get(i,0)-b.get(i,0)) for i in a.keys()|b.keys())/2
def checks():
    a,b=before();c=deferred()
    assert a==c and tv(a,b)>0
    print('Deferred vs ex ante: exact equality on',len(a),'colorings from 4096 flag vectors')
    assert any(len(elections(t[:j]))<3 for t in a for j in range(6))
    print('Wrong rule (erase all edges of a reserve user), TV:',tv(a,b))
    p=1-(1-rho)**3
    print('Conditioning on a reserve user, P(flag1 and flag2) vs product:',rho**2/p,(rho/p)**2)
    assert rho**2/p != (rho/p)**2

def light():
    # One target color. Units of 1/100. Threshold 100 and all light weights <=5.
    # Sorted weights with ties, plus many tiny weights. A history-dependent rule
    # biases the target color. Its chance never exceeds 1/2.
    weights=[5]*29+[3]*18+[1]*31
    D=Counter(); E=F()
    for k in range(1,len(weights)+1):
        # At least k deletions iff tail after k-1 largest SELECTED weights is >100.
        # Keep both total selected and tail mass as sufficient statistics.
        dist={(0,0):1}
        for j,w in enumerate(weights):
            dest=Counter()
            for (total,t),a in dist.items():
                numerator=2 if (total+2*j)%3 else 1
                dest[total,t]+=(4-numerator)*a
                dest[total+1,min(101,t+w*(total>=k-1))]+=numerator*a
            dist=dest
        assert sum(dist.values())==4**len(weights)
        pr=F(sum(v for (_,t),v in dist.items() if t>100),4**len(weights))
        E+=pr
        # Domination by iid Bernoulli(1/2) on global ranks k,k+1,...
        coeff=Counter({0:1})
        for w in weights[k-1:]:
            nxt=Counter(coeff)
            for val,m in coeff.items():nxt[min(101,val+w)]+=m
            coeff=nxt
        cap=F(coeff[101],2**(len(weights)-k+1))
        assert pr<=cap
        D[k]=pr
        if cap==0:break
    assert D[1]>0 and D[3]>0 and D[1]>D[3]
    print('Adaptive light overload, P(D>=1), P(D>=3), E[D]:',*[round(float(v),9) for v in (D[1],D[3],E)])
    print('Global-rank tail domination checked for',k,'thresholds, later tails zero')

def nested():
    # Six product worlds; an unused identity is skipped as a function of y0.
    # E=4, u=1, p=1/4, d=1/2, b=0.55, N=4, H=3 and B=1.
    I=tuple(range(6))
    labels=range(3)
    d=F(1,2)
    @cache
    def q(e,i):
        a,b=e
        x=F(1) if i==a else F(1,4)
        y=F(1) if i==b else F(1,4)
        raw=(x,(1-x)*y,(1-x)*(1-y))
        return tuple((1+3*p)/6 for p in raw)
    @cache
    def kernels(e,S,i):
        ref=q(e,-1)
        high=tuple(max(q(e,v)[y] for v in S) for y in labels)
        excess=sum(high)-1
        bad=excess>d
        if bad:
            marked=target=ref
        else:
            common=tuple(t+(d-excess)*s for t,s in zip(high,ref))
            marked=tuple((a-b)/d for a,b in zip(common,q(e,i)))
            target=tuple(a/(1+d) for a in common)
        actual=tuple((a+d*b)/(1+d) for a,b in zip(q(e,i),marked))
        assert sum(marked)==sum(target)==sum(actual)==1 and min(marked)>=0
        if not bad:assert target==actual
        return q(e,i),marked,actual,target,bad
    def kl(p,q):
        return fsum(float(a)*log(float(a/b)) for a,b in zip(p,q) if a)
    @cache
    def terms(e,S,i):
        h,mix,v,t,bad=kernels(e,S,i)
        w=sum((p-g)**2/g for p,g in zip(h,q(e,-1)))
        rev=sum((p-g)**2/g for p,g in zip(t,v))
        assert rev<=4*w*bad
        return kl(t,v),4*w*bad
    # Truth tables for all sixteen pre-selected mark patterns. Compare with the
    # factorized law after fresh base marks are marginalized in the chain rule.
    marks=[(u,F(2**(4-sum(u)),3**4)) for u in product(range(2),repeat=4)]
    assert sum(p for u,p in marks)==1
    # Aggregate each preselected mask by which three identities were used.
    flow=defaultdict(F)
    for skip in labels:
        act=(0,)+tuple(a for a in (1,2,3) if a!=skip+1)
        for m,p in marks:
            flow[skip,tuple(m[j] for j in act)]+=p
    @cache
    def combiner(y0,t0,t1,t2):
        # t0,t1,t2 are pairs of rational masses (honest, marked).
        return sum(flow[y0,v]*t0[v[0]]*t1[v[1]]*t2[v[2]] for v in product(range(2),repeat=3))
    refmass=defaultdict(dict)
    total=F();norm=F()
    joint=[];chain=[];major=[]
    prior=F(1,6*5*4)
    for i in I:
        for A in combinations(I,5):
            if i not in A:continue
            for B in combinations(A,4):
                if i not in B:continue
                h0,m0,v0,t0,_=kernels((0,1),A,i)
                k,c=terms((0,1),A,i)
                chain.append(float(prior)*k);major.append(prior*c)
                for y0 in labels:
                    e=(y0+1,y0+2);f=(y0+3,(y0+4)%6)
                    h1,m1,v1,t1,_=kernels(e,B,i)
                    h2,m2,v2,t2,_=kernels(f,B,i)
                    for g in [e,f]:
                        k,c=terms(g,B,i)
                        chain.append(float(prior*t0[y0])*k);major.append(prior*t0[y0]*c)
                    for y1,y2 in product(labels,repeat=2):
                        p=prior*t0[y0]*t1[y1]*t2[y2]
                        v=prior*v0[y0]*v1[y1]*v2[y2]
                        w=prior*combiner(y0,(h0[y0],m0[y0]),(h1[y1],m1[y1]),(h2[y2],m2[y2]))
                        assert w==v
                        total+=p;norm+=v
                        refmass[A,B,y0,y1,y2][i]=p
                        joint.append(float(p)*log(float(p/v)))
    assert norm==total==1
    assert all(set(row)==set(k[1]) and len(set(row.values()))==1 for k,row in refmass.items())
    gap=abs(fsum(joint)-fsum(chain))
    assert gap<1e-13 and 0<fsum(joint)<sum(major)
    print('Nested prior, adaptive skip:',len(joint),'joint atoms,',len(refmass),'reference histories')
    print('Reverse KL direct / chain / energy:',*[round(v,12) for v in (fsum(joint),fsum(chain),float(sum(major)))])
    print('All checks passed. These tests are not a proof of the asymptotic theorem.')

if __name__=='__main__':
    checks();light();nested()
