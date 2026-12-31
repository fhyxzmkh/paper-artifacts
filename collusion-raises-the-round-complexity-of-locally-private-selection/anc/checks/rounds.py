"""Exact, small checks for the round lower bounds. No numerical optimizer.
The four-candidate example exercises the conditioning, not large-R performance.
"""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod, log
if not __debug__: raise ValueError('Enable assertions')
W=tuple(range(4))
Y=list(product(range(2), repeat=2))
# Status 0 honest, 1 base only, 2 reserve (base immaterial).
# Base probability 1/4, reserve probability 1/6. Union 3/8, below 1/2.
status=(F(5,8),F(5,24),F(1,6))
assert sum(status)==1
def bern(p,y):return p if y else 1-p
def table(past):
    # Identity order and two public channel types depend on the preceding reports.
    if past is None:return (0,1),((0,1),(0,1))
    a,b=past
    return ((2,3) if a==b else (3,2)), ((0,2),(1,3)) if a else ((1,2),(2,3))
@cache
def honest(e,i):
    return F(3,4) if i==e[0] else F(1,4) if i==e[1] else F(1,2)
@cache
def colors(S,open_edges):
    # Two colors with all colors qualifying for the degree filter. Any uncolored
    # vertex is turned into a singleton. The full partition is drawn independently of i.
    dist=defaultdict(F)
    def rec(j,bins,extra,wt):
        if j==len(S):
            partition=tuple(sorted([g for g in bins if g]+extra))
            dist[partition]+=wt
            return
        a=S[j]
        good=[k for k,g in enumerate(bins) if not any((b,a) in open_edges for b in g)]
        if not good:rec(j+1,bins,extra+[(a,)],wt)
        for k in good:
            new=bins.copy();new[k]+=(a,)
            rec(j+1,new,extra,wt/len(good))
    rec(0,[(),()],[],F(1))
    assert sum(dist.values())==1
    return tuple(dist.items())
@cache
def replies(e,G,i,s):
    # The nonreserve rows have common mixture at odds 1/3.
    if s==2:return F(0)
    probs=[honest(e,v) for v in G]
    d=F(1,3)
    assert max(probs)-min(probs)<=d
    a=max(probs)+(d-max(probs)+min(probs))/2
    if s==3:return a/(1+d)  # reference
    if s==0:return honest(e,i)
    p=(a-honest(e,i))/d
    assert 0<=p<=1
    return p
@cache
def step(S,i,past,pair):
    ids,edges=table(past)
    # Implementation knows the multiset and only reserve users' instructions.
    flags=tuple(s==2 for s in pair)
    known=Counter(edges)
    for f,e in zip(flags,edges):
        if f:known[e]-=1
    open_edges=tuple(sorted(known.elements()))
    assert open_edges==tuple(sorted(e for e,f in zip(edges,flags) if not f))
    out=[]
    for parts,m in colors(S,open_edges):
        G=next(g for g in parts if i in g)
        ps=[replies(e,G,i,s) for e,s in zip(edges,pair)]
        for y in Y:
            w=m*prod(bern(p,v) for p,v in zip(ps,y))
            if w:out.append(((ids,edges,flags,parts,G,y),w))
    assert sum(w for _,w in out)==1
    return out
def experiment(mode):
    p=defaultdict(F)
    def visit(i,S,path,u,wt):
        if len(path)==2:
            p[path,i]+=wt
            return
        past=path[-1][-1] if path else None
        ids,_=table(past)
        if u is None:
            options=[(z,prod(F(1,6) if v==2 else F(5,6) for v in z))
                     for z in product((2,3),repeat=2)]
        else:options=[(tuple(u[a] for a in ids),F(1))]
        for pair,v in options:
            for event,w in step(S,i,past,pair):
                visit(i,event[-2],path+(event,),u,wt*v*w)
    for i in W:
        if mode=='reference':
            visit(i,W,(),None,F(1,4))
        else:
            for u in product(range(3),repeat=4):
                wt=prod(status[j] for j in u)/4
                if mode=='budget' and sum(j!=0 for j in u)>2:u=(0,)*4
                visit(i,W,(),u,wt)
    assert sum(p.values())==1
    return p
a=experiment('fixed')
b=experiment('reference')
assert a==b
paths={p for p,i in a}
for p in paths:
    S=p[-1][-2]
    assert len({a[p,i] for i in S})==1
    assert all((a.get((p,i),0)>0)==(i in S) for i in W)
loss=sum(max(0,F(len(p[-1][-2])-2,len(p[-1][-2])))*w for (p,i),w in a.items())
c=experiment('budget')
tv=sum(abs(a.get(k,0)-c.get(k,0)) for k in a.keys()|c.keys())/2
overflow=sum(comb(4,j)*F(3,8)**j*F(5,8)**(4-j) for j in (3,4))
assert 0<tv<=overflow
print('Ordered histories',len(paths),'joint masses',len(a))
print('Ex ante independent marks and sequential reference agree exactly.')
print('Uniform conditional winner, oracle final list loss',loss)
print('TV after budget correction',tv,'<= overflow',overflow)
# Check the many-winner energy argument with nonconstant LDP channels.
# All quantities before the final numerical KL checks are fractions.
n=6
bits=list(product((0,1),repeat=n))
P0=F(1,4);u=F(1);d=F(1,2);E=4
xi=d-(u-P0)*F(E-1,E+1)
assert xi==F(1,20)
def record(i,x):
    return prod(bern(u if j==i else P0,x[j]) for j in range(n))
for f in [lambda x:(x[0]+2*x[1]+sum(x[2:]))%3,
          lambda x:0 if x[0] else (1 if x[1] else 2),
          lambda x:next((j for j,v in enumerate(x) if v),n)%3]:
    def report(i,y):
        return sum(record(i,x)*F(E if f(x)==y else 1,E+2) for x in bits)
    Q=[[report(i,y) for y in range(3)] for i in range(n+1)]
    weights=[sum((x-y)**2/y for x,y in zip(q,Q[-1])) for q in Q[:-1]]
    assert sum(weights)<= (u-P0)**2*(E-1)**2/(P0*(1-P0))
    bad=0
    for size in range(1,n+1):
        for S in combinations(range(n),size):
            excess=sum(max(Q[i][y] for i in S) for y in range(3))-1
            if excess>d:
                bad+=1
                assert 2*sum(weights[i]*weights[j] for i,j in combinations(S,2))>xi**4
                for i in S:
                    mix=[(v+d*z)/(1+d) for v,z in zip(Q[i],Q[-1])]
                    assert sum((a-b)**2/b for a,b in zip(Q[-1],mix))<=E*weights[i]
    print('Bad candidate sets among 63:',bad)
# Check exponents and rounding for r up to 12 at many integer sizes.
for r in range(1,13):
    h=2**r-1
    for e in [2,3,4,7,10]:
        R=e**h
        ns=[4**j*e**(2**r-2**j) for j in range(r+1)]
        assert ns[0]==R
        if e>=4:
            assert all(a>=b for a,b in zip(ns,ns[1:]))
            assert sum(F(b*R*e,a*a) for a,b in zip(ns,ns[1:]))<F(16,3)
print('All checks passed. These checks do not certify the asymptotic theorem.')

