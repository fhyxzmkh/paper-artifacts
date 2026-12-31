"""Finite check of the auxiliary, reordered and budget-corrected experiments.
Compute exact rational probabilities, with no sampled attack or asymptotic test.
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import prod
from collections import defaultdict
from functools import lru_cache

R = 4
N = 3
B = 1
d = F(19,40)
alpha = d/(1+d)
h = 5
worlds = range(R)
triples = list(combinations(worlds,3))
marks = list(product((0,1), repeat=N))
outputs = list(product(range(3),repeat=N))
queries = [{(0,1):F(1,2),(1,2):F(1,2)},
           {(0,2):F(1,4),(2,3):F(3,4)},
           {(1,3):F(2,5),(0,3):F(3,5)}]
independent = {a:prod(q[e] for q,e in zip(queries,a)) for a in product(*queries)}
quota = {a:F(1,6) for a in permutations(((0,1),(0,2),(1,3)))}

@lru_cache(None)
def honest(i,e):
    # Ternary randomized response for the first rule.
    a,b = [F(1) if x==i else F(1,4) for x in e]
    return tuple((1+3*p)/6 for p in (a*(1-b/2),b*(1-a/2),(1-a)*(1-b)))

@lru_cache(None)
def reply(i,e,t):
    odds = d*h if set(e)<=set(t) else d
    top = [max(col) for col in zip(*(honest(j,e) for j in t))]
    slack = 1+odds-sum(top)
    assert slack >= 0
    q = tuple((v+slack*q0-qi)/odds for v,q0,qi in zip(top,honest(-1,e),honest(i,e)))
    assert min(q)>=0 and sum(q)==1
    return q

@lru_cache(None)
def shortlist(a,y):
    # Concrete decoder for the risk comparison. The proof works for any decoder.
    votes = [e[j] for e,j in zip(a,y) if j<2]
    return sorted(worlds,key=lambda j:(-votes.count(j),j))[:2]

@lru_cache(None)
def outcomes(i,t,a,m):
    cols = [reply(i,e,t) if bit else honest(i,e) for e,bit in zip(a,m)]
    return tuple(prod(row) for row in product(*cols))

def run(law, public):
    assert sum(law.values())==1
    visible={}
    aux=pre=legal=overflow=tv=F(0)
    light_mass=total_aux=total_pre=F(0)
    flags=set()
    collisions=0
    for a,pa in law.items():
        # For public counts, condition on the whole assignment in the proof.
        hits={t:tuple(int(set(e)<=set(t)) for e in a) for t in triples}
        p={t:hits[t] if public else tuple(sum(q[e] for e in q if set(e)<=set(t))
                                           for q in queries) for t in triples}
        light={t:sum(p[t])<=F(3,2) for t in triples}
        flags.update(light.values())
        joint=defaultdict(F)
        weights=defaultdict(F)
        for m in marks:
            pm=alpha**sum(m)*(1-alpha)**(N-sum(m))
            over=sum(m)>B
            if over:
                overflow+=pm*pa
            tilt={t:prod((1+(h-1)*b*x)/(1+(h-1)*alpha*pr)
                         for b,x,pr in zip(m,hits[t],p[t])) if light[t] else F(1)
                  for t in triples}
            for i in worlds:
                ts=[t for t in triples if i in t]
                f=sum(tilt[t] for t in ts)/len(ts)
                post=tuple(tilt[t]/(len(ts)*f) for t in ts)
                # Recompute using only the roster, corrupted queries and public info.
                seen=tuple(e for e,b in zip(a,m) if b)
                hist=tuple(sorted(a)) if public else ()
                scores=[]
                for t in ts:
                    if public:
                        mu=sum(set(e)<=set(t) for e in hist)
                        den=(1+(h-1)*alpha)**mu
                    else:
                        mu=sum(p[t])
                        den=prod(1+(h-1)*alpha*v for v in p[t])
                    scores.append(F(h**sum(set(e)<=set(t) for e in seen),1)/den
                                  if mu<=F(3,2) else F(1))
                assert post==tuple(s/sum(scores) for s in scores) and sum(post)==1
                key=(i,m,seen,hist)
                collisions+=int(key in visible)
                assert visible.setdefault(key,post)==post
                base=pa*pm/R
                tv+=base*abs(f-1)/2
                row_tv=F(0)
                for t,prob in zip(ts,post):
                    aa=base*tilt[t]/len(ts)
                    pp=base*prob
                    total_aux+=aa
                    total_pre+=pp
                    row_tv+=abs(aa-pp)/2
                    weights[t,i]+=aa
                    if light[t]:
                        light_mass+=aa
                    dist=outcomes(i,t,a,m)
                    assert sum(dist)==1
                    fallback=outcomes(i,t,a,(0,)*N) if over else dist
                    for y,py,fy in zip(outputs,dist,fallback):
                        if light[t]:
                            joint[t,i,y]+=aa*py
                        if i not in shortlist(a,y):
                            aux+=aa*py
                            pre+=pp*py
                            legal+=pp*fy
                assert row_tv==base*abs(f-1)/2
        for t in triples:
            if light[t]:
                for y in outputs:
                    assert len({joint[t,i,y] for i in t})==1
            # At fixed table the tilted mass can depend on t, but never on i in t.
            assert len({weights[t,i] for i in t})==1
    assert flags=={False,True} and collisions>0
    assert total_aux==total_pre==1
    assert aux>=light_mass/3 and abs(pre-aux)<=tv and abs(legal-pre)<=overflow
    print('public histogram' if public else 'heterogeneous independent',
          'tables',len(law),'visible keys',len(visible),'repeated views',collisions)
    print('light mass, TV, overflow',light_mass,tv,overflow)
    print('auxiliary, reordered, corrected risks',*[round(float(x),8) for x in (aux,pre,legal)])

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    run(independent,False)
    run(quota,True)
    print("PASS")

