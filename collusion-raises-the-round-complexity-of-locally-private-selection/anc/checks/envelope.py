"""Independent finite tests of the uniform envelope and fixed-roster coupling.
Python 3.10+, no project imports. All mass, TV and chi-square tests are rational.
"""
from fractions import Fraction as R
from itertools import combinations,product
from math import comb,prod
from collections import Counter,defaultdict
from random import Random
from functools import cache
if not __debug__: raise ValueError("Run with assertions on")

def tv(p,q):
    return sum(abs(a-b) for a,b in zip(p,q))/2
def chisq(p,q):
    return sum((a-b)**2/b for a,b in zip(p,q))
def envelope(laws,T,d):
    # laws[-1] is the all-baseline row. Never transmit a null label.
    U=laws[-1]
    B=tuple(max(laws[i][j] for i in T) for j in range(len(U)))
    D=sum(B)-1
    l=min(R(1),d/D) if D else R(1)
    F=tuple((l*b+(1-l+d-l*D)*u)/(1+d) for b,u in zip(B,U))
    assert min(F)>0 and sum(F)==1
    laws2={};marked={}
    for i in T:
        marked[i]=tuple((l*(b-v)+(d-l*D)*u)/d for b,v,u in zip(B,laws[i],U))
        assert min(marked[i])>=0 and sum(marked[i])==1
        laws2[i]=tuple((v+d*m)/(1+d) for v,m in zip(laws[i],marked[i]))
        assert all((1+d)*(a-f)==(1-l)*(v-u)
                   for a,f,v,u in zip(laws2[i],F,laws[i],U))
        if D<=d: assert laws2[i]==F
    return F,laws2,marked,D,l

def stress():
    # K(y|x) starts at a dense positive vector, then each pair of outputs
    # exchanges an input-dependent mass. Unequal column weights, ties and
    # alphabets with more symbols than input coordinates are permitted.
    rng=Random(547203)
    results=Counter(); count=0
    for n in (3,5):
        X=list(product((0,1),repeat=n))
        for E in [R(11,10),R(4),R(25)]:
            for p,u in [(R(1,5),R(1)),(R(1,2),R(51,100)),(R(9,10),R(97,100))]:
                d1=(u-p)*(E-1)/(E+1)
                def prob(x,i):
                    return prod((u if j==i else p) if v else 1-(u if j==i else p)
                                for j,v in enumerate(x))
                weights=[[prob(x,i) for x in X] for i in range(n+1)]
                for alphabet in [2,3,7]:
                    for variant in range(3):
                        base=[rng.randint(1,9) for _ in range(alphabet)]
                        if variant==0:base=[1]*alphabet
                        table=[]
                        for x in X:
                            t=[R(a,sum(base)) for a in base]
                            order=list(range(alphabet))
                            if variant: rng.shuffle(order)
                            for j in range(1,alphabet,2):
                                a,b=order[j-1:j+1]
                                sign=2*x[0]-1 if not variant else rng.choice([-1,0,1])
                                diff=sign*min(t[a],t[b])*(E-1)/(E+1)
                                t[a]+=diff;t[b]-=diff
                            assert sum(t)==1
                            table.append(t)
                        assert all(max(c)<=E*min(c) for c in zip(*table))
                        laws=[tuple(sum(w*z for w,z in zip(row,c)) for c in zip(*table)) for row in weights]
                        w=[chisq(v,laws[-1]) for v in laws[:-1]]
                        assert max(tv(v,laws[-1]) for v in laws[:-1])<=d1
                        count+=1
                        for d in (d1/10000,d1/5,9*d1/10,d1):
                            for k in range(1,n+1):
                                for T in combinations(range(n),k):
                                    F,A,M,D,l=envelope(laws,T,d)
                                    reverse=sum(chisq(F,A[i]) for i in T)
                                    W=sum(w[i] for i in T)
                                    pair=sum(w[i]*w[j] for i,j in combinations(T,2))
                                    assert reverse<=E*(1-l)**2*W/(1+d)
                                    assert reverse<=4*E*((d1-d)**2*W+pair)/d1**2
                                    results['common' if D<=d else 'residual']+=1
    print("Full-record finite channels",count,"tests",sum(results.values()),dict(results))
    assert all(results[v] for v in ('common','residual'))

def cap():
    # H=5, floor(bH)=2, b=d1=9/20. This tiny example tests the coupling,
    # not the asymptotic choice of the deviation parameter K.
    H=5;b=R(9,20);B=int(H*b);N=H+B
    d=R(2,5);a=d/(1+d)
    roster={z:a**sum(z)*(1-a)**(N-sum(z)) for z in product((0,1),repeat=N)}
    overflow=sum(v for z,v in roster.items() if sum(z)>B)
    assert sum(roster.values())==1 and overflow==sum(comb(N,k)*a**k*(1-a)**(N-k) for k in range(B+1,N+1))
    ok=1-overflow
    p1=sum(v for z,v in roster.items() if sum(z)<=B and z[0])/ok
    p12=sum(v for z,v in roster.items() if sum(z)<=B and z[0]*z[1])/ok
    assert p12!=p1**2 and p1!=a
    @cache
    def masklaw(ids):
        raw=Counter();legal=Counter()
        for mask,p in roster.items():
            bits=tuple(mask[k] for k in ids)
            raw[bits]+=p
            legal[bits if sum(mask)<=B else (0,)*len(ids)]+=p
        return raw,legal
    names=tuple(range(5))
    @cache
    def get(T,bit):
        # E=4, p=1/4 and u=1, binary RR.
        q=[R(4,5) if i==bit else R(7,20) for i in range(6)]
        law=tuple((v,1-v) for v in q)
        F,A,M,_,_=envelope(law,T,d)
        return law,F,A,M
    def prob(i,sets,channels,answers):
        return [get(T,k) for T,k in zip(sets,channels)]
    # Three batches: skip an identity after either history. Mark sets
    # before answering; the candidate sets are used only by the coalition.
    total=[R()]*3; delta=R();post=defaultdict(dict);atoms=0
    for S in combinations(names,4):
        for T in combinations(S,3):
            for i in T:
                prior=R(1,60)
                for y,z,t in product([0,1],repeat=3):
                    ids=(0,1+y,3+2*y+z)
                    raw,legal=masklaw(ids)
                    answers=(y,z,t)
                    blocks=prob(i,(names,S,T),(0,1+y,(2+2*y+z)%5),answers)
                    fs=prod(k[1][v] for k,v in zip(blocks,answers))
                    direct=prod(k[2][i][v] for k,v in zip(blocks,answers))
                    def mix(bits):
                        return prod((k[3][i] if r else k[0][i])[v] for k,v,r in zip(blocks,answers,bits))
                    vals={bits:mix(bits) for bits in raw}
                    pre,after=[sum(mass*vals[bits] for bits,mass in tab.items()) for tab in (raw,legal)]
                    assert pre==direct
                    delta+=prior*abs(pre-after)/2
                    for j,v in enumerate([pre,after,fs]):total[j]+=prior*v
                    post[S,T,y,z,t][i]=prior*fs
                    atoms+=1
    assert total==[1,1,1] and 0<delta<=overflow
    assert all(set(v)==set(k[1]) and len(set(v.values()))==1 for k,v in post.items())
    print("Masks",len(roster),"atoms",atoms,"reference histories",len(post))
    print("Transcript TV after global fallback",delta,"<= overflow",overflow)
    print("Wrong conditioning: pair probability",p12,"!= product",p1**2)

if __name__=='__main__':
    stress()
    cap()
    print("Pass. No asymptotic statement is certified by these examples.")
