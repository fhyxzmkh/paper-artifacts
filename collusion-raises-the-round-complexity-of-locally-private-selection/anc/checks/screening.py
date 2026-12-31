"""Finite diagnostics for the low-corruption screening protocol and the first-crossing converse. Run python -B screening.py with assertions on."""
from fractions import Fraction as F
from itertools import product
from math import exp, log, ceil, isclose
assert __debug__

# Check the adversary-independent bound and the rank argument without assumptions
# on dependence between comparisons. Three active labels, one controlled identity.
count=0
for assignment in product(range(3),repeat=4):
    for honest in product([-1,1],repeat=3):
        for bad in [-1,1]:
            scores=[0]*3
            for j,y in zip(assignment,honest+(bad,)):
                scores[j]+=y
            envelope=[]
            for rival in [1,2]:
                total=sum(y*((j==0)-(j==rival)) for j,y in zip(assignment[:3],honest))
                total-=int(assignment[-1] in [0,rival])
                assert total<=scores[0]-scores[rival]
                envelope.append(total)
            for a in [1,2]:
                # break ties against label zero
                omitted=sum(x>=scores[0] for x in scores[1:])>=a
                assert int(omitted)*a<=sum(x<=0 for x in envelope)
                count+=1
print("Signed-sum and rank checks",count)

# Evaluate schedule envelopes without storing very large R.
cs=0
for logR in [log(3),log(20),log(1000),log(4096),100,1000,1e6,1e30,1e100]:
    levels=[logR]
    while levels[-1]>1:
        levels.append(max(1.,log(levels[-1])))
    for r in range(1,11):
        s=min(len(levels),r)
        xs=levels[:s][::-1]
        for L in [log(20),10.,1000.]:
            logprev=logR
            cost=0
            for j,x in enumerate(xs,1):
                assert x>=j-1
                if j>1:
                    assert log(x)<=xs[j-2]+1e-10
                    assert logprev<=logR-2*xs[j-2]+log(2)+1e-8
                lograw=logR-2*x
                lognext=0 if lograw<=0 else log(ceil(exp(lograw))) if lograw<700 else lograw
                assert lognext<=logprev+1.e-7
                if logR<1e6:
                    assert logprev-lognext<=2*x+1e-6
                cost+=exp(logprev-logR)*(L+j+x)
                logprev=lognext
                if not logprev:break
            assert not logprev
            if logR<1e6:assert cost<10*(L+xs[0])
            cs+=1
print("Rounded stage schedules (log-domain for extreme inputs)",cs)

# Verify the conditional second moment used for first crossing on adaptive trees.
# Each datum is fresh. The question for user two is a function of the first reply.
p=F(1,4);u=F(1);E=F(4);k=4
def row(i,channel):
    # binary RR on a chosen Boolean event, including multi-coordinate events
    prob=F()
    for x in product((0,1),repeat=k):
        mass=F(1)
        for j,b in enumerate(x):
            t=u if j==i else p
            mass*=t if b else 1-t
        prob+=mass*channel(x)
    y=(1+(E-1)*prob)/(1+E)
    return (1-y,y)
channels=[lambda x:x[0],lambda x:x[1]*x[2],lambda x:max(x[2:]),lambda x:sum(x)>=2]
laws={(i,c):row(i,channels[c]) for c in range(4) for i in range(-1,k)}
def weight(i,c):
    a,b=laws[i,c],laws[-1,c]
    return sum((x-y)**2/y for x,y in zip(a,b))
for c in range(4):
    assert sum(weight(i,c) for i in range(k))<=(u-p)**2*(E-1)**2/(p*(1-p))
total=0
for i in range(k):
    for first,left,right in product(range(4),repeat=3):
        moment=0; rational=F()
        for a,b in product(range(2),repeat=2):
            second=(left,right)[a]
            Q=laws[-1,first][a]*laws[-1,second][b]
            P=laws[i,first][a]*laws[i,second][b]
            v1,v2=weight(i,first),weight(i,second)
            rational+=P**2/Q/((1+v1)*(1+v2))
            moment+=float(P**2/Q)*exp(-float(v1+v2))
        assert rational==1 and moment<=1+1e-13
        total+=1
print("Adaptive second moments",total)
print("All checks passed. These are finite identities, not a proof or a user count.")
