"""Exact rational checks on votes, threshold identities and ordered urn draws."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod
assert __debug__
T=range(3)
def nominate(bits,hit):
    mass=[F(0)]*3
    for a,b in combinations(T,2):
        choices=[j for j in (a,b) if bits[j]==hit] or [3-a-b]
        for label in choices:
            mass[label]+=F(1,3*len(choices))
    assert sum(mass)==1
    return mass

for bits in product([0,1],repeat=3):
    x,y,z=bits
    for hit in [1,0]:
        q=nominate(bits,hit)
        winners=[j for j in T if bits[j]==hit] or list(T)
        assert q==[F(int(j in winners),len(winners)) for j in T]
    a=nominate(bits,1)[0]
    assert a>=x-F(y+z,2)
    assert 3*a-1==F((x-y)*(2-z)+(x-z)*(2-y),2)
print('All eight rounded triples satisfy both nomination rules and the joint-error identity.')

count=0
for E in [F(3,2),F(2),F(4),F(11)]:
    for p in [F(1,4),F(1,2),E/(E+1),F(19,20)]:
        for u in [(p+1)/2,F(1)]:
            D=u-p
            for hit in [1,0]:
                vote=F(0)
                for bits in product([0,1],repeat=3):
                    mass=prod(t if bit else 1-t for bit,t in zip(bits,(u,p,p)))
                    a=nominate(bits,hit)[0]
                    vote+=mass*((1+(E-1)*a)/(E+2) if hit else (E-(E-1)*a)/(2*E+1))
                assert 3*vote-1==(E-1)*D*((2-p)/(E+2) if hit else (1+p)/(2*E+1))
                count+=1
    D0=(E+1)/(2*E+1)
    for D in [D0,(D0+1)/2,F(1)]:
        a=2*D-1
        def trace(l):
            return 3*a*min(E*l,1-2*l)+3*(1-a)*min(2*E*l,1-l)/2
        assert max(trace(l) for l in [1/(3*E),1/(E+2),1/(2*E+1),F(1,3)])-1==(E-1)*(3*D-1)/(E+2)
print('Product vote identities:',count,'and bounded-gap witnesses:',12)

# Observe an arbitrary nonconsecutive subset of positions.
for a in (1,3):
    n=6
    observed=(0,3,5)
    sums={}
    for seq in product(T,repeat=n):
        counts=[a]*3
        mass=F(1)
        for j in seq:
            mass*=F(counts[j],sum(counts))
            counts[j]+=1
        key=tuple(seq[j] for j in observed)
        h=sum(seq[j]==0 for j in range(n) if j not in observed)
        denom,num=sums.get(key,(0,0))
        sums[key]=(denom+mass,num+mass*h)
    assert sum(v[0] for v in sums.values())==1
    for key,(denom,num) in sums.items():
        assert num/denom==F((n-len(observed))*(a+key.count(0)),3*a+len(observed))
print('Conditional honest means agree for 54 labeled urn views.')
