"""All arithmetic after constructing the example uses fractions."""
from fractions import Fraction as F
from itertools import product
B=list(product((-1,1),repeat=2))
mu=F(1,5)
c=F(1,4)
def channel(x,y):
    return ((1+mu*x[0]*y[0])*(1+mu*x[1]*y[1])+c*sum(x)*y[0]*y[1])/4
for x in B:
    assert sum(channel(x,y) for y in B)==1
    for t in range(2):
        assert sum(channel(x,y)*y[t] for y in B)==mu*x[t]
R=max(max(channel(x,y) for x in B)/min(channel(x,y) for x in B) for y in B)
assert min(channel(x,y) for x in B for y in B)>0
for u in B:
    q=sum(channel(x,(x[0]*u[0],x[1]*u[1])) for x in B)/4
    assert q==(1+mu*u[0])*(1+mu*u[1])/4
def counts(a,b):return tuple(1+(i+j)//2 for i,j in zip(a,b))
def law(x,z):
    p={y:F(0) for y in product(range(3),repeat=2)}
    for y,v in product(B,repeat=2):
        p[counts(y,v)]+=channel(x,y)*channel(z,v)
    assert sum(p.values())==1
    return p
A=[(counts(x,z),law(x,z)) for x,z in product(B,repeat=2)]
D=max(sum(abs(p[y]-q[y]) for y in p)/2 for a,p in A for b,q in A if a==b)
print("R",R,'D',D)
# Deliberately rounded feasible decision rule for the first coordinate.
table=[[520,299,144],[581,469,419],[642,699,761]]
worst=max(sum(p[i,j]*(F(table[i][j],1000)-F(a[0],2))**2 for i,j in p) for a,p in A)
p0=[(1+mu)**2/4,(1-mu**2)/2,(1-mu)**2/4]
lower=sum(p*q/(2*(p+q)) for p,q in zip(p0,p0[::-1]))
print("full upper",worst,float(worst),"single lower",lower,float(lower))
assert worst<lower and D>0
