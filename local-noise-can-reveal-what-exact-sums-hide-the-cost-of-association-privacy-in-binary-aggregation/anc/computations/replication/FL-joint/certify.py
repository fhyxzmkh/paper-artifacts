"""Rational outward intervals. Only proposal points and preconditioning use floats.
The interval test and the global supporting inequality do not trust the solver.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
import numpy as np
import csv
from pathlib import Path

R=Path(__file__).resolve().parent
B=10**36
def floor(a):return Q((a*B)//1,B)
def ceil(a):return -floor(-a)
class I:
    def __init__(self,a,b=None):
        self.lo=floor(Q(a));self.hi=ceil(Q(a if b is None else b))
        assert self.lo<=self.hi
    def __add__(self,b):
        b=iv(b);return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+(-iv(b))
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        b=iv(b);a=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=iv(b);assert b.lo>0
        return self*I(1/b.hi,1/b.lo)
    def __pow__(self,k):
        a=I(1)
        for _ in range(k):a=a*self
        return a
    def rad(self):return max(abs(self.lo),abs(self.hi))
    def mid(self):return float((self.lo+self.hi)/2)
def iv(x):return x if isinstance(x,I) else I(x)
def atan_inv(k):
    s=sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(40))
    return I(s,s+Q(1,81*k**81))
pi=16*atan_inv(5)-4*atan_inv(239)
root=I(Q(isqrt(int(2*pi.lo*B**2)),B),Q(1+isqrt(int(2*pi.hi*B**2)),B))
def series(x,integrate=False):
    # exp(x) or integral_0^1 exp(x*t^2) dt, |x|<=8.
    assert x.rad()<=8
    p=v=I(1)
    for j in range(1,110):
        p=p*x/j
        v=v+(p/(2*j+1) if integrate else p)
    tail=Q(2*8**110,factorial(110))
    return v+I(-tail,tail)
def normal(x):
    return series(-x*x/2)/root, I('0.5')-x*series(-x*x/2,True)/root
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def check(row):
    e=int(float(row['eps']));s=series(I(e))-1
    tol=Q(1,10**9)
    delta=I(-tol,tol)
    r=[I(row[k]) for k in ('a','b','d')]
    m=I(row['m'])
    c=I(row['c'])
    for v,sgn in [(c-tol,1),(c+tol,-1)]:
        pdf,sf=normal(v)
        assert (sgn*(s*(pdf-v*sf)-v)).lo>0
    assert m.lo>tol and (c-m).lo>2*tol
    assert all((y-x).lo>2*tol for x,y in zip(r,r[1:]))
    gs=[normal(x) for x in r]
    def calc(box):
        a,b,d=[x+box for x in r];u=m+box
        pts=(a,b,d)
        # Both phi and Phi-bar have derivative of magnitude less than one.
        vals=[(v+box,w+box) for v,w in gs]
        signs=[1,-1,1]
        den=1+s*dot(signs,[w for v,w in vals])
        he=lambda x:[1,x,x*x-1,x**3-3*x]
        f=[];J=[]
        for j in (1,2,3):
            f.append(s*sum(g*v*he(x)[j-1] for g,(v,_),x in zip(signs,vals,pts))-den*u**j)
            J.append([s*g*v*(u**j-he(x)[j]) for g,(v,_),x in zip(signs,vals,pts)]+[-j*u**(j-1)*den])
        l=[u-x for x in pts]
        f.append(l[0]*l[1]*l[2]+sum(l))
        last=[-1-l[i-1]*l[i-2] for i in range(3)]
        J.append(last+[-sum(last)])
        return f,J
    f0,J0=calc(I(0))
    A=np.linalg.inv(np.array([[v.mid() for v in row] for row in J0]))
    A=[[I(str(float(v))) for v in row] for row in A]
    _,J=calc(delta)
    norm=max(sum((I(int(i==j))-dot(A[i],col)).rad() for j,col in enumerate(zip(*J))) for i in range(4))
    res=max(dot(a,f0).rad() for a in A)
    assert norm<1 and res+norm*tol<tol
    # derivative of the dual cubic integrated against N(x,1), globally minimized at (a+b+d)/3
    a,b,d=[x+delta for x in r]
    lower=3+a*b+b*d+d*a-(a+b+d)**2/3
    assert lower.lo>0
    price=(((c+delta)/(m+delta))**2-1)*100
    return dict(eps=e,box_radius=float(tol),norm=float(norm),residual=float(res),
                min_derivative_floor=int(lower.lo*10**8)/1e8,
                premium_low=(price.lo*10**5//1)/1e5,
                premium_high=(-(-price.hi*10**5//1))/1e5)

if __name__=='__main__':
    cs=[check(row) for row in csv.DictReader((R/'gaussian.csv').open())]
    with (R/'certified.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=cs[0]);w.writeheader();w.writerows(cs)
    for c in cs:print(c)
