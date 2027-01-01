"""Rational checks for the unrestricted converse in the TIT template edition.

Run from any location with Python 3.10+, without -O. No third-party packages.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import comb, prod
from collections import Counter
from bisect import bisect_left as left

@lru_cache(None)
def gamma(k,m,r):
    # Integral by the binomial CDF identity for beta tails.
    def tail(p):
        return sum(comb(m+1,i)*p**i*(1-p)**(m+1-i) for i in range(r+1))
    d=Q(1,k)
    return (tail(d)-tail(1-d))/((m+1)*(1-2*d))

def mass(cells):
    m=sum(cells)
    if not m:
        return Q()
    return Q(sum((2*i+1-len(cells))*x for i,x in enumerate(cells)),2*len(cells)*m)

def subdivision():
    total=heavy=0
    for window in product((0,1,9),repeat=8):
        layer=[window]
        maximum=abs(mass(window))
        for _ in range(3):
            children=[]
            for c in layer:
                l,r=c[:len(c)//2],c[len(c)//2:]
                children.extend((l,r))
                if not sum(c):
                    continue
                p=Q(sum(l),sum(c))
                assert mass(c)==(1-2*p)/4+(p*mass(l)+(1-p)*mass(r))/2
                maximum=max(maximum,abs(mass(l)),abs(mass(r)))
            layer=children
        if max(window)>Q(3,4)**3*sum(window):
            assert maximum>Q(1,16)
            heavy+=1
        total+=1
    print('dyadic layouts',total,'concentrated',heavy)

def integrate(poly,k):
    d=Q(1,k)
    return sum(x*((1-d)**(i+1)-d**(i+1))/(i+1)
               for i,x in enumerate(poly))/(1-2*d)

def convolution(z,t):
    # Coefficients in p of each count probability at a nonzero step.
    law=[[Q(1)]]
    for x in z:
        new=[[Q()]*(len(law)+1) for _ in range(len(law)+1)]
        for r,base in enumerate(law):
            for a,w in enumerate(base):
                new[r][a]+=w*(1+t*x)
                new[r][a+1]-=w
                new[r+1][a]-=w*t*x
                new[r+1][a+1]+=w
        law=new
    return law

def signed(poly,k):
    return integrate([Q()]+poly,k)-integrate(poly,k)/2

def finite_difference():
    tests=0
    k=8
    for indices in [(),(1,),(2,7),(2,2,2,6),(1,2,2,4,5,5,6),(1,)*8,(8,)*9,(1,)*11+(8,)]:
        zs=[Q(2*i-k-1,2*k) for i in indices]
        m=len(zs)
        z=sum(zs,Q())/max(m,1)
        base=convolution(zs,Q())
        for r,f in enumerate(base):
            assert integrate(f,k)==gamma(k,m,r)
        for step in range(5):
            t=Q(1,k*2**step)
            tilted=convolution(zs,t)
            norm=Q()
            for r,(g,f) in enumerate(zip(base,tilted)):
                end=sum(comb(m,r)*p**r*(1-p)**(m-r)
                        for p in (Q(1,k),1-Q(1,k)))/2
                exact=z*(gamma(k,m,r)-end)
                residual=exact-(signed(f,k)-signed(g,k))/t
                norm+=residual**2/gamma(k,m,r)
                tests+=1
            # Product expansion under zero tilt, uniform upper bound on each
            # E X_i^2. This is before the extra factor k from mixture domination.
            vi=[x*x*k*k/(k-1) for x in zs]
            bound=(prod(1+t*t*v for v in vi)-1-t*t*sum(vi))/(4*t*t)
            assert 0<=norm<=bound
            if m<=1:
                assert norm==0
    for m in [0,1,3,32,64,65,512,4096,10**6,10**12]:
        assert sum(min(m*m*Q(1,k*2**j)**2,(k*2**j)**2) for j in range(32))<=3*m
    print('forward-difference count events',tests)

def clusters():
    # Scaled thresholds in [0,s] with a common fractional part. In each unit
    # of translation breakpoints are at 1/2, so midpoints integrate linear
    # expressions exactly. Include isolated, repeated and boundary clusters.
    return [[2*x+1 for x in design] for design in [
        [0]*9+[1]*6+[7]*5+[18]*12,
        [0]*8+[31]*24,
        [15]*32,
        [1]*7+[7]*8+[8]*7+[22]*10,
        list(range(32))]]

def block(ts, origin4,k):
    cells=[(2*x-origin4)//4 for x in ts if origin4<2*x<origin4+4*k]
    return cells,mass(tuple(Counter(cells)[i] for i in range(k)))

def error(s,v4,b,j,other,K):
    # A nonlinear estimate using both counts and a term from the empirical
    # input mean (so even the prefix count need not determine the estimate).
    expected_mean=Q(v4,4)+(j+(s-b)*Q(j+1,b+2))/s
    return Q((K+2*other)**2,3*s)-Q(2,3)*expected_mean

def reference_check():
    widths=(8,16)
    J=len(widths)
    comparisons=0
    nonzero=0
    for ts in clusters():
        s=len(ts)
        for other in [0,5,23]:
            direct=ref=energy=budget=Q()
            # Direct expansion in ordinary windows. P(E_r) cancels p_r.
            for k in widths:
                for u4 in range(1,4*(s-k),2):
                    cells,z=block(ts,u4,k)
                    m=len(cells)
                    if m*m<k or 4*max(Counter(cells).values())<=m:
                        continue
                    budget+=Q(k,2*(s-k))
                    for r in range(m+1):
                        h=cells[min(r,m-1)]
                        b=cells.count(h)
                        j=r-left(cells,h)
                        K=left(ts,Q(u4,2))+r
                        e=error(s,u4+4*h,b,j,other,K)
                        direct+=4*z*gamma(k,m,r)*e/(2*(s-k)*J)
            # Reference experiment integrates first over the shared physical
            # position and then the uniform count of high levels in that cell.
            for v4 in range(1,4*(s-1),2):
                before=left(ts,Q(v4,2))
                b=left(ts,Q(v4+4,2))-before
                if not b:
                    continue
                for j in range(b+1):
                    K=before+j
                    e=error(s,v4,b,j,other,K)
                    F=Q()
                    for k in widths:
                        for h in range(k):
                            u4=v4-4*h
                            if not 0<u4<4*(s-k):
                                continue
                            cells,z=block(ts,u4,k)
                            m=len(cells)
                            if m*m<k or 4*max(Counter(cells).values())<=m:
                                continue
                            r=K-left(ts,Q(u4,2))
                            if cells[min(r,m-1)]!=h:
                                continue
                            assert b==cells.count(h)
                            F+=Q(s-1,s-k)*4*z*gamma(k,m,r)*(b+1)
                    ref+=F*e/(2*(s-1)*(b+1)*J)
                    energy+=F**2/(2*(s-1)*(b+1))
            assert ref==direct, (direct,ref)
            assert energy<=128*budget
            nonzero+=int(ref!=0)
            comparisons+=1
    assert nonzero>0
    print('shared-reference equalities',comparisons,'nonzero',nonzero)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    subdivision()
    finite_difference()
    reference_check()
