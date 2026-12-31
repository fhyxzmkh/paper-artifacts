"""Rational certificate for the one-million-report separation in v8.
Python 3.10+ standard library only. Run python -B check_v8_million.py.
All assertions use integers or rationals. Decimal reports are for display.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, comb, isqrt

S = 10**100
def ceildiv(a, b):
    return -((-a)//b)
class Box:
    __slots__ = ('l','h')
    def __init__(self,l,h):
        self.l,self.h=l,h
    def __neg__(self):
        return Box(-self.h,-self.l)
    def __add__(self,y):
        if isinstance(y,int):return Box(self.l+y*S,self.h+y*S)
        return Box(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        if isinstance(y,int):
            a,b=self.l*y,self.h*y
            return Box(min(a,b),max(a,b))
        p=[self.l*y.l,self.h*y.l,self.l*y.h,self.h*y.h]
        return Box(min(p)//S,ceildiv(max(p),S))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,int):
            assert y>0
            return Box(self.l//y,ceildiv(self.h,y))
        assert y.l>0
        return self*Box(S*S//y.h,ceildiv(S*S,y.l))
    def __rtruediv__(self,y):return self**-1*y
    def __pow__(self,n):
        if n==-1:
            assert self.l>0
            return Box(S*S//self.h,ceildiv(S*S,self.l))
        assert n>=0
        out=box(1)
        for _ in range(n):out=out*self
        return out
    def lo(self):return F(self.l,S)
    def hi(self):return F(self.h,S)
    def mid(self):return F(self.l+self.h,2*S)

def box(x):
    r=F(x)*S
    return Box(r.numerator//r.denominator,ceildiv(r.numerator,r.denominator))
def root(x):return Box(isqrt(x.l*S),isqrt(x.h*S)+1)
def atan(n,k):
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))
pi=Box(box(16*atan(5,80)-4*atan(239,81)).l,box(16*atan(5,81)-4*atan(239,80)).h)
b=root(2/pi)
rt=root(box(2))
e,c=box('.012'),box('.038')
q=100*e*e
u=b*e
assert F(72)**401/factorial(401)<F('1e-105')
assert 3**72*2 < 10**36
@lru_cache(None)
def normal_at(X):
    # Enclose Phi and phi at the exact nonnegative rational point X/S.
    # Horner steps round by <=2/S. Error <=2 exp(72)/S + Taylor tail.
    assert 0<=X<=12*S
    x=Box(X,X)
    N=X*X
    D=2*S*S
    f=g=0
    for i in range(400,-1,-1):
        f=S-(N*f)//(D*(i+1))
        g=S//(2*i+1)-(N*g)//(D*(i+1))
    tol=10**37
    return (box('.5')+b*x*Box(g-tol,g+tol)/2,b*Box(f-tol,f+tol)/2)
def normal(x):
    p,f=normal_at(abs(x.l))
    if x.l<0:p=1-p
    # Both functions are 1-Lipschitz.
    w=x.h-x.l
    return Box(p.l-w,p.h+w),Box(f.l-w,f.h+w)

def moments(x,y):
    a,fa=(box(0),box(0)) if x is None else normal(x)
    d,fd=(box(1),box(0)) if y is None else normal(y)
    return d-a,fa-fd,d-a+(x or 0)*fa-(y or 0)*fd
def single(t):
    a=v=0
    r=b-1/c
    for x,y,p,w,h in [(None,t-c,b,1-b*t,1-e),(t-c,box(0),r,-r*t,1-e),
                       (box(0),t+c,r,-r*t,1+e),(t+c,None,b,-1-b*t,1+e)]:
        i,j,k=moments(x,y)
        a+=h*(p*j+w*i)
        v+=h*(p*p*k+2*p*w*j+w*w*i)
    return a,v

def integrand(r,side,split,t,a3,v3):
    w=r+rt*t
    X=side*r
    Y=side*w
    C=1-e*e
    D=2*e*(side+e)
    P,pdf=normal(Y)
    L=C+D*(2*P-1)
    B=rt*b*r
    if not split:
        J=B-2*(2*normal(r)[0]-1)
        return (J+a3)*L*pdf/e,(J*J+2*J*a3+v3)*L*pdf
    h=rt*c
    G=X-h
    H=X+h
    assert G.l>0 and Y.l>G.h and H.l>Y.h
    I=2*normal(G)[0]-1
    J,K,L2=[C*i+D*j for i,j in zip(moments(G,H),moments(G,Y))]
    U=2*(C+D)*I+2*(H*J-K)/h
    W=4*(C+D)*I+2*(H*H*J-2*H*K+L2)/(h*h)
    return (B*L-side*U)*pdf/e,(B*B*L-2*side*B*U+W)*pdf

def coefficients(n,j):
    # Lagrange polynomial for node j/n on the unit interval.
    p=[F(1)]
    for i in range(n+1):
        if i!=j:
            p=[(n*a-i*b)/(j-i) for a,b in zip([0]+p,p+[0])]
    return p
def weights(n):
    w=[sum(x/(k+1) for k,x in enumerate(coefficients(n,j))) for j in range(n+1)]
    assert sum(w)==1
    return [box(x) for x in w]
NQ,NZ=40,20
weights_r=weights(NQ)
def evaluate(z):
    t=u*z
    a3,v3=single(t)
    A=V=0
    l,h=box('.127'),box('1.64')
    zero=-rt*t
    for x,y,s,sp,n in [(-box(10),-h,-1,False,9),(-h,-l,-1,True,2),
             (-l,zero,-1,False,1),(zero,l,1,False,1),
             (l,h,1,True,2),(h,box(10),1,False,9)]:
        delta=(y-x)/n
        assert delta.h<=S and delta.l>0
        for i in range(n):
            for j,w in enumerate(weights_r):
                r=x+delta*(NQ*i+j)/NQ
                a,v=integrand(r,s,sp,t,a3,v3)
                A+=a*(w*delta)
                V+=v*(w*delta)
    assert max(A.h-A.l,V.h-V.l)<S//10**28
    return A.mid(),V.mid()

def polyadd(*ps):
    return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]
def polymul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j]+=x*y
    return a
def bertop(p,ncells):
    # Bernstein coefficients on each equal subinterval of [0,1].
    n=len(p)-1
    for j in range(ncells):
        d=[sum(comb(i,k)*j**(i-k)*p[i]/(ncells**i) for i in range(k,n+1)) for k in range(n+1)]
        for i in range(n+1):
            yield sum(d[k]*comb(i,k)/comb(n,k) for k in range(i+1))
def numerical():
    # Cauchy's estimate, product of distances for equally spaced nodes, and
    # sum of absolute cardinal weights <= 2^N. Tail removed before z interpolation.
    Er=20*10**10*F(factorial(40),40**40*2**41)
    Ez=2*10**12*F(4*45,10*191)**21  # 4.5 / 47.75
    print("r and z interpolation:",float(Er),float(Ez))
    assert Er<F('1e-16') and Ez+2**20*(Er+F('1e-28'))+F('1e-15') < F('1e-8')
    A,B=[F(0)],[F(0)]
    for j in range(NZ+1):
        x,y=evaluate(box(F(9*(j-10),40)))
        basis=coefficients(NZ,j)
        A=polyadd(A,[x*t for t in basis])
        B=polyadd(B,[y*t for t in basis])
    z=[-F(9,4),F(9,2)]
    d=polyadd(z,[-1])
    P=polyadd(polymul([2],polymul(z,A)),B,[F('.7394')],polymul([F('1.457')],d),
              polymul([-F('.025')],polymul(d,d)))
    ma=max(abs(t) for t in bertop(A,64))
    mp=max(bertop(P,64))
    print('Largest absolute A coefficient and signed quadratic residual:',float(ma),float(mp))
    assert ma<F('.734') and mp < -F('5e-5')
    assert F('.739')+F('1e-8')<F('.74') and 6*F('1e-8')<F('1e-5')
def limits(N,k,extra=0,plain=False):
    n=N-3*k
    h=F('.012')**2
    qk=k*h
    s=1/(b.lo()**2*h*n)
    hi=1+s+qk*(-F('.7394')+F('.025')*F('.0112')+qk*F('.74')**2) + (s*F('.02'))**2/F('.12')+F('1e-17')
    m=2*k+1+extra
    a=F('.001')+F('.0002')*k
    J=1-a*a/6+a**4/40-a**6/336
    Q=1-b.lo()*a*(F(2,3)-a*a/15)
    y=h*(Q-b.lo()**2*J**2)+h*h/(6*(1-h))
    if plain:
        return J**2*(1-m*y)+(1-u.hi()**2-m*y)/(u.hi()**2*(N+100))-F('1e-15'),hi
    U=u.hi()**2
    w2=1/(u.lo()**2*J**2*(N+100))
    K=(m+1)*y
    alpha=w2+2*K
    B=y*U*100
    C2=m*b.hi()*h/(a*F('.988')*N)*(m*F('1.025')**2*h+100*U**2)
    assert alpha < 1 and U+K+B < F('.5')
    base=1-(1-alpha)*(m-1)*y-alpha*K-2*root(box(w2*C2)).hi()
    assert base > 0
    lo=J**2*base+(1-U-B)/(U*(N+100))-F('1e-15')
    return lo,hi

def check_bounds():
    # e is width, c is the ramp in the two-batch rule
    assert b.hi() < F('.798') and u.hi()*F('2.25') < F('.022')
    assert (1+e.hi())/(1-e.hi()) < F('1.025')
    assert b.hi()*(1+e.hi())/2 < F('.405')
    assert F('1.64')-rt.hi()*F('.022')>F('1.608')
    assert (1+e.hi())**2*(F('.127')*b.hi()+2*(1-normal(box('1.608'))[0].lo())) < F('.23')
    r=1/c.lo()
    assert 2*(r+4*F('.405')*3)+F('.23')*r < 69
    assert 2*(2*F('3.86')*r+2*F('.8')*13+4*F('.405')*(F('3.86')**2+F('4.86')**2))+8*r < 800
    assert q.hi()*b.hi()*69 < F('.80')
    s=1/(999700*u.lo()**2)
    assert s*(1+F('.02'))<F('.0112')
    assert F('.106')**2>F('.0112') and F('1.006')**2>F('1.0112')
    assert F('.106')+q.hi()*F('.74')<F('.121')
    for R in [0,1]:
        # endpoint test after subtracting the baseline
        coeff=-1-R+q.hi()*(F('1.457')+F('.025')*(1-R)+800*e.hi()*b.hi())
        coeff+=F('.8')*(2*(F('.121')+F('.90')*R)+F('.8')*(1-R))
        assert coeff < -F('.03')
    assert (999700*u.lo()**2*F('1.25')**2)/(2*F('1.025'))>69
    assert 8/(u.lo()**2*F('2.71')**69)<F('1e-21')
    assert 4/(u.lo()**2*F('2.71')**49)<F('1e-15')
    for N,first,last,extra in [(10**6,50,100,1),(10**6,100,100,3),(5*10**6,1,100,0)]:
        checked=[]
        for k in range(first,last+1):
            lo,hi=limits(N,k,extra)
            checked.append((lo-hi,k,lo,hi))
            assert lo>hi
        margin = {50:F(".000019"),100:F(".000037"),1:F(".00000045")}[first]
        assert min(checked)[0] > margin
        print(N,"k =",first,"to",last,"extra",extra,"min gap",float(min(checked)[0]))
    for N,k,extra in [(10**6,100,3),(5*10**6,1,0),(10**6,100,1)]:
        lo,hi=limits(N,k,extra,plain=(extra==1))
        assert lo>hi
        print("normalized upper/lower",N,2*k+1,2*k+1+extra,float(hi),float(lo))
    lo,hi=limits(10**6,100,3)
    assert lo>F('1.000419') and hi<F('1.000383')
    lo,hi=limits(5*10**6,1,0)
    assert lo>F('1.0020756') and hi<F('1.0020753')
    assert limits(10**6,100,1,plain=True)[0]>F('1.000400')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_bounds()
    numerical()
    print('All enclosures passed.')
