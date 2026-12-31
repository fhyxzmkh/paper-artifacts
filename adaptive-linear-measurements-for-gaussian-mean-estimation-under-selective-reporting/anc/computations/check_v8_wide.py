"""Helpers for finite budget bounds. Standard library only.
Integer verification of the binary risk comparison, pair quota, quantile grid and order
moments. Floating point only proposes grid points and formats diagnostics. Run with assertions enabled.
"""
from statistics import NormalDist
from math import erfc, sqrt, comb
from functools import lru_cache
from check_v8_million import F,box,Box,S,normal,root,factorial
a0=sum(F(1,(2*j+1)*2**(2*j+1)) for j in range(110))
a=Box(box(a0).l,box(a0+F(1,2**219)).h)
Q=lambda x:1-normal(x)[0]
phi=lambda x:normal(x)[1]
p0=phi(box(0))


def power(x,n):
    r=box(1)
    while n:
        if n%2:r*=x
        x*=x
        n//=2
    return r
def fixed_lower(m,H,detail=False):
    h=box(H)/100000
    t=a/h
    c=root(box('.75'))*phi(h)/p0
    M=[box('.5')-Q(t),p0-phi(t)]
    for j in range(2,5):M.append((j-1)*M[-2]-t**(j-1)*phi(t))
    B=[2*c*(M[j]-M[j+1]/t) for j in range(3)]
    B0,B1,B2=B
    C=2*c*(M[2]-2*M[3]/t+M[4]/t**2)
    def tail(l):
        v=t-l
        w=[Q(v),phi(v)-v*Q(v)]
        for j in range(2,7):w.append((j-1)*w[-2]-v*w[-1])
        return [c*h**i*phi(t)/phi(v)*z for i,z in enumerate(w)]
    T,P,U=[tail(l) for l in [box(0),h,-h]]
    A=P[0]+U[0]
    Bx=P[1]-U[1]
    D=Bx/B0
    d=(1-c*(1-2*Q(t))-A)/B0
    k=h*A/B2
    K=h*(A+Bx)/B2
    km=2*h*T[0]/B2
    eps=(d+D)/t+k
    assert 0<km.l and (d-k*t).l>0 and (h-eps).l>0
    assert (km*B1-D*B0).l>0
    z=k*t/4
    assert z.h<S and t.lo()>F("1.25")
    b=D+K*t/4
    e=D+(K-k)*t/4+z*(D+z)+z**3/(1-z*z)
    im=2*T[2]
    ip=P[2]+U[2]+D**2*B0+2*D*K*B1+K**2*C
    I4=P[4]+U[4]+b**4
    I3=P[3]-U[3]+b**3
    rs=h*Bx+eps*(D*B0+K*B1)
    rs2=(t+h)*ip+(P[3]+U[3])/h
    xv=(D*B2+t*t*Bx+2*t*(P[2]-U[2])/h+(P[3]-U[3])/h**2)/2
    y=m*(Bx+k**2*C/(1-z*z))
    X=y+I3/im
    Y=m*ip+I4/im+2*y*I3/im+y*y
    Z=X+3*Y/2
    assert Z.h<S
    curv=sum((-1)**i*Z**i/factorial(i) for i in range(10))
    def J(j,x):
        m0=Q(x)-Q(t)
        m1=phi(x)-phi(t)
        m2=m0+x*phi(x)-t*phi(t)
        return m0-m1/t if j==0 else m1-m2/t
    def inv(x):
        assert (x*x).h<20*S
        f=box(1)
        for i in range(72,0,-1):
            f=1+f*x*x*(2*i-1)/(2*i*(2*i+1))
        return x*f/p0
    assert F(10)**73/factorial(73)*2<F('1e-30')
    V=box(0)
    for i in range(6):
        u=box(i)/4
        v=t if i==5 else box(i+1)/4
        g=c*(D*J(0,u)+K*J(1,u))-U[1]
        w=Box(0,max(P[1].h,g.h))
        V+=2*w*w*(inv(v)+box('1e-28')-inv(u))/c
    v=t-h
    def mass(x):return c*phi(t)*Q(x-h)/phi(v)
    for i in range(96):
        l=t+box(i)/32
        r=l+box(1)/32
        V+=2*h*h*(1-v*Q(r-h)/phi(r-h))**2*(mass(l)-mass(r))
    V+=2*h*h*mass(t+3)
    V=box(V.hi())
    R=2-c+h*h
    W=R*V+(h*root(V)+xv)**2
    gap=curv*im-32*W/27
    assert gap.l>0
    cost0=root(m*V)*(64*rs/27+10*rs2)
    cost1=m*V*(10*rs+46*rs2)**2*ip/(4*gap)
    cost2=32*m*e*e/27
    alpha=1-A+2*T[0]-k*k*C/(2-z*z)
    z1=(2*T[2]+k*k*C/(1-z*z)**2)/alpha
    z2=(2*T[4]+z**4/(1-z*z)**4)/alpha
    z3=(2*T[6]+z**6/(1-z*z)**6)/alpha
    l2=2*T[2]
    l4=m*2*T[4]+3*m*(m-1)*l2*l2
    u6=m*z3+15*m*(m-1)*z1*z2+15*m*(m-1)*(m-2)*z1**3
    B=power(alpha,m)*(1-m*z1/2+5*l4*l4/(24*l4+10*u6))
    risk=h*h*(B-cost0-cost1-cost2)
    if detail:
        for tag,x in zip(("d","k","e","im","ip","rs","rs2","V/im","W/im","curv","gap/im","y","B","cost0","cost1","cost2"),(d,k,e,im,ip,rs,rs2,V/im,W/im,curv,gap/im,y,B,cost0,cost1,cost2)):
            print(tag,float(x.lo()),float(x.hi()))
    assert B.l>0 and risk.l>0 and (gap/im).lo()>F('.149')
    assert 0<im.l<=ip.h and Bx.l>0 and K.l>=k.l
    gain,loss,test={
        12200:('.863199','.000140','.02925'),
        21500:('.870457','.000071','.02693'),
        60000:('.879923','.000022','.023464'),
        125000:('.894317','.000009','.02143'),
        860000:('.901981','.0000011','.017394')}[m]
    assert B.lo()>F(gain) and (cost0+cost1+cost2).hi()<F(loss)
    assert h.lo()**2*(F(gain)-F(loss))>F(test)
    assert risk.lo()>F(test)
    print('fixed',m,H,float(risk.lo()))
    return risk.lo()
# n, k, threshold in millionths, r, alpha*r, maximum blocks, query cap,
# upper bound for the opening probability, Chernoff argument (thousandths)
designs = [
    (7786,15,1350000,30,27,28,12000,'.4541',1049),
    (13190,17,1350000,40,37,28,20000,'.4541',1040),
    (35400,20,1600000,50,46,28,50000,'.3785',1029),
    (74000,22,1800000,100,92,28,100000,'.3189',1014),
    (488000,28,2200000,200,184,28,600000,'.2108',1007),
]
J=16384
D=10**6
L=10**60
scale=10**38
work=10**114
B=J**2
offsets=(0,40000,90000,160000,260000,440000)

def quota(design):
    n,k,C,r,A,s,m,maxopen,tilt=design
    c=box(C)/D
    assert Q(box('.675')).hi()<F('.25')<Q(box('.6744')).lo()
    assert a.hi()/F('1.35')<F('.407')
    # At c=1.35 the maximizer v=c/2+log(2)/c lies in (1.188,1.189).
    a2=sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(50))
    assert F('1.188')<F('.675')+a2/F('1.35')
    assert F('.675')+(a2+F(1,3**99))/F('1.35')<F('1.189')
    assert F('1.5')*(1-Q(box('.943')).hi()-Q(box('1.757')).hi())>F('1.18')
    assert (1-Q(box('.162')).lo())/2+1-Q(box('1.189')).lo()<F('1.166')
    V=0
    for i in range(843):
        l=box(i)/1250
        h=box(i+1)/1250
        V+=2*(Q(l)-Q(h))*(Q(c-l)+Q(c+l))
    p=9*Q(c/root(box(2)))/2-3*V
    assert p.hi()<F(maxopen)
    assert 2*n+s*(r-1)=={7786:16384,13190:27472,35400:72172,74000:150772,488000:981572}[n]
    def power(x,e):
        if e==0:return box(1)
        y=power(x,e//2)
        return y*y*x if e%2 else y*y
    t=box(tilt)/1000
    b=power(1+box(maxopen)*(t-1),n)
    # Cancel the large powers before outward rounding.
    b=box(b.hi()/power(t,m-n).lo())
    mgf=b*power(A/(r-(r-A)*power(t,r-1)),2*k)
    M=2*k+s
    overflow=F(sum(comb(M,i)*A**i*(r-A)**(M-i) for i in range(2*k)),r**M)
    print('screen',n,'open <=',float(p.hi()),'budget',float(mgf.hi()),'reserve',float(overflow))
    assert mgf.hi()<F('2e-8') and overflow<F('1e-10')
    assert 6*n*Q(box(8)).hi()<F('2e-9')
    assert F('1.28')*28-72 < -36
    assert sum(F(128,100)**j/factorial(j) for j in range(8))>F(100,28)
    assert 4*(F('2e-8')+F('2e-9')+F('1e-10')+2*F('2.71')**(-36))<F('1e-7')

@lru_cache(65536)
def tail(x):
    assert 0<x<=8*D
    v=144 if x>5*D else 72
    a,b=x*x,2*D*D
    lo=hi=lower=upper=L
    for j in range(1,v+1):
        lo=lo*a//(b*j)
        hi=-(-hi*a//(b*j))
        p=lo//(2*j+1)
        q=-(-hi//(2*j+1))
        if j%2:
            lower-=q
            upper-=p
        else:
            if j<v:lower+=p
            upper+=q
    assert 0<lower<=upper
    return L//2-(x*(p0.h)*upper + D*S-1)//(D*S),L//2-x*p0.l*lower//(D*S)



Gscale=10**16

@lru_cache(None)
def node(r,A,i):
    # Bernstein polynomial for min(alpha,p), rounded down at i/1000.
    t=A
    assert 0<t<r and 0<=i<=1000
    excess=sum((j-t)*comb(r,j)*i**j*(1000-i)**(r-j) for j in range(t+1,r+1))
    den=r*1000**r
    return (den*i//1000-excess)*Gscale//den

def chord(r,A,p,den):
    i,j=divmod(1000*p,den)
    if i==1000:return node(r,A,1000)
    assert 0<=i<1000
    return (node(r,A,i)*(den-j)+node(r,A,i+1)*j)//den

def survival(l,C,r,A):
    value=0
    levels=[tail(l+d) for d in offsets]+[(0,0)]
    for j,d in enumerate(offsets):
        width=levels[j][0]-levels[j+1][1]
        assert width>0
        value+=width*chord(r,A,2*L-3*tail(l+d-C)[1],2*L)
    return value

def quantiles(i,n,design):
    inv=NormalDist().inv_cdf
    den=n*B
    ai=100*i*i
    if design:
        _,_,C,r,A,*_=design
        low=-inv(r*ai/(den*A))
        for _ in range(20):
            q=[erfc((low+d/D)/sqrt(2))/2 for d in offsets]+[0.]
            weighted=0.
            for j,d in enumerate(offsets):
                p=1-.75*erfc((low+(d-C)/D)/sqrt(2))
                weighted+=(q[j]-q[j+1])*chord(r,A,int(p*10**12),10**12)
            new=-inv(ai*q[0]*Gscale/(den*weighted))
            if abs(low-new)<1e-9:break
            low=new
        l=int(D*low)-2
        assert l>=2000000 and survival(l,C,r,A)*den>=ai*L*Gscale,(i,l)
    else:
        l=int(-D*inv(2*ai/den))-1
        assert l>=2*D and tail(l)[0]*den>=2*L*ai
        A,r=1,2
    h=8*D
    if i>1:
        ap=100*(i-1)**2
        h=int(-D*inv(r*ap/(3*A*den)))+2
        assert h<=8*D and 3*A*tail(h)[1]*den<=r*L*ap,(i,h)
    assert l<h
    return l,h

def power_down(a,b,j):
    if j==1:return work*a//b
    t=power_down(a,b,j//2)
    return t*t*a//(work*b) if j%2 else t*t//work

def caps(a,n,k):
    # Return lower/upper E min(K,k), its square moment, E min(K',k-1).
    if a==0:return (0,0,0,0,0,0)
    den=B*n
    b=den-a
    out=[]
    for sz,rank in [(n,k),(n-1,k-1)]:
        lo=power_down(b,den,sz);hi=lo+2*sz
        w=W=rank*work
        t=T=rank*rank*work
        for j in range(rank):
            w-=(rank-j)*hi; W-=(rank-j)*lo
            t-=(rank*rank-j*j)*hi; T-=(rank*rank-j*j)*lo
            lo=lo*(sz-j)*a//((j+1)*b)
            hi=-(-hi*(sz-j)*a//((j+1)*b))
        for l,r in ([(w,W),(t,T)] if sz==n else [(w,W)]):
            out.extend([l*scale//work,-(-r*scale//work)])
            assert out[-1]-out[-2]<=2
    return out

def maximum(means,moments,n,k):
    # Upper envelope of lines, evaluated at successive moment abscissas.
    # Incorporate rho=k/(n+1-k) only on variances. Adjust each moment
    # using its upper bound, and each subtracted mean using its lower bound.
    h=n+1-k
    moments=[(n+1)*y*scale-k*x*x*B for x,y in zip(means,moments)]
    hull=[]
    for j,(a,b) in enumerate(zip(means,moments)):
        s=-2*a*B*h
        y=b
        assert not hull or hull[-1][0]>s
        while len(hull)>1:
            p,u,_=hull[-2]; q,v,_=hull[-1]
            # For descending slopes the crossings must be decreasing.
            if (y-v)*(p-q)<(v-u)*(q-s):break
            hull.pop()
        hull.append((s,y,j))
    best=(-1,0,0)
    for i,(x,b) in enumerate(zip(means,moments)):
        while len(hull)>1 and hull[-1][0]*x+hull[-1][1]<=hull[-2][0]*x+hull[-2][1]:
            hull.pop()
        p,y,j=hull[-1]
        best=max(best,(p*x+y+b,i,j))
    return best

def upper(n,k,design):
    cells=[]
    prev=caps(0,n,k)
    for i in range(1,J+1):
        a=100*(i-1)**2
        h=100*i**2
        l,r=quantiles(i,n,design)
        assert not cells or l<=cells[-1][0] and r<=cells[-1][1]
        now=caps(h,n,k)
        w=now[0]-prev[1]
        zl=now[4]-prev[5]
        zh=now[5]-prev[4]
        t=now[3]-prev[2]-2*a*zl//B
        assert w>0 and t>=0 and zh>=zl>=0
        cells.append((l,r,w,t,zh,h-a))
        prev=now
    # t and zh are upper bounds, w a lower bound. First and second
    # moments use scales k*D*scale and k^2*D^2*scale*B.
    single=sum(l*w for l,r,w,t,z,dx in cells)
    square=sum(l*l*t for l,r,w,t,z,dx in cells)*B
    suf=sum(l*z for l,r,w,t,z,dx in cells)
    acc=0
    deltas=[]
    switches=0
    for l,r,w,t,z,dx in cells:
        suf-=l*z
        square+=2*dx*l*suf
        deltas.append(((r-l)*w,(r-l)*((r+l)*t*B+2*acc*z+2*dx*suf)))
        acc+=r*dx
        switches=max(switches,(r-l)*dx**2)
    assert suf==0
    means=[single];mom=[square]
    for i,j in deltas:
        means.append(means[-1]+i)
        mom.append(mom[-1]+j)
    # In common units, a second moment is mom*scale, means product is S*S*B.
    best,i,j=maximum(means,mom,n,k)
    v=F(best,4*(n+1-k)*B*(k*D*scale)**2)
    penalty=F(101*switches,100*k*D*B**2)
    assert F(k+4,n+1-k)<F('.01')
    upper=v+penalty+F('1e-7')
    print("cuts, grid, penalty, total",i,j,float(v),float(penalty),float(upper))
    return v,penalty,upper,i,j

def common_bit():
    # Four-point support envelope. All functions are enclosed by rational endpoints.
    q=lambda x:Q(box(x))
    f=lambda x:phi(box(x))
    r1=box('-.795')+2*a/box('.41')
    r2=box('.8305')+2*a/box('.339')
    assert F('1.884')<r1.lo()<r1.hi()<F('1.885') and 4<r2.lo() and r2.hi()<F('4.08')
    assert F(4,1)/F('2.2')-F('.749')/2 > F('1.251')
    assert (Q(r1+box('.59'))/2-3*Q(r1+1)/2).hi()<F('.0004')
    assert (q(3)/2).hi()<F('.001')
    assert (q(2)).lo()>F('.022') and q('1.59').hi()<F('2.5')*q(2).lo()
    assert F('.41')*p0.hi()<F('.165')
    assert F('.0005')-F('.75')*F('.001')+F('.03')*F('.001')*F('2.2')<0
    ratio=f('4.37')/(3*f('4.78'))
    assert F('2.17')<ratio.lo() and ratio.hi()<F('2.2')
    alpha=(f('4.37')-3*f('4.78'))/(3*f('3.119')-f('2.78'))
    assert 0<alpha.lo() and alpha.hi()<F('.03')
    assert q('2.78').hi()<3*q('3.119').lo()
    p,q0=3*q('4.78')/2,q('4.37')/2
    assert (q0-p).hi()<F('2e-6') and q0.lo()>2*p.hi()
    assert (root(q0)-root(p)).hi()<F('.0006159')
    assert (1+F('.41')/F('4.37')+1/F('4.37')**2)**2<2
    assert F('.6159')**2/(1-F('.00101'))<F('.38')
    assert F('1.001')*F('.001')+F('2e-6')<F('.00101')
    assert (F('.001')*F('.708')+F('2e-6')/F('.031'))**2/2<F('3.8e-7')
    assert F('.38')/(1-F('.38')/2000000)<F('.381')
    x=F('.381')
    assert F('.205')**2*(1-x+x*x/2-x**3/6+x**4/24-x**5/120)>F('.0287')
    print('Common private bit: normalized tail Hellinger square <= .38, risk > .0287')

def certificate(design,cut,grid,rounding,threshold):
    if design is None:
        n,k=16000,18
        assert Q(box(2)).lo()/2>F(100,n) and 6*n*Q(box(8)).hi()<F('2e-9')
    else:
        quota(design)
        n,k=design[:2]
        assert k<=28
    v,penalty,total,i,j=upper(n,k,design)
    assert {i,j}=={cut,0}
    assert v<F(grid) and penalty<F(rounding) and total<F(threshold)
    assert F(grid)+F(rounding)+F('1e-7')<F(threshold)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    for m,H in [(12200,18410),(21500,17590),(60000,16330),(125000,15480),(860000,13887)]:
        fixed_lower(m,H)
    common_bit()
    certificate(designs[0],10197,'.029233','.0000048','.02924')
    certificate(designs[1],10959,'.026847','.0000038','.02686')
    certificate(designs[2],12011,'.023451','.0000028','.02346')
    certificate(designs[3],12660,'.021374','.0000024','.02138')
    certificate(designs[4],14441,'.017383','.0000016','.017385')
    certificate(None,11312,'.028373','.0000034','.0284')
    print("All default-width inequalities and grid certificates passed.")
