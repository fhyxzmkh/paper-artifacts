"""Integer certificates for a continuous range of two-batch savings in the preprint.
Run python -B P1_budget_band.py [workers] from this directory. No third-party packages.
Uses the same normal and grid enclosures as check_v8_wide, the general
fixed-path calculation below, and the prefix/suffix method of P0_budget_check.
Floating point only proposes grid nodes. Checks use integers or fractions.
"""
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import comb
import sys
import check_v8_wide as cert
from check_v8_wide import F, box, Box, S, normal, root, factorial, Q, phi, p0, a, power

# columns: pairs/1000, k, 100c, r, 100000p*, 10000(t-1), m, 100000h.
# M=5m/4. alpha=23/25. The rows are in descending order of budget.
ROWS = [tuple(map(int, line.split())) for line in """
497 28 220 200 21055 66 606900 13982 
440 28 220 200 21055 66 537900 14076
390 28 215 200 22291 66 482200 14162
350 28 215 200 22291 66 433200 14247
310 27 210 150 23565 88 387000 14339
280 26 205 150 24875 89 353500 14414
255 26 205 150 24875 90 322300 14491
230 26 200 150 26218 90 294200 14569
210 26 200 150 26218 90 268900 14646
193 26 200 150 26218 91 247400 14719
178 25 195 125 27592 108 230300 14782
165 25 195 125 27592 108 213700 14849
153 25 195 125 27592 110 198400 14916
142 24 190 100 28994 135 185700 14977
134 24 190 100 28994 136 175400 15030
126 24 190 100 28994 135 165100 15086
119 24 190 100 28994 136 156000 15139
113 24 190 100 28994 136 148300 15187
107 23 185 100 30423 137 142000 15229
102 23 185 100 30423 139 135500 15274
98 23 185 100 30423 139 130300 15312
94 23 185 100 30423 140 125000 15353
91 23 185 100 30423 140 121100 15384
88 23 180 100 31874 140 118500 15405
85 23 180 100 31874 138 114500 15440
83 23 180 100 31874 139 111900 15462
81 23 180 100 31874 139 109300 15486
79 23 180 100 31874 139 106600 15511
77 23 180 100 31874 139 104000 15536
76 23 180 100 31874 140 102700 15549
75 23 180 100 31874 140 101300 15563
74 23 180 100 31874 139 100000 15576
""".strip().splitlines()]


def fixed_lower(m,H):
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
    assert B.l>0 and risk.l>0 and (gap/im).lo()>F('.149')
    assert 0<im.l<=ip.h and Bx.l>0 and K.l>=k.l
    return risk.lo()


@lru_cache(None)
def opening(C):
    c=box(C)/100
    assert c.lo() >= F('1.35')
    assert Q(box('.675')).hi() < F('.25') < Q(box('.6744')).lo()
    v=box(0)
    for i in range(843):
        l=box(i)/1250
        w=box(i+1)/1250
        v+=2*(Q(l)-Q(w))*(Q(c-l)+Q(c+l))
    # Tabulated-width check of the outer support comparison.
    d=box('.407')
    limit=3*(Q(c-d)+Q(c+d))
    for i in range(108):
        assert (Q(c-box(i)/40)+2*Q(box(i+1)/40)).lo()>limit.hi()
    assert Q(c-box('2.7')).lo()>limit.hi()
    return (9*Q(c/root(box(2)))/2-3*v).hi()


def verify_quota(n,k,C,r,P,j,m):
    assert 1 <= k <= 28 and r % 25 == 0 and 0 < j and 0 < P < 100000
    assert 2*n+28*(r-1) <= 1000000 and n < m < 2*n
    assert opening(C) < F(P,100000)
    base=box(10000+j)/10000
    den=25-2*power(base,r-1)
    assert den.l > 0
    mgf=power(1+P*(base-1)/100000,n)
    # Divide the two very large powers before returning to fixed precision.
    bound=box(mgf.hi()/power(base,m-n).lo())*power(23/den,2*k)
    b=2*k+28
    failure=F(sum(comb(b,i)*23**i*2**(b-i) for i in range(2*k)),25**b)
    assert failure < F('1e-10') and bound.hi() < F('2e-8')
    assert 6*n*Q(box(8)).hi() < F('2e-9')
    assert 4*(failure+bound.hi()+6*n*Q(box(8)).hi()+2*F('2.71')**(-36)) < F('1e-7')


def grid_bound(design):
    n, k = design[:2]
    J, B, D, scale = cert.J, cert.B, cert.D, cert.scale
    assert J == 16384 and B == J**2
    prev = cert.caps(0, n, k)
    cells = []
    penalty = 0
    for i in range(1, J + 1):
        x, y = 100*(i-1)**2, 100*i**2
        l, h = cert.quantiles(i, n, design)
        assert 2*D <= l <= h <= 8*D
        if cells:
            assert l <= cells[-1][0] and h <= cells[-1][1]
        now = cert.caps(y, n, k)
        w = now[0] - prev[1]
        zl, zh = now[4] - prev[5], now[5] - prev[4]
        # Keep the diagonal second moment in units 1/(B*scale).
        t = B*(now[3]-prev[2]) - 2*x*zl
        assert w >= 0 and zh >= zl >= 0 and t >= 0
        cells.append((l, h, y-x, w, zh, t))
        penalty = max(penalty, (h-l)*(y-x)**2)
        prev = now

    # Suffix of lows, with later cells contributing through their delta Z.
    suffix = [(0, 0, 0)]
    for l, h, dx, w, z, t in reversed(cells):
        m, q, s = suffix[-1]
        suffix.append((m+l*w, q+l*l*t+2*l*dx*s, s+l*z))
    suffix.reverse()
    # Prefix of highs, with earlier cells contributing through delta x.
    a = b = p = 0
    H = n+1-k
    unit = k*D*scale
    denom = H*B*unit**2
    maxvar = maxf = maxg = 0
    for j, (m, q, s) in enumerate(suffix):
        mean = a+m
        second = (b+q+2*p*s)*scale
        if j == 0:
            origin = mean
        d = mean-origin
        assert d >= 0
        var = (n+1)*(second-B*mean**2)
        f = var + H*B*d*d
        maxvar = max(maxvar, var)
        maxf = max(maxf, f)
        maxg = max(maxg, 5*f-2*d*H*B*unit)
        if j < J:
            l, h, dx, w, z, t = cells[j]
            a += h*w
            b += h*h*t + 2*h*z*p
            p += h*dx
    bound = max(F(2*maxvar, denom)+F(1,25),
                F(5*maxf+maxg, 5*denom))/4
    assert F(k+4,H) < F('.01')
    rounding = F(101*penalty,100*k*D*B**2)
    return bound, rounding



STRONG = [tuple(map(int, line.split())) for line in """
497 28 220 200 21055 66 606900 13881
491 28 220 200 21055 66 599700 13890
485 28 220 200 21055 66 592400 13899
479 28 220 200 21055 66 585100 13908
473 28 220 200 21055 66 577900 13918
467 28 220 200 21055 66 570600 13927
462 28 220 200 21055 66 564600 13935
457 28 220 200 21055 66 558500 13944
452 28 220 200 21055 66 552400 13952
447 28 220 200 21055 66 546400 13960
443 28 220 200 21055 66 541500 13967
439 28 220 200 21055 66 536700 13974
435 28 220 200 21055 66 531900 13981
""".strip().splitlines()]


def verify(row):
    N,k,C,r,P,j,m,H=row
    n=1000*N
    assert m%4==0
    verify_quota(n,k,C,r,P,j,m)
    M=(10*m+6)//7 if row in STRONG else 5*m//4
    lower=fixed_lower(M,H)
    design=(n,k,C*10000,r,23*r//25,28,m,F(P,100000),j)
    grid, penalty=grid_bound(design)
    upper=grid+penalty+F('1e-7')
    U=-(-upper*10**6//1)
    L=lower*10**6//1
    assert upper*10**6 < U < L < lower*10**6
    print('row',N,m,H,U,L,flush=True)
    return m,U,L


def equal(row):
    m,H=row[-2:]
    lower=fixed_lower(m,1013*H//1000)
    bound=lower*10**6//1
    assert bound < lower*10**6
    return bound


def coverage(rows, bounds, same):
    assert len(rows)==len(bounds)==len(same)
    for row,(m,U,L),E in zip(rows,bounds,same):
        assert row[-2]==m and U<L
        print(*row,U,L,E)
    if rows==ROWS:
        assert bounds[-1][0]<=100000 and bounds[0][0]>=600000
        assert bounds[0][1]<=17360 and bounds[-1][2]>=21440
    else:
        assert rows==STRONG
        assert bounds[-1][0]<=532000 and bounds[0][0]>=600000
        assert bounds[0][1]<=17360 and bounds[-1][2]>=17600
    for (m,u,l),(m1,u1,l1),E in zip(bounds,bounds[1:],same):
        assert m>m1 and u < u1 <= l < l1, (m,u,l,m1,u1,l1)
        if rows==ROWS:
            assert 125*u1 < 122*E, (m,m1,u1,E)
    check_paper(rows,bounds,same)
    print('PASS: continuous targets and budgets, rows =',len(rows))


def check_paper(rows, bounds, same):
    """Cross-check the printed millionths, parameters and step functions."""
    import re
    root = Path(__file__).parent
    printed = [tuple(map(int, line.split(','))) for line in
               (root / 'table2.csv').read_text(encoding='ascii').splitlines()[1:]]
    assert len(printed) == len(ROWS)+len(STRONG)
    offset = 0 if rows == ROWS else len(ROWS)
    for i, (row, (_, u, l), e) in enumerate(zip(rows, bounds, same)):
        assert printed[offset+i] == row+(u, l, e)
    if rows != ROWS:
        return
    fig = (root / 'figure1.txt').read_text(encoding='utf8')
    for key, kind in [('ink', 'fixed'), ('accent', 'search')]:
        line, = [s for s in fig.splitlines() if s.startswith(r'\draw['+key+',very thick]')]
        plotted = [(1000*F(x), int(y)+17000) for x, y in re.findall(r'\(([\d.]+),(\d+)\)',line)]
        expected = []
        for i in range(len(rows)-1, 0, -1):
            y = same[i-1] if kind == 'fixed' else bounds[i][1]
            expected.extend([(bounds[i][0],y), (min(600000,bounds[i-1][0]),y)])
        assert plotted == expected, kind


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    mode=sys.argv[2] if len(sys.argv)>2 else 'all'
    assert mode in ('all','20','30')
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
        for rows,kind in ((ROWS,'20'),(STRONG,'30')):
            if mode not in ('all',kind):
                continue
            bounds=list(pool.map(verify,rows))
            same=list(pool.map(equal,rows)) if kind=='20' else [0]*len(rows)
            print('n/1000 k 100c r p5 j m h5 U6 L6 E6')
            coverage(rows,bounds,same)


if __name__=='__main__':
    main()
