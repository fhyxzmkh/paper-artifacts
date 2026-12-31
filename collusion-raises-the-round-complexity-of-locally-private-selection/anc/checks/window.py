"""Integer and rational checks of the near-threshold exponents.
For the exponent LP write c for the maximum overhead exponent. If there
are R^u active names, any equal-size split can merge at most R^(1+c-u)
children per parent at the budget. The DP below tries every split on
an exponent grid, with the option of a terminal coordinate screen.
"""
from fractions import Fraction as F
from functools import cache
from math import log,ceil,lcm
from itertools import product
if not __debug__: raise RuntimeError('Enable assertions')

def rate(r,a):
    return min(F(1,2**r-1),2*a/(2**(r-1)))

def best_grid(d,r,a):
    @cache
    def cost(j,n):
        if n==0:return 0
        # costs measured in units of 1/d in the exponent, including the base 1
        if j==1:return min(n+2*a,2*n)
        return min([n+2*a]+[max(n+m,cost(j-1,n-m)) for m in range(n+1)])
    return cost(r,d)

num=0
rounded=0
for r in range(1,6):
    d=(2**r-1)*2**(r-1)
    for b in sorted({1,2,3,5,8,11,13,15,19,21,27,31,51}):
        num+=1
        a=F(b,2**(r-1))
        target=1+rate(r,a)
        coarse=best_grid(d,r,int(d*a))
        assert coarse==ceil(d*target)
        rounded+=int(coarse!=d*target)
        fine=lcm(target.denominator,a.denominator)
        assert F(best_grid(fine,r,int(fine*a)),fine)==target
print('Exact grid DP exponent checks:',num)
print('Integer-rounded optima on the original mesh:',rounded, 'of',num)
print('DP is limited to block merges and a possible final screen.')

# Lower-bound floors tested on exact R, q and integer sizes, independent of logs.
count=0
for r,q,scale in product(range(1,10),[4,5,9,16],[1,2,5]):
    R=scale*q**(2**r-1)+2
    # Choose g so q is set by the gap term, using g^2=q^(-2^(r-1)).
    g2=F(1,q**(2**(r-1)))
    sizes=[4**j*R//q**(2**j-1) for j in range(r+1)]
    assert sizes[-1]>=4**r and 4*sizes[-2]**2>=R
    for j,(n,k) in enumerate(zip(sizes,sizes[1:]),1):
        assert 1<=k<=n
        assert F(k,n*n)*R*q<=F(4)**(3-j)
        assert g2*R*q/n<=2
        count+=1
print('Lower schedule transitions checked:',count)

count=0
for n,r,b in product(range(2,181),range(1,10),[1,3,7,11,23,40,63]):
    # R=2^n and a=b/128. Stay in the hybrid branch.
    a=F(b,128)
    if rate(r,a)==F(1,2**r-1):continue
    h=n*rate(r,a)
    u=0
    for j in range(1,r):
        m=min(n-u,ceil(2**(j-1)*h+j))
        assert m-u<=h+j+1-F(j*(j-1),2)
        u+=m
        if u==n:break
    if u<n:
        assert n-u+1+2*a*n<=n+h+2
    count+=1
print('Hybrid integer cost bounds checked:',count)

# Floor and roster margin, without ever simulating the extremely rare overflow.
count=0
Bstar=F(3,5)
d1=F(9,20)
K=4*(1+Bstar)**2
for H,b,L in product([10**5,10**6,10**9,10**12],[F(9,40),F(1,3),F(9,20),F(1,2),Bstar],[3,20,100,1000]):
    B=int(H*b)
    N=H+B
    d=float(min(b,d1))-float(K)*(L/N)**.5
    if d<d1/4:continue
    assert B-N*d/(1+d)>=3*(N*L)**.5
    assert .5*(L-log(1.01))-log(2)>L/4
    count+=1
print('Cap checks:',count)
print('Two-batch exponents for a = 1/12, 1/4, 1/3, 1/2:',
      *(str(1+rate(2,a)) for a in (F(1,12),F(1,4),F(1,3),F(1,2))))
print('No finite experiment certifies the minimax theorem.')
