"""Rational witnesses for a growing moment order. Standard library only."""
from math import comb, prod, factorial
from pathlib import Path
from fractions import Fraction as F
import csv

def construct(T,h,b,step):
    # mu=b/T. All per-word densities have common denominator 7*T**T times a grid factor.
    scale=step**h*factorial(h)
    den=scale*7*T**T
    idx=range(T+1)
    w=[comb(T,i) for i in idx]
    raw=[scale*7*(T-b)**i*(T+b)**(T-i) for i in idx]
    q=[max(den//7,min(den*7,z)) for z in raw]
    nodes=list(range(T//2-step*(h//2),T//2+step*(h//2)+1,step))
    assert len(nodes)==h+1 and nodes[0]>=0 and nodes[-1]<=T
    # Repair clipped masses by interpolating evaluation at clipped layers.
    diff=[w[i]*(raw[i]-q[i]) for i in idx]
    if any(diff[i] for i in nodes):return
    rem=[(i,d*prod(i-x for x in nodes)) for i,d in enumerate(diff) if d]
    mass=[q[i]*w[i] for i in idx]
    for x in nodes:
        adj=F(sum(z//(i-x) for i,z in rem),prod(x-y for y in nodes if x!=y))
        assert adj.denominator==1
        mass[x]+=adj.numerator
        if not w[x]*(den//7)<=mass[x]<=w[x]*den*7:return
    errors=[z-a*c for z,a,c in zip(mass,w,raw)]
    assert sum(mass)==den*2**T
    # Recheck every moment independently of the interpolation formula.
    for j in range(h+1):
        assert sum(z*i**j for i,z in enumerate(errors))==0
    assert any(errors)
    # Bound squared residual norm via L1 times maximum absolute difference.
    upper=F(sum(map(abs,errors)),den*2**T)*max(F(abs(e),c*den) for e,c in zip(errors,w))
    return upper

def row(h):
    T=32*h
    b,step=6,6
    bound=construct(T,h,b,step)
    assert bound is not None
    n=T*T
    # Binomial lower tail <= exp(-(n-1)/56) <= 2^-floor((n-1)/56).
    d2=n*n*bound*(F(1,2**((n-1)//56))+F(14,n-1)**(h+1))
    bits=(d2.denominator.bit_length()-d2.numerator.bit_length())//2
    while d2>F(1,2**(2*bits)):bits-=1
    while d2<=F(1,2**(2*bits+2)):bits+=1
    v=F(T*T-b*b,4*n*b*b)
    # mu_0 = tanh(2/T) < 2/T. Compare to exact equality's unbiased MSE.
    rel=v/F(T*T-4,16*n)
    # van Trees for exact equality, using pi^2<10 and 4/(1-4/T^2)<4.01.
    assert b==6 and step==6 and T>=128
    assert F(4*T*T,T*T-4)<F(401,100)
    assert F(1401,100)*F(267,1000)**2<1
    lower=(F(267,1000)-F(1,T))**2/4
    assert lower>2*v
    return dict(minimax_zero_lower=float(lower),n=n,T=T,h=h,b=b,spacing=step,leakage_bits=bits,variance=float(v),ratio_upper=float(rel))

if __name__=='__main__':
    out=[]
    for h in (4,8,16,32,64):
        out.append(row(h))
        print(out[-1],flush=True)
    with (Path(__file__).parent/'exact.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
