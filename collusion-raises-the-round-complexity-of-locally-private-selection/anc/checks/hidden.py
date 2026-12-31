"""Stress the actual integer prefix schedule in log coordinates. No probability simulation."""
from math import ceil, log2, log
from collections import Counter
if not __debug__: raise RuntimeError("Assertions required")
counts=Counter()
worst=0.
for R in [3,4,5,8,17,128,1023,1024,1025,10**6,10**20,2**1024,2**8192-1]:
    n=(R-1).bit_length()
    x=log2(R)
    for r in range(1,17):
        t=2**(r-1)
        for L in [log(20),5,10,100,10000,10**8]:
            logB=log2(1+log(R)/L)
            for logcost in [2.5,3,5,10,20,40,60,100,x/4,x/2,x*t/(2*t-1),x]:
                root=x/(2*t-1)
                z=(logcost+logB)/t
                if logcost/t>=root:
                    assert log2(1+log(R)/((2*t-1)*L))/(2*t-1)<=logB/t+1e-12
                    counts['pair route']+=1
                    continue
                u=0
                relative=0.
                for j in range(1,r):
                    if u==n: break
                    m=min(n-u,ceil(2**(j-1)*z+j))
                    assert m-u-z<=j+1-j*(j-1)/2+1e-8
                    relative+=2**(m-u-z)*(1+j/L)
                    u+=m
                if u==n:
                    counts['finished early']+=1
                else:
                    assert u+1e-8>=(t-1)*z
                    bill=n-u+1+logcost+logB-x-z
                    assert bill<=2+1e-8
                    relative+=2**bill
                    counts['screened']+=1
                worst=max(worst,relative)
print(dict(counts),sum(counts.values()),'schedules')
print('max normalized proxy cost (omits protocol constants)',worst)
