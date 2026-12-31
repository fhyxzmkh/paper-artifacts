"""Finite comparison of threshold counts and linear queries.
Checks the new scalar margins. The rank envelope itself is inherited from v8.
"""
from fractions import Fraction as F
from math import factorial
if not __debug__: raise RuntimeError("Enable assertions")

def exp_bounds(x,n=120):
    lo=sum(x**j/factorial(j) for j in range(n+1))
    assert n+2>2*x
    return lo,lo+2*x**(n+1)/factorial(n+1)

n,k=488000,28
alpha=F('.92')
d=F('.0002')
x=3-d
# Mills inequalities and .398 < phi(0) < .4.
assert F('.398')**2*2*F('3.142')<1<F('.4')**2*2*F('3.141')
assert F('.398')/exp_bounds(F('4.5'))[1]*F(3,10)>F(100,n)/alpha
assert F('.4')/exp_bounds(x*x/2)[0]/x<F('.0016')
assert (1-F('.0016')/4)*(1+x*d)>1
# Exceptional events. Binomial mean 100, using E exp(-X) and e>2.71.
assert (k-1)+100*(1/F('2.71')-1)<-36
assert 4*(2/exp_bounds(F(36))[0]+6*n*F('.4')/8/exp_bounds(F(32))[0])<F('1e-7')
# Envelopes from Appendix F: S^2=M_*+D_* in the 488000,28 row.
env=F('.017383')+F('.0000016')
assert F('.13186')**2>env
assert 18==300*6*F('.01')
risk=(F('.13186')+d+F('.005'))**2+F('1e-7')
assert risk<F('.0188')<F('.019')
print('PASS thresholds, cost and risk',299+56*5,float(risk))
