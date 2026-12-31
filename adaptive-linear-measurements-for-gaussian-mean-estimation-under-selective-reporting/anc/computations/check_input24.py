"""Rational checks for stored inputs and noisy outputs. No proof of the analytic reductions."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

def exp_neg_upper(x):
    return 1/sum(F(x)**i/factorial(i) for i in range(120))

N, m, k = 10**6, 5800, 2898
n=N-4*k
r=F('1.415')
a=F('.42')
assert r*r>2 and n>990**2 and k>53**2
h=F(20,2**24-1)
s=F(1,500)
tail=2*N*F('1.015')*F('.4')/9*exp_neg_upper(F(81,2))
assert tail<F('3e-13')
# E |Z^2-1| = 4 phi(1) < 1.
assert 2*F('3.14159')*(1+1+F(1,2)+F(1,6))>16
tv=tail+m*h*h/(16*s*s)
lb=F('.00012921')-4*F('.012')**2*tv
assert lb>F('.00012913')
print("PASS stored fixed: input overflow, TV, lower",float(tail),float(tv),float(lb))
# On the original good event, also truncate all readout noises at 8.
bad=F('2.2e-11')+tail+(k+2)*F('.1')*exp_neg_upper(32)
assert bad<F('2.8e-11')
assert F('1.042')+h+8*s/990<F('1.05')
assert 8+2*h+8*s<9
assert 2*h+8*s+F(18,4095)<F('.025')
assert F('.557')**2>F('.31') and k*F('.275')**2>213
assert r*(F('.145')+F('.582')*(1+h))+8*s*F('.582')/53<F('1.05')
assert 1+a*r*F('.145')<F('1.09')
assert r*(1+F('.042')+2*h)<F('1.5')
# T stored minus T continuous, conditionally on the reports before input rounding.
assert 1+a*r*F('.145')+a*(2*F('1.5')+r*(F('.557')+2*h))<3
assert a*(F('.8')*4*F('1.5')+2*r)<4
R=F('.00012876')
assert F('.01135')**2>R
Rin=R+2*F('.01135')*4*h*h+9*h*h
assert Rin<F('.01135')**2
d=F(9,4095)**2+s*s
v=(F('1.05')/4095)**2
b=a*F('.8')*F('1.5')*d
V=F('1.09')**2*(v+s*s/n)+a*a*(v+s*s*F('.582')**2/k+F('1.5')**2*d/k)
ub=Rin+2*F('.01135')*b+b*b+V+4*bad
assert ub<F('.00012896')<F('.000129')<lb
print("PASS adaptive: bad, input increment, upper",float(bad),float(Rin-R),float(ub))
