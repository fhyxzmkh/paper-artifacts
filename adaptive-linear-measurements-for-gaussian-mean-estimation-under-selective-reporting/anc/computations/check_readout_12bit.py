"""Rational arithmetic for the separate 12-bit readout note.
Assumes the analytic inequalities in v8 and the note. Run python -B check_readout_12bit.py.
"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def exp_minus_upper(x):
    # Positive Taylor terms give a lower bound for exp(x).
    assert x > 0
    return 1 / sum(x**j / factorial(j) for j in range(101))

def atan_partial(z, n):
    return sum(F((-1)**j, (2*j+1)*z**(2*j+1)) for j in range(n))

lo = 16*atan_partial(5, 20) - 4*atan_partial(239, 21)
hi = 16*atan_partial(5, 21) - 4*atan_partial(239, 20)
assert F('3.14159') < lo < hi < F('3.14160')
k, eps, p = 2898, F('.015'), F('.497')
n = 10**6 - 4*k
lam = k*eps**2
y = F('.8')*lam
a = F('.42')
assert 2*y*y/lo < a*a and (2/lo)*eps**2 < F('.012')**2
R = F('.00012876')
assert (2/lo)*eps**2*((1-F('.1929')*y)**2+F('.195')*y*y/lam+F('.0086')) < R
z = F('.03045')*5800*eps**2
assert z < F('.06') and 2*eps**2/hi*(1-(z+F('.52')*z**2)/F('.4142')) > F('.00012921')
assert 4/lo < F('1.274') and 4/lo < F('1.13')**2
assert 1/(1-p) < F('1.411')**2 and F('1.13')*F('.411') < F('.47')
assert 4*p/(lo*F('2.7')*(1-p)**2) < 1
assert 4*p*p/(lo*(1-p)**3) < F('1.6')**2
assert p+2/(lo*213) < F('.5')
assert (1-eps)**4*F('.19404') > F('.182')

# Bad-event probabilities, with phi(8) <= .4 exp(-32).
assert 1/(2*lo) < F('.4')**2
# E exp((U-sqrt(2)mu)^2/4) <= (1+eps)^2 sqrt(2) < exp(.4).
rt = F('1.415')
assert rt**2 > 2 and (1+eps)**2*rt < 1+F('.4')+F('.4')**2/2
terms = [
    2*exp_minus_upper(n*F('.03')**2/9),
    k*(1+eps)**4*F('.1')*exp_minus_upper(F(32)),
    2*exp_minus_upper(2*k*F('.106')**2/F('1.6')**2),
    exp_minus_upper(2*k*F('.092')**2/F('1.274')**2),
    exp_minus_upper(2*k*F('.10')**2/F('1.274')**2),
    exp_minus_upper(F(k,10)),
]
B = sum(terms)
assert B < F('2.2e-11')

# No saturation, no stop on the good event.
assert F(16,4095) < F('.004') and F('.557')**2 > F('.31')
assert k*F('.296')**2 > 213 and rt*(F('.124')+F('.561')) < F('.97')
assert 1+F('.042') < F('1.05') and rt*(1+F('.042')) < F('1.5')
assert 1+a*rt*F('.124') < F('1.08')
v, d = (F('1.05')/4095)**2, F(8,4095)**2
bias = a*F('.8')*F('1.5')*d
V = (F('1.08')**2+a*a)*v + a*a*F('1.5')**2*d/k
assert F('.01135')**2 > R
risk = R+2*F('.01135')*bias+V+bias*bias+4*B
assert risk < F('.000128893') < F('.00012890') < F('.000129') < F('.00012921')
print('PASS 12-bit scalar bounds, conditional on the analytical proof')
for label, value in [('bad probability',B),('bias',bias),('variance',V),('MSE',risk)]:
    print(label, float(value))
