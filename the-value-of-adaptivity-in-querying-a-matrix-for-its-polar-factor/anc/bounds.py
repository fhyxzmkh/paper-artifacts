import itertools, numpy as np
from scipy.integrate import quad
from fractions import Fraction as Q
from math import factorial

def bounds():
    def atan(x,n):return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    def sin(x,n):return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(n))
    def cos(x,n):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(n))
    pi0,pi1=Q('3.1415926535'),Q('3.1415926536')
    assert pi0<16*atan(Q(1,5),12)-4*atan(Q(1,239),5)
    assert 16*atan(Q(1,5),13)-4*atan(Q(1,239),6)<pi1
    a,b=Q('.81337'),Q('.81338')
    assert a-sin(2*a,10)/2<pi0/10 and b-sin(2*b,11)/2>pi1/10
    l=Q('.97')
    assert 2*cos(b,10)**2>l*l and cos(b,10)>0
    z=sin(b,11)/(3*cos(b,10))
    assert 0<z<1
    assert 20/pi0*(Q(3,2)*atan(z,15)-a/2)<Q('.65')
    r=Q('.1')
    upper=Q(2,27)+Q(1,4)*(Q('.65')-Q(4,9))+3*pi1*r*(1+r/l**2)/(64*l**3)
    assert upper<Q('.144')<3*pi0/64
    print("rational upper",float(upper),"orthogonal lower",float(3*pi0/64),flush=True)
    def fun(x):
        s=x*x
        return (1+s)*(1-3*s+s*s/4)/(1+s/2)**4
    val=quad(fun,0,1,epsabs=1.e-13,epsrel=1.e-13)[0]
    assert abs(val-16/81)<1.e-13
    from numpy.polynomial import Polynomial
    x=Polynomial([0,1])
    num=-12*x**5+4*x**3+24*x
    den=3*(2+x**2)**3
    assert np.max(abs((num.deriv()*den-den.deriv()*num-144*(2+x**2)**2*(1+x*x)*(1-3*x*x+x**4/4)).coef))<1.e-12
    # Check the inverse-dot integral identity for two possibly distinct edges.
    for d,e in itertools.product([.97,1.1,1.3,np.sqrt(2)],repeat=2):
        def inv(l,v):
            g=2/(np.sqrt(l*l+4)+l)
            return 1/(l+g/2+1j*v)
        v=quad(lambda l:np.real(inv(l,d)*inv(l,e)),0,np.inf)[0]
        bound=16/81+2/3*(.5/(.25+d*d)+.5/(.25+e*e)-4/9)
        assert v<=bound+1.e-11


if __name__=="__main__":bounds()
