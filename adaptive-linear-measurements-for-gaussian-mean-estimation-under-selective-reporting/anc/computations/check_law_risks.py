"""Law-specific risk, using a Gaussian Fourier integral and independent pilot.
Python 3 and NumPy. Numerical quadrature is not interval arithmetic.
"""
import csv, math
from pathlib import Path
import numpy as np

N,k=1000000,2898
n=N-4*k
p=.497
eps=.015
b=math.sqrt(2/math.pi)
a=.8*b*k*eps**2
c=math.sqrt(2)*b
f=(1-p)**(-.5)
if not __debug__: raise RuntimeError("Run without -O")

def quadrature(order,cut):
    r,w=np.polynomial.legendre.leggauss(order)
    def segment(l,h):
        x=(l+h)/2+(h-l)*r/2
        v=(h-l)*w/2*np.exp(-x*x/2)/math.sqrt(2*math.pi)
        return x,v
    t,wt=segment(0.,cut)
    # Integrate positive and negative magnitudes, splitting at the change in tilt.
    def prepare(h):
        ranges=[(0.,h),(h,cut)] if h else [(0.,cut)]
        x,w0=map(np.concatenate,zip(*(segment(*lr) for lr in ranges)))
        signs=np.where(x<h,-1.,1.)
        X=np.r_[x,-x]
        W=np.r_[w0,w0]
        L=np.r_[signs,-signs]
        assert abs(W.sum()-1)<5e-13
        # F_m = E[e^{-m p D^2/(2(1-p))} (1,U,U^2)].
        # Introduce an independent N(0,1) and integrate the complex phase.
        terms=[]
        for m in (1,2):
            s=t*math.sqrt(m*p/(1-p))
            E=np.exp(1j*np.outer(s*math.sqrt(p),X))
            H=np.exp(1j*np.outer(s*math.sqrt(.5-p),X))
            # Precompute affine dependence of each single-coordinate moment.
            cols=np.array([W,W*L,W*X,W*X*L,W*X**2,W*X**2*L]).T
            terms.append((E@cols,H@cols[:,:2]))
        def risk(rho):
            v=eps*rho
            nu=v*b*(2*math.exp(-h*h/2)-1)
            T=[np.array([1.,math.sqrt(2)*nu,1+nu*nu])]
            for E,H in terms:
                z,j,l=(E[:,::2]+v*E[:,1::2]).T
                y=H[:,0]+v*H[:,1]
                T.append(np.array([abs(z)**2,math.sqrt(2)*(j*z.conj()).real,
                                   (l*z.conj()).real+abs(j)**2])@(2*wt*abs(y)**2))
            T0,T1,T2=T
            ew,ewu,_=c*(T0-f*T1)
            ew2,ew2u,ew2u2=c*c*(T0-2*f*T1+f*f*T2)
            ez=ewu-math.sqrt(2)*nu*ew
            ez2=ew2u2-2*math.sqrt(2)*nu*ew2u+2*nu*nu*ew2
            mean=nu+a*ez
            var=a*a*(ez2-ez*ez)/k+(1-nu*nu)/n*((1-math.sqrt(2)*a*ew)**2+2*a*a*(ew2-ew*ew)/k)
            avg=nu*nu+(1-nu*nu)/N
            return np.array([avg,mean**2+var,mean,var,ew,ew2])
        return risk
    return prepare

def main():
    laws=[(0.,0.),(.25,0.),(.5,0.),(.75,0.),(.9,0.),(1.,0.),(1.,1.25),(1.,2.4)]
    rows=[]
    for order,cut in [(112,11.),(192,13.)]:
        make=quadrature(order,cut)
        calc={h:make(h) for h in sorted({h for _,h in laws})}
        vals=np.array([calc[h](rho) for rho,h in laws])
        g=calc[0.]
        I=c*c*((1-p*p)**(-.5)-1)
        assert abs(g(0)[5]-I)<1e-11
        assert abs(g(0)[1]-(1/n+a*a*I*(1+2/n)/k))<1e-15
        assert np.max(np.abs(g(1.)[:2]-g(-1.)[:2]))<1e-14
        lo,hi=0.,1.
        for _ in range(60):
            x=(lo+hi)/2
            avg,risk=g(x)[:2]
            if avg>risk:hi=x
            else:lo=x
        print("orders, cutoff, numerical crossing",order,cut,x)
        rows.append(vals)
    gap=np.max(abs(rows[0][:,:2]-rows[1][:,:2]))
    assert gap<1e-13
    print("max risk discrepancy",gap)
    # Clipping and stopping: P is pilot, U_j=pair average scaled by sqrt(2).
    assert .05*(1+a*math.sqrt(2)*1.13)+a*1.13*1.8<1
    assert n*.03**2/9>98 and k*(1.8-math.log(2*math.exp(.5)*(1+eps)**2))>98
    assert 8*(1.67**4+.48**4)*3*(1+eps)**2<200
    # Original gate uses only E[w^2]>.182 and 0<=w^2<=1.274.
    pstop=math.exp(-2*k*((.182-213/k)/1.274)**2)
    assert pstop+math.sqrt(200*3*math.exp(-98))<1e-16
    print("stop bound",pstop)
    with Path("law_risks.csv").open("w",newline="",encoding="ascii") as out:
        wr=csv.writer(out)
        wr.writerow(["rho","h","mean_mse","weighted_mse","weighted_bias","weighted_variance","Ew","Ew2","weighted_over_mean"])
        for (rho,h),x in zip(laws,rows[-1]):
            wr.writerow([rho,h,*x,x[1]/x[0]])
            print(rho,h,"%.6f %.6f %.5f"%(x[0]*1e6,x[1]*1e6,x[1]/x[0]))
if __name__=="__main__":
    main()
