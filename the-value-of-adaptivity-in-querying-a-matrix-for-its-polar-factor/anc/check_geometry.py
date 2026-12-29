"""Numerical stress tests for deterministic steps in the fixed-space converse."""
import numpy as np
from fractions import Fraction as Q

def check():
    step=Q(1,20)
    assert (1-step)**-2+1 < 3
    assert step*Q(2,5)**2-Q(3,2)*step**2>=Q(1,250)
    rng=np.random.default_rng(782)
    count=0
    def fun(A,f):
        e,u=np.linalg.eigh(A)
        return (u*f(e))@u.T
    for p in (3,5,8,12):
        I=np.eye(p)
        B0=np.eye(p*p)
        for k in (p,p*p//2,p*p-1,p*p):
            for mode in ('dense','rows','cyclic'):
                if mode=='dense':U=np.linalg.qr(rng.normal(size=(p*p,k)))[0].T
                elif mode=='rows':U=B0[:k]
                else:U=B0[[(i%p)*p+(i%p+i//p)%p for i in range(k)]]
                B=U.reshape(k,p,p)
                dl=sum(b@b.T for b in B)/p
                dr=sum(b.T@b for b in B)/p
                S=np.zeros((k,2*p,2*p))
                S[:,:p,p:]=B/np.sqrt(p)
                S[:,p:,:p]=B.transpose(0,2,1)/np.sqrt(p)
                def cov(X):return np.sum(S@X@S,axis=0)
                theta=k/p**2
                I2=np.eye(2*p)
                D=cov(I2)-theta*I2
                assert np.max(abs(D-np.block([[dl,I*0],[I*0,dr]])+theta*I2))<1e-12
                bal=np.sum(D*D)/(2*p)
                if mode=='cyclic' and k%p==0:assert bal<1.e-24
                if mode=='rows' and k%p==0:assert abs(bal-theta*(1-theta)/2)<1e-12
                for t in (1,1.1,1.5,1.95,2):
                    v=2/(t+np.sqrt(t*t+4*theta))
                    def phi(X):
                        return (t*np.trace(X)-np.linalg.slogdet(X)[1]+np.trace(X@cov(X))/2)/(2*p)-1
                    A=v*I2; C=v*(I2-float(step)*D)
                    assert phi(C)<=phi(A)-bal/250+1.e-12
                    for j in range(2):
                        R=rng.normal(size=A.shape)
                        M=.3*I2+R@R.T/(2*p)
                        M12=fun(M,np.sqrt); Minv=np.linalg.inv(M12)
                        T=rng.normal(size=A.shape)
                        P=.3*I2+T@T.T/(2*p)
                        pathmid=M12@fun(Minv@P@Minv,np.sqrt)@M12
                        assert phi(pathmid)<=(phi(M)+phi(P))/2+1.e-10
                        count+=1
    print('midpoint tests:',count,'step tests:',count//2)
if __name__=='__main__':check()
