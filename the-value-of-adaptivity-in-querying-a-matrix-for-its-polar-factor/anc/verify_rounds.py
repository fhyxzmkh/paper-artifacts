"""Finite checks for the batch arguments. No asymptotic theorem is assumed."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[k]='1'
import itertools as it
import numpy as np

def check_budgets():
    count=0
    for p in range(2,241):
        for t in range(1,p):
            # use u=t/p or just below the next breakpoint (exact rationals)
            for a,b in [(t,p),(2*t+1,2*p)]:
                h=b//a
                m=min(t//4,(p-t)//h)
                n=p-h*m
                assert h*t<=p and t<=n and h*m*t+n*t==p*t<=a*p*p//b
                for B in (2,9,16,49):
                    r=p
                    step=int(min(.5,B**(-.5))*t)
                    for _ in range(B):
                        if r<2*t:break
                        k=r//t
                        assert k*t<=r and 2*k*t>=r and k*step<=r
                        r-=k*step
                    assert (p-r)*t<=p*t
                count+=1
    print('integer schedules',count)

def check_identity():
    # Four nodes integrate the degree-six polynomials exactly up to roundoff.
    q,w=np.polynomial.hermite_e.hermegauss(4)
    w=w/np.sqrt(2*np.pi)
    rng=np.random.default_rng(718325)
    cases=0
    points=0
    for p,r in it.product((3,4,6,8),range(1,5)):
        idx=np.array(list(it.product(range(4),repeat=r)))
        pr=w[idx].prod(axis=1)
        for kind in range(4):
            H=rng.normal(size=(r,p,p))
            if kind==1:H-=H.transpose(0,2,1).copy()
            if kind==2:H[:,1:]*=.03
            if kind==3:H[:,:,1:]*=.03
            H*=np.sqrt(.94*p)/np.linalg.norm(H)
            cov=H.reshape(r,-1).T@H.reshape(r,-1)
            u=min(.8,.95/(p*np.linalg.norm(cov,2)))
            def cut(L):
                v,U=np.linalg.eigh(L)
                A=U[:,v<=2]
                return A@A.T
            P=cut(np.einsum('rij,rkj->ik',H,H))
            Q=cut(np.einsum('rij,rik->jk',H,H))
            M=P@H@Q
            T=np.einsum('nr,rij->nij',q[idx],M)
            L=np.einsum('rij,rkj->ik',M,M)
            R=np.einsum('rij,rik->jk',M,M)
            K=np.einsum('ria,rjb->iajb',M,M)
            G=T.transpose(0,2,1)@T
            S=G-R
            # The cubic majorant is a polynomial of degree six. Absolute
            # spectral moments are compared pointwise, never integrated as
            # polynomials. The rule also checks the exact mean cancellation.
            def tr(B):
                return np.trace(B,axis1=-2,axis2=-1)
            major=tr(S@S@(G+R))
            cubic=tr(G@G@G)
            cross=tr(G@G@R)
            np.testing.assert_allclose(major,cubic+tr(R@R@R)-cross-tr(R@R@G),
                                       rtol=1e-10,atol=1e-10)
            assert np.all(np.sum(np.abs(np.linalg.eigvalsh(S))**3,axis=1)<=major+1e-8)
            np.testing.assert_allclose(pr@major,pr@(cubic-cross),rtol=1e-10,atol=1e-10)
            assert pr@major<=pr@cubic+1e-9
            # Deterministic pair inequality on two noncommuting dilations.
            T2=np.roll(T,1,axis=0)
            def dilate(B):
                O=np.zeros_like(B)
                return np.concatenate([np.concatenate([O,B],axis=2),
                                       np.concatenate([B.transpose(0,2,1),O],axis=2)],axis=1)
            X,U=dilate(T),dilate(T2)
            pw=np.linalg.matrix_power
            for k,b in [(4,6),(6,30)]:
                lhs=tr(pw(X+U,k))+tr(pw(X-U,k))
                rhs=2*tr(pw(X,k)+pw(U,k))+b*tr(pw(X,k-2)@U@U+pw(U,k-2)@X@X)
                assert np.all(lhs<=rhs+1e-8+1e-11*np.abs(rhs))
            actual=pr@np.sum(S*S,axis=(1,2))
            formula=np.sum(L*L)+np.sum(K*K.transpose(0,3,2,1))
            assert abs(actual-formula)<1e-10
            assert actual>=np.trace(L)**2/p-1/u-1e-10
            assert pr@np.sum(np.linalg.svd(T,compute_uv=False)**6,axis=1)<=120*p+1e-9
            A=rng.normal(size=(p,p))/np.sqrt(p)
            Z=np.einsum('nr,rij->nij',q[idx],H)
            Y=A+Z
            Yn=A-Z
            np.testing.assert_allclose((Y.transpose(0,2,1)@Y+Yn.transpose(0,2,1)@Yn)/2,
                                       A.T@A+Z.transpose(0,2,1)@Z,atol=1e-10)
            # These checks concern the finite symmetric atom law itself.
            # Absolute singular values need not be integrated exactly for a
            # Gaussian by this rule. No Gaussian first moment is asserted.
            vals=np.linalg.svd(Y,compute_uv=False)
            d=np.sqrt(pr@np.sum((vals-1)**2,axis=1)/p)
            D=pr@np.sum(np.abs(vals**2-1),axis=1)/p
            m=np.sum(H*H)/p
            retained=np.trace(L)/p
            first=pr@np.sum(np.abs(np.linalg.eigvalsh(S)),axis=1)
            assert D<=d*(d+2)+1e-10
            assert max(np.linalg.eigvalsh(L)[-1],np.linalg.eigvalsh(R)[-1])<=2+1e-10
            assert m-4*D-1e-10<=retained<=m+1e-10
            assert np.linalg.norm(M.reshape(r,-1),2)**2<=1/(p*u)+1e-10
            assert first<=6*p*D+1e-9
            assert actual**2<=first*(pr@major)+1e-8
            assert (actual/p)**2<=720*D+1e-8
            assert m<=6.25*d**.25+1/np.sqrt(p*u)+1e-10
            cases+=1
            points+=len(pr)
    print('Gaussian quadrature cases',cases,'centered trace checks',points,'signed trace checks',2*points,
          'finite trimming cases',cases)
if __name__=='__main__':
    check_budgets()
    check_identity()
