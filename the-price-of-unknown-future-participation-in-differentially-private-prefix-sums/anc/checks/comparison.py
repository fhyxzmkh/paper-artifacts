"""Finite checks for the common-prefix proof and the transposed objective.
Run python -B checks/comparison.py with NumPy, CVXPY and CLARABEL.
The SDPs are floating-point diagnostics. No random data or private logs are used.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
from math import isqrt
from fractions import Fraction
import numpy as np
import cvxpy as cp
from finite import toeplitz_upper
from replay import solve

def encoded(paths, k):
    """paths is a sequence of sets. No sign columns are deduplicated."""
    t = len(paths)
    users = sorted(set.union(*paths))
    signs = list(product((-1, 1), repeat=k))
    columns = []
    for u in users:
        for sig in signs:
            it = iter(sig)
            columns.append(np.cumsum([next(it) if u in row else 0 for row in paths]))
    X = np.array(columns, dtype=np.int64).T
    A = np.tri(t, dtype=np.int64)
    assert np.array_equal(X @ X.T, 2**k * A @ np.diag(list(map(len, paths))) @ A.T)
    return X

gaps=[]

def gamma_sq(X):
    """Compute the primal trace and a dual objective, even for singular Gram matrices."""
    # Remove unused output directions by a thin QR before solving. This
    # avoids an optimum on a singular face when the sign encoding is tall.
    if X.shape[0] > X.shape[1]:
        basis,X = np.linalg.qr(X,mode="reduced")
        assert np.allclose(basis.T@basis,np.eye(len(X)))
    # Identical outer products (unused signs or a global sign flip)
    # impose the same constraint. Keep one copy of each.
    X = np.unique(np.array([x if x[np.flatnonzero(x)[0]]>0 else -x for x in X.T]),axis=0).T
    m = X.shape[0]
    G = cp.Variable((m, m), symmetric=True)
    cuts = [G >> np.outer(x, x) for x in X.T]
    prob = cp.Problem(cp.Minimize(cp.trace(G)), cuts)
    prob.solve(solver="CLARABEL", max_threads=1, tol_gap_rel=1e-8, tol_feas=1e-8)
    assert prob.status == "optimal", prob.status
    # Repair the common primal by a diagonal shift. For dual feasibility
    # positive parts are rescaled until their sum is bounded by the identity.
    slack, low, S = 0., 0., np.zeros((m,m))
    for x,cut in zip(X.T,cuts):
        slack = max(slack, -np.linalg.eigvalsh(G.value - np.outer(x,x))[0])
        Z = cut.dual_value
        w,V = np.linalg.eigh((Z+Z.T)/2)
        Z = (V*np.maximum(w,0.)) @ V.T
        S += Z
        low += x@Z@x
    low /= max(1., np.linalg.eigvalsh(S)[-1])
    high = np.trace(G.value) + m*(slack+1e-12)
    assert -1e-7 < (high-low)/high < 1e-5
    gaps.append((high-low)/high)
    return (low+high)/2

def gram_test():
    for n,k in [(4,2),(6,2),(6,3)]:
        u = n-k+1
        early = [{0}]*k + [{i} for i in range(1,u)]
        late = [{i} for i in range(u-1)] + [{u-1}]*k
        X,Y = encoded(early,k),encoded(late,k)
        assert np.array_equal(X@X.T,Y@Y.T)
        right = [gamma_sq(Z.T)/Z.shape[1] for Z in (X,Y)]
        ref = gamma_sq(np.tri(n).T)/u
        assert np.allclose(right,ref,atol=1e-5,rtol=1e-5)
        left = [gamma_sq(Z) for Z in (X,Y)]
        assert left[0] > left[1]+1e-3
        print("T=%d K=%d scalar early/late %.6f %.6f transposed normalized %.6f %.6f" %
              (n,k,*left,*right))
    X = encoded([{0,1},{0,1},{2,3},{2,3}],2)
    Y = encoded([{0,1},{2,3},{0,2},{1,3}],2)
    assert np.array_equal(X@X.T,Y@Y.T)
    print("Two reporters per round: exact Gram identity passed")
    print("Factorization SDPs",len(gaps),"max relative gap %.3g"%max(gaps))
    for k in [4,8,16,32,64]:
        n = k**3-k
        early_low = (n+1)*k*k
        late_high = 2*n*toeplitz_upper(n)+2*k+k*k*(k+1)//2
        assert early_low > late_high
        print("K=%d early lower / late upper > %.4f" %
              (k, (10000*early_low//late_high)/10000))

def vector_checks():
    """d >= cap. Compare a genuine shared-history problem before and after padding."""
    paths = [[{0,1},{2},{0,2},{1}], [{0,1},{2},{1},{2,3}], [{0,1},{2},{0,2},{3}]]
    def family(rosters):
        T = len(rosters[0])
        labels = [sorted(set.union(*rs)) for rs in rosters]
        supports = [[[i for i,A in enumerate(rs) if u in A] for u in users]
                    for rs,users in zip(rosters,labels)]
        groups = []
        for i in range(T):
            p = [tuple(map(frozenset,rs[:i+1])) for rs in rosters]
            groups.append([p.index(v) for v in p])
        causal = solve(supports,groups)
        offline = [solve([s],[[0]]*T) for s in supports]
        return causal,offline
    C,orig = family(paths)
    t = len(paths[0])
    for r in (1,2,3):
        pre = [{10}]*r + [{20+i} for i in range(r)]
        n = len(pre)
        # Compress the last prefix row and its t identical copies by isometry.
        B = np.tri(n)
        B[-1] *= np.sqrt(t+1)
        V = cp.Variable((n,n), symmetric=True)
        constraints = []
        for u in sorted(set.union(*pre)):
            ix = [i for i,A in enumerate(pre) if u in A]
            y = cp.Variable(len(ix))
            W = B[:,ix]
            constraints.extend([cp.sum(y)==1,cp.bmat([[V,W],[W.T,cp.diag(y)]]) >> 0])
        problem = cp.Problem(cp.Minimize(cp.trace(V)),constraints)
        H = problem.solve(solver="CLARABEL",max_threads=1,tol_gap_rel=1e-8,tol_feas=1e-8)
        assert problem.status == "optimal"
        C2,new = family([pre+rs for rs in paths])
        # H includes all t continuations of the final prefix total.
        assert C2["lower"] > C["upper"]
        assert all(H <= b["lower"] and b["upper"] <= H+a["lower"] for a,b in zip(orig,new))
        spread = max(b["upper"] for b in new)/min(b["lower"] for b in new)
        upper = 1+max(a["lower"] for a in orig)/H
        assert spread <= upper
        print("Vector pad r=%d H=%.6f spread <=%.6f envelope %.6f"%(r,H,spread,upper))

def parameters():
    # Probe powers of two, half-horizon clipping and the cap transition.
    # A is a trial coefficient, not a fitted universal proof constant.
    count=0
    for L in [40,64,127,128,129,255,256,513,1024,2048]:
        for T in {1<<(L-1),(1<<L)-1,(1<<(L-1))+1}:
            s=T//2
            t=T-s
            for K in {1,L-1,L,2*L,100*L,t-1,t,t+1,T,T+1}:
                k,k1=min(T,K),min(t,K)
                L1=t.bit_length()
                assert k<=2*k1 and L-1<=L1<=L
                assert Fraction(1,2)<=Fraction(k1*L,k*L1)<=2
                # An integer majorant for P, used here on both sides of the test.
                P=max(1,1+(k//L).bit_length())
                for den in [1,2,3,7,64,512,4096]:
                    for A in [1,2,4]:
                        if k<=4*A*A*den or L*L*P<=(4*A*A*den)**2:
                            continue
                        r=1+isqrt(A*A*P*den-1)
                        assert r<=k and r**4<=T and r*r>=A*A*P*den
                        m=s//(2*r)
                        assert 8*m*r>=T and m.bit_length()>=L//2
                        count+=1
    print("Integer padding cases",count)

if __name__ == "__main__":
    gram_test()
    vector_checks()
    parameters()
