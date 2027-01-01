"""Integer certificates and pathwise tests. No optimizer is needed for the burst bound."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv
import numpy as np

HERE = Path(__file__).resolve().parent


def split(k):
    return F(1,2) if k <= 4 else F(1,3)


def toeplitz_upper(t):
    # Upper rounding of each coefficient, then exact integer arithmetic.
    d = 10**16
    c = d
    s = f = 0
    for i in range(t):
        if i:
            c = (c*(2*i-1)+2*i-1)//(2*i)
        s += c*c
        f += (t-i)*c*c
    return F(s*f, t*d**4)


def blind_lower(t,k):
    # W = A times the unnormalized matrix of block indicators.
    m = t//k
    assert t == m*k
    W = np.clip(np.arange(1,t+1)[:,None]-np.arange(m)*k,0,k).astype(np.int64)
    U,_,V = np.linalg.svd(W,full_matrices=False)
    Y = np.rint(10**7*(U@V)).astype(np.int64)
    # Only the witness proposal depends on floating point. Bound all int64
    # operations before use. Row sums and final squaring use Python integers.
    assert int(Y.min()) >= -10**7 and int(Y.max()) <= 10**7
    assert t*10**14 < 2**63 and t*m*10**7*k < 2**63
    gram = Y.T@Y
    z = max(sum(abs(int(v)) for v in row) for row in gram)
    inner = int((Y*W).sum())
    assert z>0 and inner>0
    return F(inner**2, z*m*t),inner,z


def burst_row(t,k):
    assert k-1 <= t.bit_length()
    a, beta = toeplitz_upper(t), split(k)
    b, inner, z = blind_lower(t,k)
    # Worst aligned block begins at round 1.
    weighted = (k-1)*F(2*t-k,2*t)
    u = a/beta + weighted*(k-1)/(1-beta)
    old = 3*a+2*(k-1)**2
    return dict(T=t,K=k,beta=str(beta),toeplitz_upper=float(a),old_upper=float(old),
                causal_upper=float(u),blind_lower=float(b),saving_pct=float(100*(1-u/b)),
                floor_basis_points=(10000*(1-u/b))//1,inner=inner,z=z,
                upper_fraction=str(u),lower_fraction=str(b))


def nodes(t):
    start = 0
    for i in reversed(range(t.bit_length())):
        if not (t>>i)&1:
            continue
        n = 1<<i
        yield start,n,0
        stack = [(start,n,0)]
        while stack:
            a,b,j = stack.pop()
            if b>1:
                h = b//2
                yield a,h,j+1
                stack.extend([(a,h,j+1),(a+h,h,j)])
        start += n


def covariance(rows,k):
    """Materialize the causal covariance and audit the separate channel energies.
    rows is a sequence of sets of public user labels. One aggregate per channel.
    The function is for short windows and validation, not streaming storage.
    """
    t = len(rows)
    assert t and all(rows) and k>=1
    L = t.bit_length()
    beta = float(split(k)) if k>1 else 1.
    q = (k-1)/(1-beta) if k>1 else 0
    c = np.r_[1., np.cumprod(1-.5/np.arange(1,t))]
    root = np.tril(c[np.subtract.outer(np.arange(t),np.arange(t))])
    assert np.allclose(root@root,np.tri(t))
    S = (c@c)/beta*(root@root.T)
    seen, late, hits, energy = set(), [], 0, {}
    for i,row in enumerate(rows):
        repeat = row & seen
        for u in row-seen:
            energy[u] = beta
        if repeat and hits<L:
            hits += 1
            S[i:,i:] += q
            for u in repeat:
                energy[u] += 1/q
            repeat = set()
        seen.update(row)
        late.append(repeat)
    for a,b,j in nodes(t):
        r = {}
        for row in late[a:a+b]:
            for u in row:
                r[u] = r.get(u,0)+1
        if not r:
            continue
        h = max(r.values())
        v = q*L*(h if j==0 else h**.5*(1+j*h/L))
        end = a+b-1
        stop = t if j==0 else end+b
        S[end:stop,end:stop] += v
        for u,count in r.items():
            energy[u] += count**2/v
    assert max(energy.values())<=1+1e-11
    return S


def test():
    rng = np.random.default_rng(123)
    for t in range(1,35):
        rows = [set(rng.choice(8,3,replace=False)) for _ in range(t)]
        s = covariance(rows,t)
        assert np.linalg.eigvalsh(s)[0]>0
        for i in range(1,t):
            other = rows[:i]+[{100+j} for j in range(i,t)]
            assert np.allclose(covariance(other,t)[:i,:i],s[:i,:i])
    # Independently check scalar signs on the actual covariance for short words.
    for seq in product(range(2), repeat=7):
        s = covariance([{u} for u in seq],7)
        A = np.tri(7)
        M = A.T@np.linalg.solve(s,A)
        for u in set(seq):
            ix = np.flatnonzero(np.array(seq)==u)
            for sign in product((-1,1),repeat=len(ix)):
                assert sign@M[np.ix_(ix,ix)]@sign <= 1+1e-10
    for k in (4,8):
        t = 128
        row = burst_row(t,k)
        for start in range(0,t,k):
            s = covariance([{start if start<=i<start+k else i} for i in range(t)],k)
            assert np.trace(s)/t <= row["causal_upper"]+1e-9
        assert row["floor_basis_points"]>0


if __name__ == "__main__":
    test()
    grid = [burst_row(t,k) for k in (4,8) for t in (128,256,512,1024,2048)]
    with (HERE/"finite.csv").open("w",newline="",encoding="utf-8") as fh:
        w = csv.DictWriter(fh,fieldnames=grid[0])
        w.writeheader()
        w.writerows(grid)
    for r in grid:
        print(r["K"],r["T"],"upper %.6f  lower %.6f  saving >= %.2f%%" %
              (r["causal_upper"],r["blind_lower"],r["floor_basis_points"]/100))
