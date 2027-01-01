"""Solve the replay programs from support antichains and history partitions."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[key] = "1"

from hashlib import sha256
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE / "replay-input.json"
OUT = HERE / "replay-results.json"


def maximal(supports):
    unique = set(map(frozenset, supports))
    return sorted(sorted(u) for u in unique if not any(u < v for v in unique))


def solve(supports, groups):
    import cvxpy as cp
    t, m = len(groups), len(supports)
    A = np.tri(t)
    # One scalar per shared symmetric entry, indexed by its later endpoint.
    keys = {}
    ind = np.array([[[keys.setdefault((max(i,j), min(i,j), groups[max(i,j)][s]),len(keys))
                      for j in range(t)] for i in range(t)] for s in range(m)])
    values = cp.Variable(len(keys))
    bound = cp.Variable()
    constraints, blocks, caps = [], [], []
    for s, path in enumerate(supports):
        sigma = cp.reshape(values[ind[s].ravel()],(t,t),order="C")
        caps.append(cp.trace(sigma) <= bound)
        for u in path:
            d = cp.Variable(len(u))
            B = A[:,u]
            block = cp.bmat([[sigma,B],[B.T,cp.diag(d)]]) >> 0
            constraints.extend([cp.sum(d)==1,block])
            blocks.append((s,d,B,block))
    problem = cp.Problem(cp.Minimize(bound),constraints+caps)
    problem.solve(solver="CLARABEL",tol_gap_abs=1e-8,tol_gap_rel=1e-9,tol_feas=1e-9,
                  max_iter=250, max_threads=1)
    assert problem.status in ("optimal","optimal_inaccurate"), problem.status
    # Rebuild an upper bound by one common rescaling of every shared matrix.
    sigmas = values.value[ind]
    assert np.linalg.eigvalsh(sigmas).min() > 0
    scale, numer = 1., 0.
    prob = np.maximum(0.,np.array([c.dual_value for c in caps]))
    prob /= prob.sum()
    residual = -prob[:,None,None]*np.eye(t)
    for s,d,B,block in blocks:
        weights = np.maximum(d.value,1e-12)
        U = B / np.sqrt(weights/weights.sum())
        scale = max(scale, np.linalg.eigvalsh(U.T@np.linalg.solve(sigmas[s],U))[-1])
        # Any PSD dual blocks work, after charging the stationarity defect.
        Z = block.dual_value
        Z = (Z+Z.T)/2
        Z += np.eye(len(Z))*(max(0.,-np.linalg.eigvalsh(Z)[0])+1e-12)
        residual[s] += Z[:t,:t]
        numer -= 2*(Z[:t,t:]*B).sum() + Z[t:,t:].diagonal().max()
    defect = np.abs(np.bincount(ind.ravel(),weights=residual.ravel())).sum()
    lo = numer/(1+defect)
    hi = np.trace(sigmas,axis1=1,axis2=2).max()*scale
    assert 0 < lo <= hi + 1e-7 and (hi-lo)/hi < 1e-4, (lo,hi,scale,defect)
    return dict(lower=lo,upper=hi,relative_gap=(hi-lo)/hi,scale=scale,defect=defect,
                status=problem.status)


def run(data):
    import cvxpy as cp
    results = []
    for w in data["windows"]:
        paths, groups = w["supports"], w["groups"]
        t = len(groups)
        assert [len(set(g)) for g in groups] == [1]*3+[2]*3+[4]*2+[8]*2
        assert all(set().union(*map(set,p))==set(range(t)) for p in paths)
        blind = solve([maximal([u for p in paths for u in p])],[[0]]*t)
        causal = solve(paths,groups)
        oracles = [solve([p],[[0]]*t) for p in paths]
        oracle = {key:max(s[key] for s in oracles) for key in ("lower","upper")}
        assert oracle["lower"] <= causal["upper"] and causal["lower"] <= blind["upper"]
        result = dict(start=w["start"], k=max(len(u) for p in paths for u in p),
                      blind=blind,causal=causal,oracle=oracle,per_path=oracles)
        results.append(result)
        print(w["start"],result["k"],[(round(x["lower"],6),round(x["upper"],6))
                                     for x in (blind,causal,oracle)],flush=True)
    return dict(numpy=np.__version__,cvxpy=cp.__version__,solver="CLARABEL",
                input_hash=sha256(DATA.read_bytes()).hexdigest(),results=results)


if __name__ == "__main__":
    result = run(json.loads(DATA.read_text(encoding="utf-8")))
    OUT.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
