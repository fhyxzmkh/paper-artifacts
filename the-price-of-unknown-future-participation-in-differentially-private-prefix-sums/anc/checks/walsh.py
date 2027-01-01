"""Finite checks for Appendix F. Only NumPy and the Python standard library."""
from math import sqrt, ldexp
from itertools import product
import numpy as np


def band_values(b, free, depth):
    """Return cost / (N s^2) for Walsh and internal nonfree tree certificate.
    Exact multiplicities. Floating point arithmetic for scaled character norms.
    """
    # c[t] = 2^t ||A w|| / N. The squared norm for t>0 is (2*4^(b-t)+1)/6.
    def c(t):
        if t:
            return sqrt((2 + ldexp(1., -2*(b-t))) / 6)
        z = ldexp(1., -b)
        return sqrt((1+z)*(2+z)/6)

    # S_J/N with deepest free bit q: 2^-f(q) c[q] + sum_{nonfree t>q} 2^(-1-f(t)) c[t].
    f = len(free)
    tail = walsh = tree = 0.
    for t in range(b, 0, -1):
        if t in free:
            walsh += 2**(f-1) * (ldexp(c(t), -f) + tail)**2
            f -= 1
        else:
            tail += ldexp(c(t), -1-f)
            if t <= depth:
                tree += 2**(-f/2) / 2
    return walsh + (c(0)+tail)**2, tree**2


def dense(b, free):
    N, s = 1 << b, 1 << len(free)
    mask = sum(1 << (b-t) for t in free)
    base = np.arange(N)
    wal = np.array([1.-2*(i.bit_count() % 2) for i in range(N)])
    W = wal[base[:, None] & base[None, :]] / sqrt(N)
    A = np.tri(N)
    a = np.linalg.norm(A @ W, axis=0)
    sums = np.bincount(base & mask, weights=a)
    eig = (N/s**2) * a / sums[base & mask]
    G = (W*eig) @ W.T
    Sigma = A @ np.linalg.solve(G, A.T)
    C = np.linalg.cholesky(Sigma)
    Q = np.linalg.solve(C, A)
    assert np.max(np.abs(Q.T @ Q-G)) < 2e-10
    user = base & ~mask
    ids = np.unique(user)
    groups = [base[user == i] for i in ids]
    err = 0.
    for g in groups:
        err = max(err, np.max(np.abs(G[np.ix_(g, g)]-np.eye(s)/s)))
        # Different directions at different appearances, each of norm one.
        X = np.c_[np.cos(g), np.sin(g)]
        assert abs(np.linalg.norm(Q[:, g] @ X)**2-1) < 1e-10
    assert err < 1e-12
    wc, tc = band_values(b, free, b)
    assert abs(np.trace(Sigma)/(N*s*s*wc)-1) < 1e-11
    tree_sum = 0.
    for j in range(1, b+1):
        if j in free:
            continue
        width = N >> j
        for start in range(0, N, 2*width):
            cnt = np.bincount(user[start:start+width], minlength=N)[ids]
            sq = (cnt**2).mean()
            assert sq == s*s*2**(-j-sum(t<=j for t in free))
            tree_sum += sqrt(width*sq)
    assert abs(tree_sum**2/(N*s*s*tc)-1) < 1e-12
    print(f"b={b} free={sorted(free)} precision error={err:.2g} trace={np.trace(Sigma):.6f}")


def projected_certificate():
    # Synthetic stage including a middle label field and two free scan bits.
    b, j = 8, 6
    N = 1 << b
    base = np.arange(N)
    active = base[(base & 2) == 0]  # middle bit 7 encodes label zero
    groups = [active[((active >> 2) & ~12) == i] for i in np.unique((active >> 2) & ~12)]
    s, f = 8, 2
    rng = np.random.default_rng(2601)
    C = np.tril(rng.normal(size=(N, N))/sqrt(N)) + np.eye(N)
    A = np.tri(N)
    Q = np.linalg.solve(C, A)
    patterns = np.array(list(product([-1., 1.], repeat=s))).T
    e = np.mean([np.max(np.sum((Q[:, g] @ patterns)**2, axis=0)) for g in groups])
    F = np.zeros_like(Q)
    for cell in np.split(base, 1 << j):
        hit = [np.intersect1d(g, cell) for g in groups]
        possible = [v for v in hit if len(v)]
        assert len(possible) == len(groups)*2**(f-j)
        F[np.ix_(np.concatenate(possible), cell)] = 1 / len(possible)
        assert F[:, cell[0]].sum() == s*2**(-f)
    assert np.linalg.norm(Q @ F)**2 <= N*2**(-f)*e*(1+1e-12)
    for d in range(j//2, j-2):
        y, x = [], []
        for block in np.split(base, 1 << d):
            a, z = np.zeros(N), np.zeros(N)
            a[block] = np.repeat([1,-1], len(block)//2)/sqrt(len(block))
            z[block] = np.repeat([-1,1,1,-1], len(block)//4)/sqrt(len(block))
            x.append(a)
            y.append(z)
        val = np.trace(np.array(y) @ A @ F @ np.array(x).T)
        assert N*s*2**(-f)/64 <= val <= np.linalg.norm(y @ C)*np.linalg.norm(Q @ F)
    print("Projected certificate and Jensen inequality passed.")



def hidden_profiles(limit=8):
    """Exhaustive unknown-mask test, using scaled block traces and actual user IDs."""
    from collections import defaultdict
    checked = 0
    max_load, max_ratio = 0., 0.
    for b in range(limit+1):
        N = 1 << b
        for mask in range(N):
            # Canonical user name is the address with all free bits cleared.
            user = [x & ~mask for x in range(N)]
            load = defaultdict(float)
            load[user[0]] = 1/4
            trace = 8*N
            free = set()
            block_start = 1
            for j in range(b, 0, -1):
                n = 1 << (b-j)
                assert block_start == n
                if user[block_start] == user[0]:
                    free.add(j)
                eta = 1/(8*j*j) if j in free else 1/8
                suffix = {t-j for t in free if t>j}
                sj = 1 << len(suffix)
                localmask = sum(1 << (b-j-t) for t in suffix)
                reached = set(user[n:2*n])
                for x in range(n):
                    assert user[n+x] == user[n] + (x & ~localmask)
                assert len(reached)*sj == n
                for u in reached:
                    assert j in free or u not in load
                    load[u] += 2*eta
                w, _ = band_values(b-j, suffix, b-j)
                trace += (n*w + (N-2*n))*sj**2/eta
                block_start *= 2
            assert block_start == N
            assert max(load.values()) <= 1.
            assert free == {j for j in range(1,b+1) if mask & (1 << (b-j))}
            s = 1 << len(free)
            F = sum((j+1)*2**(-sum(t<=j for t in free)) for j in range(b+1))
            # Independent upper check with the full Walsh partition.
            w, _ = band_values(b, free, b)
            assert w <= 2*F
            # From sum 2^-j j^2=6 and the carry estimate in the proof.
            assert trace <= (96 + 24 + 8)*N*s*s*F
            max_load = max(max_load, max(load.values()))
            max_ratio = max(max_ratio, trace/(N*s*s*F))
            checked += 1
    print(f"Hidden bit sets: {checked} passed, max energy charge={max_load:.6f}, "
          f"max trace/(N*s^2*F)={max_ratio:.6f} (profile, not oracle).")



def linear_partitions():
    """Enumerate subspaces by adjoining a vector to a smaller span."""
    checked = 0
    for b in range(6):
        N = 1 << b
        spaces = {frozenset([0])}
        for x in range(1, N):
            spaces.update([V.union(v ^ x for v in V) for V in spaces if x not in V])
        for V in spaces:
            names = [min(x ^ v for v in V) for x in range(N)]
            pivot = {b-x.bit_length()+1 for x in V if x}
            image = [0]
            for j in range(b, 0, -1):
                z = 1 << (b-j)
                if j in pivot:
                    z = min(x for x in V if z <= x < 2*z)
                image += [x ^ z for x in image]
            assert sorted(image) == list(range(N))
            # Transformed characters are still binary characters of identical depth.
            perm = np.argsort(image)
            for mask in range(N):
                transformed = sum(1 << q for q in range(b)
                                  if (int(perm[1 << q]) & mask).bit_count() % 2)
                assert (mask & -mask) == (transformed & -transformed)
                assert all(((int(perm[x]) & mask).bit_count() - (x & transformed).bit_count()) % 2 == 0
                           for x in range(N))
            free_mask = sum(1 << (b-j) for j in pivot)
            for x in range(N):
                assert (names[image[x]] == names[0]) == ((x & ~free_mask) == 0)
            for j in range(b, 0, -1):
                n = 1 << (b-j)
                prior = set(names[:n])
                suffix = {x for x in range(n) if names[x] == names[0]}
                assert (names[n] in prior) == (j in pivot)
                assert all((names[n+x] in prior) == (j in pivot) for x in range(n))
                assert all((names[n+x] == names[n+y]) == ((x ^ y) in suffix)
                           for x in range(n) for y in range(n))
            checked += 1
    assert checked == 465
    print(f"Linear partitions: {checked} passed (pivots, Walsh depth, history, local identities).")


if __name__ == "__main__":
    for b, free in [(4, set()), (5, {2, 3}), (7, {1, 4, 5, 7}), (8, {3, 4, 8})]:
        dense(b, free)
    projected_certificate()
    hidden_profiles()
    linear_partitions()
    print("Offline family, b=D=p=4^r, horizon 2^b. Costs divided by N*s^2.")
    print(" r        b     tree LB         Walsh     LB/Walsh     LB/(Walsh*H)")
    for r in range(2, 11):
        b, B = 4**r, 2**r
        free = {B*2**l+q for l in range(r) for q in (0, 1)}
        w, t = band_values(b, free, b)
        print(f"{r:2} {b:8} {t:11.2f} {w:13.2f} {t/w:12.5f} {t/w/(1+r):16.5f}")
