"""Finite checks for the horizon-dependent bounds. No SDP solver needed."""
from math import log2, sqrt, log, pi
from collections import defaultdict
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np
from finite import nodes


def power_floor(x):
    return 1 << (int(x).bit_length()-1)


def recursion(d):
    if d == 1:
        return 1.
    s = d//2
    old = recursion(s)
    return 4*old + (s+2*sqrt(old))**2


def make_game(D, seed, max_policy=False):
    """Build a full finite path layer by layer using coroutine barriers.
    set of surviving users, their common stage list, and an oracle allocation
    are propagated only after all required stage requests have arrived.
    """
    rng = np.random.default_rng(seed)
    pool = frozenset(range(16**(D-1)))
    stages, e, layer = [], [], []
    loads = np.zeros(len(pool))
    def play(size, users):
        if size == 1:
            j = len(stages)
            stages.append(users)
            # A deterministic prefix-dependent test policy after fixing the seed.
            price = 1./(1. + max(loads[u] for u in users)) if max_policy else rng.uniform(.2,2.)
            e.append(price)
            loads[list(users)] += price
            yield j
            return users, [j], {j:1.}
        s = size//2
        oracle = {}
        carry = users
        history = []
        cut = s/(s + 2*sqrt(recursion(s)))
        for half in range(2):
            assert len(carry)%4 == 0
            ordered = sorted(carry)
            copies = [play(s, frozenset(ordered[i::4])) for i in range(4)]
            for turn in range(s):
                for copy in copies:
                    for _ in range(s**2):
                        yield next(copy)
            answers = []
            for copy in copies:
                try:
                    next(copy)
                    raise AssertionError("copy lasted too long")
                except StopIteration as end:
                    answers.append(end.value)
            for _,_,prices in answers:
                oracle.update({j:x*(1-cut if half else 1) for j,x in prices.items()})
            choice = max(answers,key=lambda answer:sum(e[j] for j in answer[1]))
            carry, won, _ = choice
            if half == 0:
                for j in won:
                    oracle[j] = min(oracle[j],cut/s)
            history.extend(won)
        return carry,history,oracle
    game = play(D,pool)
    for a in range(D):
        seen = set()
        for _ in range(D**2):
            j = next(game)
            assert j == len(layer)
            layer.append(a)
            assert stages[j].isdisjoint(seen)
            seen.update(stages[j])
    try:
        next(game)
        raise AssertionError("game lasted too long")
    except StopIteration as end:
        survivors, winner, oracle = end.value
    assert len(stages) == D**3 and len(survivors)==1
    assert [layer[j] for j in winner] == list(range(D))
    assert winner == [j for j,u in enumerate(stages) if survivors <= u]
    assert sum(e[j] for j in winner) >= sum(e)/D**2 - 1.e-10
    load = np.zeros(len(pool))
    for j,users in enumerate(stages):
        load[list(users)] += oracle[j]
    assert load.max() <= 1+1.e-10
    cost = sum(1/x for x in oracle.values())
    assert cost <= recursion(D)+1.e-9
    return cost


def pool_free_game(D):
    # Exact counts for a minimal pool, without instantiating all identities.
    if D == 1:
        return 1,1
    n, end = pool_free_game(D//2)
    assert end==1
    original = 16*n*n
    first_child = original//4
    first_winners = first_child//n
    assert first_winners//4==n
    return original,1


def slot_checks():
    ntest = 0
    for w in range(1,10):
        for n in (2,3,6):
            A = np.tri(w*n)
            for r in range(w):
                ix = np.arange(n-1)*w+r
                assert np.array_equal(A[r:r+(n-1)*w,ix],
                                      np.repeat(np.tri(n-1),w,axis=0))
                ntest += 1
            for h in range(1,w+1):
                sums = A.reshape(n*w,n,w)[:,:,:h].sum(2)
                keep = np.arange(n*w)%w >= h-1
                assert np.array_equal(sums[keep],h*np.repeat(np.tri(n),w-h+1,axis=0))
                ntest += 1
    return ntest


def rank_test(T,groups):
    """Directly form the rank-j nuclear witness and check its lower pairing."""
    x, y, by_rank = [],[],defaultdict(list)
    A = np.tri(T)
    for a,b,j in nodes(T):
        if j:
            by_rank[j].append((a,b))
        if b>=4:
            u,v = np.zeros(T),np.zeros(T)
            u[a:a+b]=np.repeat([1,-1], b//2)/sqrt(b)
            v[a:a+b]=np.repeat([-1,1,1,-1], b//4)/sqrt(b)
            x.append(u)
            y.append(v)
    if not x:
        return
    X,Y = np.array(x),np.array(y)
    for z in (X,Y):
        assert np.allclose(z@z.T,np.eye(len(z)))
    price = np.arange(1,T+1,dtype=float)**1.7
    for j,cell in by_rank.items():
        F = np.zeros_like(A)
        total = 0.
        expected = 0
        for a,b in cell:
            c = groups[:,a:a+b]
            f = c[c.sum(1).argmax()]
            h = int(f.sum())
            F[a:a+b,a:a+b]=h*f[:,None]
            # Count nonoverlapping 001 triples in the first j-1 bits after the first left.
            first = next((i,s) for i,s in by_rank[1] if i<=a<i+s)
            i,s = first
            addr = format(a-i,'0'+str(s.bit_length()-1)+'b')[:j-1]
            hits = sum(addr[z:z+3]=='001' for z in range(0,len(addr)-2,3))
            expected += b*h*h*hits/8
            total += b*price[a+b-1]**2
        assert total <= 2*np.dot(price,price)*(1+1e-12)
        AF=A@F
        pair = np.sum((Y@AF)*X)
        assert pair >= expected - 1e-7 and pair <= np.linalg.norm(AF,ord='nuc')+1e-7


def envelope(T, supports):
    """Use an explicit feasible diagonal oracle candidate instead of an optimum."""
    K = int(supports.sum(1).max())
    L = T.bit_length()
    p = 1+max(0,log2(K/L))
    A = np.tri(T)
    impacts = supports@A.T
    diag = impacts.max(0).astype(float)**2
    diag *= (impacts**2/diag).sum(1).max()
    O = diag.sum()
    for row in supports:
        assert sum(row[i]*sqrt(T-i) for i in range(T)) <= 3*sqrt(O)+1e-7
    z = np.minimum(K,np.maximum(L,np.sqrt(O/(p*np.arange(T,0,-1)))))
    for b in (np.full(T,float(K)),4*sqrt(p)*z):
        assert (supports@(1/b)).max() <= 1+1e-10
        energy = np.zeros(len(supports))
        for a,w,j in nodes(T):
            r = supports[:,a:a+w].sum(1)
            v = b[a+w-1]*r.max()*(2*sqrt(L*j) if j else L)
            energy += r*r/v
        assert energy.max()<=1+1e-10


def parameters():
    # Test the parameter prescriptions where L is sufficiently large.
    tests = 0
    for L in (128,256,512,1000,4096):
        T = 1<<(L-1)
        for k in [L,2*L,8*L,1<<(L//4),T]:
            p = power_floor(1+(log2(k)-log2(L))/16)
            d = power_floor(L/sqrt(p))
            D = p*d
            hmax = 1<<(p-1)
            assert d*(2*hmax-1) <= k
            w0 = 2*hmax**3
            widths = [w0//4**a for a in range(p)]
            assert all(w*4**a==w0 and w>=2*(1<<a) for a,w in enumerate(widths))
            n = T//(D**2*d*sum(widths))
            assert n.bit_length()>=L//2
            tests += 1
        for k in (1,2,8,L,T):
            D = power_floor(min(k,L//16))
            n = T//(D**3*16**(D-1))
            assert n.bit_length()>=L//2
            tests += 1
    return tests


def price_rule():
    rng = np.random.default_rng(201)
    worst = 0
    for t in (2,8,16,32,64):
        n = 2*t
        # Each request contains integer squared counts, including some zero entries.
        for rep in range(12):
            prices = np.full(n,1./n)
            A = rng.integers(0,t+1,(n,t)).astype(float)**2
            A[0,:] = 1.
            x = []
            for col in A.T:
                lo = 0.
                hi = log(n*(1+2*t**4))/col.max()
                assert hi**2 * np.dot(col,prices*np.exp(col*hi))>=1
                for _ in range(60):
                    mid=(lo+hi)/2
                    if mid**2 * np.dot(col,prices*np.exp(col*mid))<1:
                        lo=mid
                    else:
                        hi=mid
                prices *= np.exp(col*lo)
                x.append(lo)
            S = sum(1/v for v in x)
            y = np.array(x)/log(n*(1+2*t**4))
            assert prices.sum() <= 1+S+1.e-8
            assert S <= np.sqrt(A.T@prices).sum()+1.e-8
            assert (A@y).max()<=1+1.e-10
            worst = max(worst,(A@y).max())
    print("Price rule: 60 sequences, largest normalized load %.6f" % worst)


def constants():
    worst = 100.
    for k in range(1,513):
        D = power_floor(k)
        M = D**2
        w = max(2,16**(D-1))
        for T in [2**(16*k), 2**(16*k)+w*D**3-1, 2**(19*k)+17]:
            n = T//(D**3*w)
            x = log(n)/pi
            b = lambda r: 1+(1+log(r))/pi
            assert n>=2**(9*D) and x>=1.9*D
            assert b(n*w)<=2.2*x and sqrt(D)*b(M)<=x
            main = (sqrt(5)*b(n*w)+sqrt(D)*b(M)+sqrt(D*(D-1)/2))**2
            # For n beyond floating point range bound the padding with n>=512.
            pad = 2*b(n)**2/min(n,2**50)+2
            assert main<40*x*x and pad<x*x
            ratio = (.99*x)**2*D/(main+pad)
            assert ratio>=k/100
            worst = min(worst,ratio/k)
    print("Explicit-horizon inequalities: 1536 cases, smallest checked coefficient %.6f" % worst)


if __name__=='__main__':
    for D in (1,2,4):
        costs=[make_game(D,s,s%2==0) for s in range(24)]
        print("D=%d  stages=%d  pool=%d  oracle cost/m=%.6f  upper/m=%.6f" %
              (D,D**3,16**(D-1),max(costs)/D**3,recursion(D)/D**3))
    for a in range(12):
        d=2**a
        assert pool_free_game(d)==(16**(d-1),1)
        assert recursion(d)<5*d**3
    print("Exact slot identities:",slot_checks())
    price_rule()
    constants()
    rng=np.random.default_rng(20261231)
    for T in list(range(1,34))+[63,64,65,127,128,129,255,256,257,511]:
        labels=rng.integers(0,8,T)
        supports=(np.arange(8)[:,None]==labels[None,:]).astype(int)
        both=np.vstack((supports,rng.integers(0,2,(4,T))))
        rank_test(T,both)
        envelope(T,both)
        envelope(T,supports)
    # There is no need to materialize the exponentially large horizons.
    print("Rank and energy checks passed on 43 horizons. Parameter checks:",parameters())
