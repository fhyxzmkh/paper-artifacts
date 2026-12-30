"""One-bit mechanisms at a common target D_fb <= 2^-40.  Search in floating point, then certify in rational arithmetic.
python compare.py            all configurations in parallel, writes compare.csv
python compare.py T n eps    one configuration"""
import sys, csv
import numpy as np
from fractions import Fraction as F
from math import comb, lgamma, log, sqrt, exp, tanh
from decimal import Decimal, getcontext
TARGET = 40
ELOW = {1: F(271828, 100000), 2: F(738905, 100000), 4: F(5459815, 100000)}   # rational lower bounds for e^eps
RT = {1: F(16487, 10000), 2: F(27182, 10000), 4: F(73890, 10000)}            # squares are at most ELOW

def levels(T):
    i = np.arange(T+1); lw = np.array([lgamma(T+1)-lgamma(a+1)-lgamma(T-a+1) for a in i])-T*log(2)
    return i, np.exp(lw), (T-2*i)/sqrt(T)

def basis(T, h):
    _, w, x = levels(T); P = np.zeros((h+1, T+1)); P[0] = 1
    for j in range(h):
        P[j+1] = (x*P[j]-(sqrt(j*(T-j+1)/T)*P[j-1] if j else 0))/sqrt((j+1)*(T-j)/T)
    return P

def match(P, w, ref, m, lo, hi, lam):
    """Newton for clip(ref + lam.P, lo, hi) having moments m. Returns weights or None."""
    psi = lambda v: np.where(v < lo, lo*v-lo*lo/2, np.where(v > hi, hi*v-hi*hi/2, v*v/2))
    for _ in range(80):
        v = ref+lam@P; f = np.clip(v, lo, hi); g = P@(w*f)-m
        if np.abs(g).max() < 1e-13: return f, lam
        act = w*((v > lo) & (v < hi)); H = (P*act)@P.T+1e-13*np.eye(len(m))
        d = -np.linalg.solve(H, g); val = w@psi(v)-lam@m; t = 1.
        while t > 1e-9:
            l2 = lam+t*d
            if w@psi(ref+l2@P)-l2@m <= val+1e-4*t*(g@d)+1e-15*abs(val): break
            t /= 2
        else: return None
        lam = l2
        if np.abs(lam).max() > 1e7: return None
    return None

def search(T, h, R):
    i, w, _ = levels(T); P = basis(T, h); best = (0, None)
    for lo in np.linspace(.08, .8, 25):
        hi = min(lo*R, 1e9)
        if hi <= 1.02: continue
        a, b, keep = 0., min(.95, 3/sqrt(T)), None; lam = np.zeros(h+1)
        if a+1e-6 < best[0]:                             # skip values of lo that cannot improve the incumbent
            mu = best[0]*1.002; FF = np.exp(i*np.log1p(-mu)+(T-i)*np.log1p(mu)); r = match(P, w, np.clip(FF, lo, hi), P@(w*FF), lo, hi, lam)
            if r is None: continue
            a, keep = mu, lo
        for _ in range(13):
            mu = (a+b)/2; FF = np.exp(i*np.log1p(-mu)+(T-i)*np.log1p(mu))
            r = match(P, w, np.clip(FF, lo, hi), P@(w*FF), lo, hi, lam)
            if r is None: b = mu
            else: a, keep = mu, lo
        if a > best[0]: best = (a, keep)
    return best

def certify(T, n, h, eps, mu, lo):
    R = ELOW[eps]; i, w, _ = levels(T); P = basis(T, h)
    b = F(int(mu*T*200), 200); m = b/T; muf = float(m)
    FF = np.exp(i*np.log1p(-muf)+(T-i)*np.log1p(muf)); hi = lo*float(R); pad = 2e-4
    r = match(P, w, np.clip(FF, lo*(1+pad), hi*(1-pad)), P@(w*FF), lo*(1+pad), hi*(1-pad), np.zeros(h+1))
    if r is None: return None
    S = 1 << 80; f = [int(z*S) for z in r[0]]            # density times S
    num, den = m.numerator, m.denominator; D = den**T    # F_i = (den-num)^i (den+num)^(T-i) / D
    raw = [(den-num)**a*(den+num)**(T-a) for a in range(T+1)]; c = [comb(T, a) for a in range(T+1)]
    err = [c[a]*(raw[a]*S-f[a]*D) for a in range(T+1)]   # mass error times D*S*2^T
    inside = [a for a in range(T+1) if lo*(1+3*pad) < r[0][a] < hi*(1-3*pad) and abs(a-T/2) < 3.2*sqrt(T)]
    if len(inside) < h+1: return None
    nodes = [inside[round(t*(len(inside)-1)/h)] for t in range(h+1)]
    dens = [F(z, S) for z in f]
    for x in nodes:
        p = 1
        for y in nodes:
            if y != x: p *= x-y
        s = 0
        for a in range(T+1):
            q = 1
            for y in nodes:
                if y != x: q *= a-y
            s += err[a]*q
        dens[x] += F(s, p*c[x]*D*S)
    dmin, dmax = min(dens), max(dens)
    if not (dmin > 0 and dmax <= R*dmin): return None
    plain = [a for a in range(T+1) if a not in nodes]     # F - f times D*S away from the repaired levels
    gap = {a: dens[a]-F(raw[a], D) for a in nodes}
    for j in range(h+1):                                 # exact h-wise independence, checked independently
        assert sum(c[a]*gap[a]*a**j for a in nodes) == F(sum(err[a]*a**j for a in plain), D*S)
    l2 = (F(sum(err[a]*err[a]//c[a] for a in plain), (D*S)**2)+sum(c[a]*gap[a]**2 for a in nodes))/2**T
    beta = min(dmin, 1-m); beta = F(int(beta*10**6), 10**6); N = n-1; eta = F(3, 20)
    tail = F(1, 2**int(eta*eta*beta*N/2*F(144, 100)))    # Chernoff, log2(e) > 1.44
    d2 = n*n*l2*(tail+(1/(1+(1-eta)*beta*N))**(h+1))
    return dict(h=h, gain=m, dens=dens, d2=d2, ok=d2 <= F(1, 2**(2*TARGET)), risk=(1/m**2-1)/(4*n), ratio=float(dmax/dmin), bits=-log(float(d2*2**(2*TARGET)))/log(2)/2+TARGET)

def purified(T, n, eps, shrink=1.):
    """Product law clipped to a likelihood ratio r^2 <= e^eps.  D_fb <= 2 n TV(clipped, product)."""
    r = RT[eps]; i, w, x = levels(T); lr = log(float(r))
    def go(mu, c):                                       # float search; c is the clipping centre in units of sum U
        a = np.arctanh(mu); base = T/2*np.log1p(-mu*mu); s = T-2*i; lf = base+a*s; g = np.clip(lf, base+a*c-lr, base+a*c+lr)
        d = w*(np.exp(g)-np.exp(lf)); tv = np.abs(d).sum(); q = w*np.exp(g); return tv, (q@s)/q.sum()/T
    best = (0,)
    for c in np.linspace(-.5, 1.5, 9):
        lo, hi = 1e-5, .5
        for _ in range(40):
            mu = (lo+hi)/2
            if 2*n*go(mu, c*mu*T)[0] <= 2.**-TARGET*.9: lo = mu
            else: hi = mu
        gain = go(lo, c*lo*T)[1]
        if gain > best[0]: best = (gain, lo, c)
    m = F(int(best[1]*shrink*T*200), 200)/T; num, den = m.numerator, m.denominator; D = den**T
    raw = [(den-num)**a*(den+num)**(T-a) for a in range(T+1)]
    k = round((T-best[2]*float(m)*T)/2); mid = raw[k]     # centre at an integer level
    A, B = mid*r.denominator//r.numerator+1, mid*r.numerator//r.denominator
    g = [max(A, min(B, z)) for z in raw]; cb = [comb(T, a) for a in range(T+1)]
    tot = sum(u*v for u, v in zip(cb, g)); full = D*2**T
    tv = F(sum(cb[a]*abs(g[a]*full-raw[a]*tot) for a in range(T+1)), 2*tot*full)
    gain = F(sum(cb[a]*g[a]*(T-2*a) for a in range(T+1)), tot*T)
    assert F(B, A) <= ELOW[eps]
    if 2*n*tv > F(1, 2**TARGET): return purified(T, n, eps, shrink*.997)   # rounding of the centre
    return gain, (1/gain**2-1)/(4*n)

def approximate(T, n, eps, d0):
    """Independent randomized response, whole row (eps,d0)-LDP by the exact binomial privacy profile."""
    getcontext().prec = 60; E = Decimal(eps).exp(); cb = [comb(T, a) for a in range(T+1)]
    def ok(m):
        p = (1+m)/2; q = 1-p; P = [cb[a]*p**(T-a)*q**a for a in range(T+1)]
        return sum(max(Decimal(0), P[a]-E*P[T-a]) for a in range(T+1)) <= d0
    lo, hi = Decimal(0), Decimal(1)/2
    for _ in range(36):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return float(lo), float((1/lo**2-1)/(4*n))

def threshold(T, n, eps):
    """Smallest MSE over density two-level thresholds, no leakage target."""
    _, w, _ = levels(T); s = T-2*np.arange(T+1); best = 0
    for c in range(-2, T, 2):
        q = w*np.where(s >= c, exp(eps), 1.); best = max(best, (q@s)/q.sum()/T)
    return (best**-2-1)/(4*n)

def exact_equality(T, n, eps):
    """Any decoder, D = 0, pure LDP: van Trees with the cosine-squared prior, corrected for the empirical mean."""
    g = tanh(eps/(2*T)); info = n*g*g/(1-g*g)+3.1415927**2
    return (info**-.5-n**-.5)**2/4

def row(a):
    T, n, eps = a; g, r = purified(T, n, eps); ga, ra = approximate(T, n, eps, Decimal(10)**-10)
    out = dict(eps=eps, T=T, n=n, equality_lower=exact_equality(T, n, eps), approx=ra, clipped=float(r), threshold=threshold(T, n, eps))
    for h in range(2, 15, 2):
        mu, lo = search(T, h, float(ELOW[eps])); res = None
        for shrink in (.997, .99, .98, .96, .93):
            res = certify(T, n, h, eps, mu*shrink, lo)
            if res: break
        if res and res['ok']:
            out.update(mask=float(res['risk']), h=h, leakage_bits=round(res['bits'], 2), mask_gainT=float(res['gain']*T),
                       approx_gainT=ga*T, clipped_gainT=float(g*T)); break
    return out

CASES = [(256, 2**16, 4), (512, 2**18, 4), (1024, 2**20, 4), (256, 2**20, 1), (256, 2**20, 2), (256, 2**20, 4)]
if __name__ == '__main__':
    if len(sys.argv) > 1: print(row(tuple(map(int, sys.argv[1:4])))); sys.exit()
    from multiprocessing import Pool
    from pathlib import Path
    with Pool(6) as p: rows = p.map(row, CASES, chunksize=1)
    with (Path(__file__).parent/'compare.csv').open('w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
    for r in rows: print({k: (float('%.5g' % v) if isinstance(v, float) else v) for k, v in r.items()})
