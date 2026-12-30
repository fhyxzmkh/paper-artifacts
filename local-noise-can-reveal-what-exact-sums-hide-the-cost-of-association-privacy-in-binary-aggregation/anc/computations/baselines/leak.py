"""Equal-total test against masks Y = x * U whose density is R on {sum U >= c} and 1 elsewhere.
World A: half the users are all +1, half all -1.  World B: half are +1 on block V and -1 off V, half the opposite.
Every raw column total is n/2 in both worlds.  With P, M the released block sums the test looks at sign(P*M).
World B is world A with the columns off V flipped, so accuracy = max(a,1-a), a = P_A(PM<0)+P_A(PM=0)/2.
Finite n: 2-D FFT in double precision (rows are i.i.d. up to a sign, so the characteristic function is |phi|^n)."""
import numpy as np
from math import lgamma, log, exp, sqrt, pi, atan

def mask(T, R, c):
    k = np.arange(T+1); lb = np.array([lgamma(T+1)-lgamma(i+1)-lgamma(T-i+1) for i in k])
    q = np.exp(lb-T*log(2))*np.where(2*k-T >= c, R, 1.)
    q /= q.sum(); return q, float(q@(2*k-T))/T, lb

def accuracy(T, R, c, n, size):
    q, mu, lb = mask(T, R, c); a = (T+1)//2; b = T-a
    la = [lgamma(a+1)-lgamma(i+1)-lgamma(a-i+1) for i in range(a+1)]
    lc = [lgamma(b+1)-lgamma(i+1)-lgamma(b-i+1) for i in range(b+1)]
    grid = np.zeros((size, size))                       # indices are numbers of + signs in the two blocks
    for i in range(a+1):
        for j in range(b+1):
            grid[i, j] = q[i+j]*exp(la[i]+lc[j]-lb[i+j])
    assert abs(grid.sum()-1) < 1e-10
    f = np.fft.rfft2(grid); f = np.abs(f)**n             # half rows x=+1, half x=-1: sum of (i-i', j-j')
    p = np.fft.irfft2(f, s=(size, size)); idx = np.fft.fftfreq(size, 1/size).round()
    s = np.sign(idx)[:, None]*np.sign(idx)[None, :]      # P = 2*(sum i - sum i'), so sign(P) = sign(index)
    acc = p[s < 0].sum()+.5*p[s == 0].sum()
    edge = np.abs(p[size//2-2:size//2+2]).sum()+np.abs(p[:, size//2-2:size//2+2]).sum()
    return max(acc, 1-acc), mu, edge

def limit(eps):
    k = (exp(eps)-1)/(exp(eps)+1); return 2/pi*atan(1/sqrt(1-2*k*k/pi))

if __name__ == '__main__':
    print('eps mechanism  T  n  gain*sqrt(T)  accuracy  fft-edge-mass')
    for eps in (1., 2., 4.):
        R = exp(eps); print('eps', eps, 'half-space limit n,T->inf: %.4f' % limit(eps))
        for T in (17, 65, 129):
            best = max(range(-1, T, 2), key=lambda c: mask(T, R, c)[1])
            for name, c in (('half-space', 1), ('risk-optimal(c=%d)' % best, best)):
                for n, size in ((100, 512), (1000, 1024), (10000, 4096)):
                    if T == 129: size = min(4096, 2*size)
                    if n == 10000 and T != 65: continue
                    acc, mu, e = accuracy(T, R, c, n, size)
                    print(eps, name, T, n, '%.4f' % (mu*sqrt(T)), '%.4f' % acc, '%.1e' % e)
