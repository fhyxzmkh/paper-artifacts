"""P0 check of the 600k comparison. Run python -B P0_budget_check.py.
Reuses the existing integer enclosures for quantiles, capped counts,
quota and fixed risk. Independently combines the cells by prefix/suffix
moments and proves the two-cut bound without searching for a maximizer.
No simulation, third-party package or Lean installation is needed.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
import check_v8_wide as cert


def grid_bound(design):
    n, k = design[:2]
    J, B, D, scale = cert.J, cert.B, cert.D, cert.scale
    assert J == 16384 and B == J**2
    prev = cert.caps(0, n, k)
    cells = []
    penalty = 0
    for i in range(1, J + 1):
        x, y = 100*(i-1)**2, 100*i**2
        l, h = cert.quantiles(i, n, design)
        assert 2*D <= l <= h <= 8*D
        if cells:
            assert l <= cells[-1][0] and h <= cells[-1][1]
        now = cert.caps(y, n, k)
        w = now[0] - prev[1]
        zl, zh = now[4] - prev[5], now[5] - prev[4]
        # Keep the diagonal second moment in units 1/(B*scale).
        t = B*(now[3]-prev[2]) - 2*x*zl
        assert w >= 0 and zh >= zl >= 0 and t >= 0
        cells.append((l, h, y-x, w, zh, t))
        penalty = max(penalty, (h-l)*(y-x)**2)
        prev = now

    # Suffix of lows, with later cells contributing through their delta Z.
    suffix = [(0, 0, 0)]
    for l, h, dx, w, z, t in reversed(cells):
        m, q, s = suffix[-1]
        suffix.append((m+l*w, q+l*l*t+2*l*dx*s, s+l*z))
    suffix.reverse()
    # Prefix of highs, with earlier cells contributing through delta x.
    a = b = p = 0
    H = n+1-k
    unit = k*D*scale
    denom = H*B*unit**2
    maxvar = maxf = maxg = 0
    for j, (m, q, s) in enumerate(suffix):
        mean = a+m
        second = (b+q+2*p*s)*scale
        if j == 0:
            origin = mean
        d = mean-origin
        assert d >= 0
        var = (n+1)*(second-B*mean**2)
        f = var + H*B*d*d
        maxvar = max(maxvar, var)
        maxf = max(maxf, f)
        maxg = max(maxg, 5*f-2*d*H*B*unit)
        if j < J:
            l, h, dx, w, z, t = cells[j]
            a += h*w
            b += h*h*t + 2*h*z*p
            p += h*dx
    bound = max(F(2*maxvar, denom)+F(1,25),
                F(5*maxf+maxg, 5*denom))/4
    assert F(k+4,H) < F('.01')
    rounding = F(101*penalty,100*k*D*B**2)
    assert bound < F('.017382083') and rounding < F('.000001567')
    return bound, rounding


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    design = cert.designs[-1]
    assert design == (488000,28,2200000,200,184,28,600000,'.2108',1007)
    n, k, _, r, _, blocks, m, _, _ = design
    N, M = 981572, 860000
    assert 2*n+blocks*(r-1) == N and m < M <= N
    lower = cert.fixed_lower(M,13887)
    cert.quota(design)
    grid, rounding = grid_bound(design)
    upper = grid+rounding+F('1e-7')
    U, L = F('.017385'), F('.017394')
    assert upper < F('.0173837501') < U < L < F('.017394590') < lower
    assert F('0.13887')**2*(F('.901981')-F('.0000011')) > L
    assert 1-F(m,M+1) > F('.30')
    assert F('.000517') < (L-U)/U < F('.000518')
    print("grid, cut rounding, upper, lower (display only)",
          *(float(v) for v in (grid, rounding, upper, lower)))
    print("PASS for every squared-error target in [0.017385, 0.017394]")


if __name__ == "__main__":
    main()
