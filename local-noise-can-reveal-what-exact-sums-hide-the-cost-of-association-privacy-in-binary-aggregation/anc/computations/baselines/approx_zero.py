"""Finite lower bounds for calibrated binary channels with D=0.
Run python approx_zero.py. All inequalities use integer or rational arithmetic.
The final column uses the upper endpoints printed in Table 2 as inputs.
"""
from fractions import Fraction as F
from math import comb, isqrt

# eps, T, n, strictly infeasible equal gain times T (in millionths),
# published risk upper bound (in millionths)
CASES = [
    (4, 256, 2**16, 5142389, 2563),
    (4, 512, 2**18, 7227714, 1269),
    (4, 1024, 2**20, 10187004, 436),
    (1, 256, 2**20, 1377808, 1616),
    (2, 256, 2**20, 2675528, 398),
    (4, 256, 2**20, 5142389, 108),
]


def exp_upper(eps):
    term = total = F(1)
    for j in range(1, 41):
        term *= F(eps, j)
        total += term
    # Each remaining term is at most eps/41 times its predecessor.
    return total + term * F(eps, 41 - eps)


def profile_lower(T, gain, eps):
    p = (1 + gain) / 2
    a, b, d = p.numerator, p.denominator - p.numerator, p.denominator
    upper = exp_upper(eps)
    r, s = upper.numerator, upper.denominator
    weights = [a**i * b**(T-i) for i in range(T+1)]
    return F(sum(comb(T, i) * max(0, s * weights[i] - r * weights[T-i])
                 for i in range(T+1)), s * d**T)


def lower_bound(T, n, eps, cap):
    gain = F(cap, 10**6 * T)
    if profile_lower(T, gain, eps) <= F(1, 10**10):
        raise ValueError("The proposed gain ceiling was not certified")
    return risk_floor(gain, n)


def pure_lower(T, n, eps):
    r = exp_upper(F(eps, T))
    return risk_floor((r - 1) / (r + 1), n)


def risk_floor(gain, n):
    info_upper = n * gain**2 / (1 - gain**2) + F(355, 113)**2
    scale = 10**14
    rms = F(isqrt(scale**2 // info_upper), scale)
    correction = F(1, isqrt(n))
    return max(F(0), rms - correction)**2 / 4


def floor_decimal(x, digits):
    scale = 10**digits
    whole, frac = divmod(int(x * scale), scale)
    return f"{whole}.{frac:0{digits}d}"


if __name__ == "__main__":
    print("eps T n cap*T pure_lower approx_zero_lower mask_upper ratio_lower")
    for eps, T, n, cap, mask in CASES:
        lower = lower_bound(T, n, eps, cap)
        upper = F(mask, 10**6)
        print(eps, T, n, floor_decimal(F(cap, 10**6), 6),
              floor_decimal(pure_lower(T, n, eps), 8), floor_decimal(lower, 8), floor_decimal(upper, 6),
              floor_decimal(lower / upper, 3))
