"""Exact arithmetic companion to SpinGrid.lean and SpinGap.lean.
Only verifies the four centers and the margins used after perturbation.
"""
from fractions import Fraction as Q
from itertools import product

NAMES = ("A0", "A1", "D", "U")
SEED = dict(zip(NAMES, (Q(1), Q(6, 5), Q(-1), Q(23))))
BETA = Q(42, 100)
FACTOR = Q(2501, 10000)
EPS = Q(1, 10000)


def point(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def chord(i, j):
    return sum((x-y)**2 for x, y in zip(point(SEED[i]), point(SEED[j])))


def dist2(i, j, z):
    return FACTOR * chord(i, j) + z * ((i == "U") != (j == "U"))


def check():
    for i in NAMES:
        x, y = point(SEED[i])
        assert x*x + y*y == 1
        if i != "U":
            assert chord(i, "U") > Q(6, 5)**2
    # All squared comparisons are affine in z, so both endpoints suffice.
    cases = list(product(NAMES, NAMES, (Q(0), 2*BETA**2)))
    largest = max(dist2(*case) for case in cases)
    assert largest < Q(1001,1000)
    assert largest + FACTOR*EPS < Q(1002,1000)
    gaps = []
    for i,j,z in cases:
        excluded = "A0" if i == "D" else "D"
        if j != excluded:
            gaps.append((dist2(i,excluded,z)-dist2(i,j,z), i, j, excluded, z))
    gap,i,j,k,z = min(gaps)
    assert gap > Q(61,10000)
    safe = gap-2*FACTOR*EPS
    assert safe > Q(604,100000)
    assert safe**2 > Q(3,1000)**2 * 4 * Q(1002,1000)
    assert Q(6,5)**2-EPS > Q(119,100)**2
    assert Q(51,100)*Q(119,100) + BETA > Q(102,100)
    print(f"checked {len(cases)} distances, {len(gaps)} comparisons")
    print(f"minimum squared gap {gap} at {i}, kept {j}, excluded {k}, z={z}")
    print(f"after chord perturbation, squared gap >= {safe}")
    print("ordinary cutoff gap > 3/1000")


if __name__ == "__main__":
    check()

