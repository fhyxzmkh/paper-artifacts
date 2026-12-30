"""Exact finite check of the three-bit postprocessing example on p. 7."""
from fractions import Fraction as F
from itertools import product

cube = list(product((-1, 1), repeat=3))
support = [x for x in cube if abs(sum(x)) == 1]
cov = [[sum(F(y[i]*y[j], 6) for y in support) for j in range(3)] for i in range(3)]
inv = [[F(3, 4)*(1+(i == j)) for j in range(3)] for i in range(3)]
for i, j in product(range(3), repeat=2):
    assert sum(cov[i][k]*inv[k][j] for k in range(3)) == (i == j)
def prob(z, y):
    if y not in support:
        return F(0)
    return (1+sum(z[i]*inv[i][j]*y[j] for i,j in product(range(3), repeat=2))/9)/6
for z in cube:
    assert min(prob(z, y) for y in cube) >= 0
    assert sum(prob(z, y) for y in cube) == 1
    for j in range(3):
        assert sum(y[j]*prob(z,y) for y in cube) == F(z[j],9)
for y in cube:
    marginal = sum(prob(z,y) for z in cube)/8
    assert marginal == (F(1,6) if y in support else 0)
    assert marginal == sum(F(1,12) for j in range(3) if sum(y)-y[j] == 0)
print("All 64 input-output pairs, covariance inverse, mean, normalization, and face mixture checked.")

