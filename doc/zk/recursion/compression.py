"""Integer checks for the symbolic position and segment bounds. No permutation is used."""

from fractions import Fraction
from math import comb


def sample_bound(m, r, n, effective):
    """Probability of losing some rank below r when R minus the extra dimensions is effective."""
    total = Fraction(0)
    for b in range(r):
        t = n - b
        l = effective - b
        assert min(t, l) > 0
        N = t << l
        total += 2 * comb(n, b) * (1 + N * (b + 1)) ** m * Fraction(3 * t, N) ** t
    return total


params = [(8, 10, 400, 25, 33, 36, 36),
          (8, 11, 400, 26, 35, 37, 39),
          (11, 13, 200, 31, 44, 45, 46)]
for m, r, y, n1, R1, n2, R2 in params:
    large = sample_bound(m, r, n1, R1 - r + 1) + Fraction(1, 2 ** (n1 - r))
    small = sample_bound(m, r, n2, R2 - 2 * r + 1)
    print("measurements", m, "failure x 12 below 1 /", int(1 / (12 * max(large, small))))
    assert 12 * max(large, small) < Fraction(1, 200)
    for a, R in ((n1 + r, R1), (n2, R2)):
        dim = y + m * max(a, R + 1)
        print("test columns", a, "full rank threshold", R, "linear dimension", dim)
    D = 2**14
    L = D - 1
    assert 3 * 400 + 128 * r + m < D
    assert 4 * 400 + 128 * r + m < D
    degree = max(Fraction((D + r * L) ** (h + 1), L**h) for h in range(m))
    print("eliminant degree bits", (degree.numerator // degree.denominator).bit_length())
    assert degree < (2**43 if m == 8 else 2**57)
    assert 12 * m * 2 * D**m + 12 * 20 * 2**143 < 2**164
