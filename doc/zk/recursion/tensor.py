"""Conditional product in the two-conjugate interpolation note."""

from fractions import Fraction as F
from math import prod

N = 2**24 - 2**17


def lower(numerator, denominator):
    """Estimate for rank fraction numerator / denominator."""
    out = []
    for j in range(2, 57):
        r = 64*j
        bad = r*(r+1)*denominator // (2*numerator)
        assert 0 <= bad < N-j
        out.append(F(N-j-bad, N-j))
    return prod(out)


print("at 18/25, per trillion at least", int(lower(18, 25)*10**12))
assert lower(7, 10) < F(1, 400000) < lower(18, 25)
