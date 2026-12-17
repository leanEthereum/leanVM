"""Interpolation costs for the exhaustive high-multiplier test."""

from fractions import Fraction as F

total = F(0)
for s, e, low in [(1, 5, 60), (4, 4, 61)]:
    assert low + e > 64
    width = 64*56+e
    assert width < 4096
    bound = sum(F((2**e-1)*(64*j+e-1), 31*2**(23-s)-j*2**(4-s)) for j in range(57))
    print("shift", s, "positions", width*64, "loss in millionths at most", (bound*10**6).__ceil__())
    total += bound
assert total < F(119,1000)
