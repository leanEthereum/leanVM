"""Integer checks of the bounds in joint.md. No hash or proof data enter these checks."""

from fractions import Fraction as F
from math import comb

N = 1 << 17
W = [0, 11000, 22000, 33000, 36000, 42000, 42000, 42000, 42000, 46000,
     49000, 49000, 49000, 49000]


def floor(x):
    return x.numerator // x.denominator


def bits(x):
    """A lower bound on the negative base two logarithm of 1-x."""
    assert 0 <= x < 1
    return F(36, 25) * sum(x**j / j for j in range(1, 65))


# ln(2) < 25/36 by the series for exp(25/36), kept through degree six.
assert sum(F(25, 36) ** k / f for k, f in enumerate([1, 1, 2, 6, 24, 120, 720])) > 2
# Upper bounds on 2^(-v) and lower bounds on 1-log2(1+2^(-v)).
params = [(512, F(7, 8), 372, F(545254, 10**6)),
          (1024, F(1), 414, F(1, 2)), (2048, F(1), 414, F(1, 2)),
          (4096, F(1), 414, F(1, 2)), (8192, F(1, 2), 228, F(707107, 10**6))]
for m, v, a, r in params:
    assert r**v.denominator * 2**v.numerator >= 1
    assert ((1 + r)/2)**1000 * 2**a <= 1

# One starting setting is chosen for each support size before drawing the points.
for s in range(1, 14):
    charge = 147 if s == 1 else 158
    weights = []
    for m, v, a, r in params:
        b = min(a*m//1000, 187*s) - charge
        weights.append(floor((N//m*b - 192*s)/v) - 256)
    assert max(weights) >= W[s]
    assert W[s] >= W[s-1] and (s-1)*W[s] <= s*W[s-1]
    print("support", s, "start", params[weights.index(max(weights))][0], "weight", max(weights))

# A single high-degree exception is included in the counts.
for a, r, bound in [(F(1, 50), 1592, 12058), (F(22, 25), 1597, 2407)]:
    for degree in [192, 64]:
        excess = 0 if degree == 192 else 3072
        p = F(1, 1) - F(1, 2**(1600-r)) / a
        assert p > 0
        assert (1 << (192*(1600-r+r//degree))) < p * a**r * (1 << (bound+excess))

for s in range(1, 14):
    # All active labels here are costly. The other labels are counted separately.
    cost = 310272*s + 18300*(13-s)
    amp = floor(16*N*bits(F(2*W[s]*49, 50*N)))
    if s <= 12:
        assert amp >= cost + 1000
    # No costly labels. At most one degree below 192.
    c = F(72, 25)*floor(F(W[s], s))
    ordinary = min(c*F(15, 16)-197,
                   16*c*F(3, 25)-12058-3072,
                   c/4-2407-1)
    assert c*F(2, 3) > 256
    margin = floor(s*(ordinary-2)-3072)
    assert margin >= 700
    # Polar forms in the second half.
    cross = floor(F(N, 2)*bits(F(2*W[s]*14, 15*N)))
    if s <= 12:
        assert cross >= 8000*s
    print("active", s, "margins", amp-cost if s <= 12 else "unused", margin,
          cross-8000*s if s <= 12 else "unused")

# The two parities of the high half, for one extra endpoint at the first split.
P = N//2
PW = [0, 5300, 10600, 15900, 17800, 20200, 20200, 20200, 20200, 22200,
      22400, 22400, 22400]
for s in range(1, 13):
    charge = 147 if s == 1 else 158
    raw = max(floor((P//m * (min(a*m//1000, 187*s) - charge) - 192*s) / v)
              for m, v, a, r in params) - 256
    assert raw >= PW[s] >= PW[s-1] and (s-1)*PW[s] <= s*PW[s-1]
    assert F(P, 2)*bits(F(2*PW[s]*14, 15*P)) >= 3900*s
    print("parity support", s, "weight", raw)

# Numerical bounds for products on a pack.
assert F(35, 128)**8 * F(7, 16) < F(1, 2**16)
assert F(1, 2**16) + F(1, 2**20) < F(1, 15**4)
assert comb(63, 48) * (1 << 192) < (1 << 240)
assert 13 * 1601 * F(64, 63)**1792 < 2**56
print("All inequalities passed.")
