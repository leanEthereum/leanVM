"""Bounds for recovering a small space of coefficients with two linear solves."""

from fractions import Fraction as F
from math import comb

q = 2**192
first, second = 7*11, 7*7
assert first < 2*51 and second < 51

# The first seven probes give at most 77 rows. Since each round supplies
# only two distinguished coefficients, at most seven dimensions survive.
# The next seven probes leave at most five dimensions.
for w in range(6):
    cost = 200 + second + 16*(11-w) + 2*15 + 14*w + 2*w
    assert cost == 455
assert 12*(7*11+7*7+5*14) < 2**12


def lines(n):
    """Projective count for a vector space of dimension n."""
    return (q**n-1)//(q-1)


projection = 12*(F(lines(5)*lines(8), q**16) + F(lines(11)*lines(16), q**26)
                 + F(lines(2)*lines(7), q**15) + F(7*11+7*7+5*14, q))
assert projection < F(2**12, q)

# Each basis obtained from a kernel uses maximal minors, with the same
# denominator for all solutions. Degrees add over rows, including for
# the first two coefficient tests on A.
y, polar = 200*4, 128
p1 = y+first*polar
w1 = 11*(p1+polar)
p2 = y+second*(w1+polar)
w2 = 11*(max(p1, p2)+polar)
r = p2 + 16*11*polar + 2*15*1728 + 14*5*(w2+polar)
u = 11*(r+polar+w2)
# Only two additional rows per surviving coefficient have this large degree.
degree = 2*r + 2*10*(u+2*r+polar)
print("first and second solve", w1, w2, "readings", r, "coefficients", u)
print("degree bound", degree, "over 12 labels", 12*32*degree)
assert 12*32*degree < 2**(192-141)

# Expected loss from a wider list of positions that uses the paired bases.
for s in range(5):
    width = 2**(16-s)
    N = 127*2**(21-s)
    gain = (1-F(260096, N))**57
    loss = (3648 - width*(1-gain))/(1-F(comb(57,2)*(16 >> s), N))
    print("width", width, "expected loss in thousandths at most", (1000*loss).__ceil__())
