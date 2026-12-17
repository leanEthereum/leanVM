"""Exact bounds for the auxiliary family in incidence.md."""

from fractions import Fraction as F
from math import comb, factorial

N = 2**24 - 2**17
M = N//64
assert 24*M < 2**24-1 and 64*M < 2**64-1
assert factorial(1537) > 2**4096
assert 8*24*13+64 == 40*64


def tail(n):
    """Chance that a chosen bucket has at most 24 elements in n groups."""
    return F(sum(comb(n, i)*3**i*5**(n-i) for i in range(25)), 8**n)


repeat = F(56*63, N-56)
upper = F(0)
for r in range(8):
    term = comb(57, r)*repeat**r*tail(57-r)**(8*13)
    upper += term
    print("repeats", r, "upper bound in units of 10^-18", (term*10**18).__ceil__())
upper += comb(57, 8)*repeat**8
print("success per trillion at most", (upper*10**12).__ceil__())
assert upper < F(1, 2**32) < F(1, 400000)

H = 2**63-1


def relation(t):
    """Probability bound for one specified list of t nonzero output maps."""
    return F(2**(40*(t-2)), H**t)


common = H*sum(comb(N, t)*relation(t) for t in range(3, 58))
print("universal common-bit failure per million at most", (10**6*common).__ceil__())
assert common < F(1, 2**14)
assert 127*2**(64+4096) < 2**(2**17-2*4095-14)
charges = F(0)
for d, first in [(2, 6), (3, 10), (4, 16), (6, 25), (8, 36), (10, 50)]:
    total = sum(comb(57, t)*2**(63*d+d*t)*relation(t) for t in range(first, 58))
    charges += total
    print("dimension", d, "from support", first, "units of 2^-64 at most", (total*2**64).__ceil__())
assert charges < F(1, 2**54)
assert 2*F(1, 2**14) + F(1, 2**4) < 1
