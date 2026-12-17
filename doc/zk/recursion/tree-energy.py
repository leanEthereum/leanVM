"""Energy and position checks for the local tree calculation."""

from fractions import Fraction as F
from math import comb


def loss(n):
    return F(1, 2**n)


k, q, B = 2**64, 2**192, 2**16
# For n <= 2^22 upper bound (1+17/k^(1/2))^n by a geometric series.
assert 2**22 * 17 * loss(32) < F(1, 2)
assert 2*(32000+768) <= B
base = 1 + loss(383)
small = 1 + loss(127)
energy = base
toggles = 768
rows = 2*toggles
sizes = [(4, 1, 800, 2, 790), (16, 2, 400, 6, 790), (64, 8, 100, 6, 790),
         (256, 32, 25, 6, 790), (1024, 56, 14, 6, 770)]
for s, n, m, cells, bits in sizes:
    assert 4*m*s + 2048 <= B
    if s == 4:
        mean = (1+F(2, k))/2
    else:
        assert 2*n <= s//4 and cells <= 3*s//4
        mean = loss(n) + F(2*n+5, k)
    assert mean**m < loss(bits)
    energy *= base*(1 + q**2 * loss(bits))**4
    toggles += 768 + 4*n*m
    rows += 1536 + 4*m*(2*n+cells)
assert (3*4+1)*4096 <= B and 2*512 <= 4096//4
assert 4*16384 == B
factor = F(q, (q-1)**2)
energy *= base * (1 + small**24 * sum(comb(8, r)*(q-1)**r * factor**(3*r)
                                     for r in range(1, 9)))
assert all(3*(r-r//4) >= r+2 for r in range(1, 9))
energy *= base**3 * (1 + small**24 * sum(comb(8, r)*(q-1)**r * factor**(r+2)
                                        for r in range(1, 9)))
assert 0 < energy-1 < loss(360)
toggles += 768 + 24*1024
rows += 2*(768 + 24*1024)
print("energy excess below 2^-360")
print("toggles before d", toggles, "reserved rows before 2d", rows)
