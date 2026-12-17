"""Generic projection of the formal test columns and shared costs of the low responses."""

from fractions import Fraction as F
from math import comb
from compression import sample_bound


def budget(m, r, y, low):
    """Check the probability, degrees and dimension charges for one family."""
    s = r+m-1
    assert m*r*comb(3200, r)*3**s < 2**180
    assert 12*(sample_bound(m, r, 60, low) + F(1, 2**(60-r))) < F(1, 200)
    D = 2**14
    assert F((D+r*(D-1))**m, (D-1)**(m-1)) < 2**57
    assert 12*(2*m*D**m + 20*2**143) < 2**164
    assert 4*y + 128*r + m < D
    for e in (r-1, 2*r-1):
        costs = [y + (low+1)*w + e*min(2, w) + (m-w)*s for w in range(m+1)]
        print(m, r, "pencil allowance", e, "costs", costs)
    return max(costs)


assert budget(8, 11, 400, 15) == 582
assert budget(11, 14, 200, 20) == 512

# Lengths for the first option, before inserting new measurements or masking blocks.
D = 12*582 + 149
growth = D-11*370
cost = 192*D + 16*growth + 60*576 + 384*448 + 16*2896 + 15*208 + 4096
print("right spare", 2**21-cost)
assert 2**21-cost > 410000
