"""Three position rounds. Bound two classes of characters and count their common rows."""

from fractions import Fraction as F
from math import comb

from quadratic import count, loss

# At most 5 field coordinates at rank below 16. The other 6 are then unique.
classes = []
for i in range(13):
    for j in range(13-i):
        price = 192*(5*i+11*j)
        price += (comb(12, i)*comb(12-i, j)-1).bit_length()
        shift = 96*(8*i+16*j)
        classes.append((shift, price-shift))


def shifted_count(u, right):
    """Take the maximum over support counts after subtracting half the common rank."""
    return max(cost+count(u+shift, right) for shift, cost in classes if shift <= u)


def check():
    """Costs for the directions, conditional rank bounds and symbolic specialization."""
    from compression import sample_bound
    q = 2**192
    assert len(classes) == 91
    assert min(b for b, _ in classes if b) == 768
    assert 12*(sample_bound(11, 8, 60, 13) + 3*sample_bound(2, 31, 60, 160)
               + loss(52) + loss(78) + loss(1219) + 4*loss(16)) < F(1,100)
    # Three pencils of degree 31. The two sets of 31 rows use only public weights.
    assert 12*(3*62*31*128 + 1600) < 2**28
    assert 2*12*F(q, q-1)**2 < 32
    assert 12*(2*11*2**(14*11) + 20*2**143) < 2**164
    assert 4*200 + 128*8+11 < 2**14
    assert F((2**14+8*(2**14-1))**11, (2**14-1)**10) < 2**57
    costs = [200+14*w+e*min(2,w)+26*(11-w) for w in range(12) for e in (7,15)]
    assert max(costs) == 492
    print("linear dimension", max(costs), "classes", len(classes))


if __name__ == "__main__":
    check()
