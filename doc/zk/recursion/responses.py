"""Size and probability bounds for recovery by linear equations on the tape."""

from fractions import Fraction as F
from math import comb, log2

from compression import sample_bound


q = 2**192


def hit(b):
    """Upper bound for b sampled pivots and six more dimensions in the image."""
    t = 60-b
    n = t*64
    return 32*comb(60,b) * (1+n*(b+16))**11 * F(3*t,n)**t


def small_projection(m, r, probes):
    """Cover all maps in an m-dimensional family up to rank r."""
    assert probes >= m-1+r
    return sum(m*b*comb(3200,b)*3**probes for b in range(1,r+1))


selection = 12*(sum(hit(b) for b in range(8)) + 3*sample_bound(2,51,60,160)
                + F(1,2**52) + F(1,2**78) + F(1,2**1219) + F(4,2**16))
assert selection < F(1,100)
assert 12*(3*102*51*128+1600)<2**28
assert 6*7 < 51 and 2*25 < 51
assert 5*12+2*15 == 90
assert small_projection(5,7,16) < q/4
assert small_projection(2,7,15) < q/4
assert 5*27*2**90*3**(27+9+4) < q/4
assert 200+11*(16+9)+2*15+2*11 == 527
print("selection loss",float(selection),"rows per label",527)

# Projective classes on a fixed tape. Condition a random matrix on the
# simultaneous symbolic test, which succeeds with probability at least 3/4.
projected = F(q**5-1,q-1)*F(q**8-1,q-1)*F(1,q**16)
projected += F(q**11-1,q-1)*F(q**16-1,q-1)*F(1,q**26)
assert 12*projected*F(4,3)<F(32,q)

# Components with a proper projection of codimension one and at least two.
degree = 4*200+8*128
power = 2281
assert power%2 == 1
one = sum(F((degree+8*power)**c, power**(c-1)) for c in range(1,12))
other = sum(F(2**(11*c), q**2) for c in range(1,13)) + F(2*2**143,q**3)
assert degree+8 < 2**11
assert 2**11*2 < q
lost = 12*11*(one/q+other)
print("log2 projected exceptions below",log2(lost))
assert lost < F(1,2**139)

# Polynomial degrees through a common kernel, the coefficient solutions and
# an image minor. Fixed pivot columns can be checked by the same computation.
assert 505*2048<2**20
assert 11*(2**20+128)<2**24
assert 2**24+2*2**20+128<2**25
assert 527*2**26<2**36
assert 12*20*2**36 < 2**44
assert 12*20*F(2**36,q) < F(1,2**148)
