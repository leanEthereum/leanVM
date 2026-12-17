"""Arithmetic for finite sampling and the linear response calculation in probes.md."""

from fractions import Fraction as F
from math import comb, log2

from compression import sample_bound


def bound(b):
    """Use projective charts, total degree and the hypergeometric probability."""
    t = 60 - b
    n = 512*t
    w = 4*t + 2
    extra = F(w+1, w+1-4*t)
    return (16*11*comb(60, b)*comb((16+b)*n+10, 10)*extra
            * F(comb(t+w, t), comb(n, t)))


q = 2**192
selection = 12*(3*sample_bound(2, 51, 60, 160)
                + F(1, 2**52) + F(1, 2**78) + F(1, 2**1219) + F(4, 2**16))
assert selection < F(1, 100)
assert 12*(3*102*51*128+1600) < 2**28
assert 2*25 < 51
assert 12*65*64*1728 < 2**27
sample = 12*sum(bound(b) for b in range(8))/(1-selection)
print("selection loss", float(selection), "log2 sample exception", log2(sample))
assert sample < F(1, 2**144)

# E has just two maximal proper subfields. Avoid the degree loss by rejection.
assert 192//2 == 96 and 192//3 == 64 and 12*(2**96+2**64) < 2**100
assert 1600//192 == 8
assert 15-8 == 7

# Count bad projections without conditioning the matrices on symbolic properties.
def lines(n):
    """Number of lines of an n-dimensional field space."""
    return (q**n - 1)//(q - 1)


mid = F(lines(5)*lines(8), q**16)
high = F(lines(11)*lines(16), q**26)
low = F(lines(5)*lines(7), q**16)
pencil = F(lines(2)*lines(7), q**15)
tangent = F(15*11, q)
assert 12*(mid+high+low+pencil+tangent) < F(2**12, q)
assert 200+11*(16+15)+2*15 == 571
assert 571+2*11 == 593
assert 571*1728 < 2**20
assert 11*(2**20+128) < 2**24
assert 2**24+2*2**20+128 < 2**25
assert 593*2**26 < 2**36
assert 12*20*F(2**36, q) < F(1, 2**148)
print("finite estimates and degrees passed")
