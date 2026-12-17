"""Ranks forced by interpolation at 57 distinct query quotients in the early range."""

from fractions import Fraction as F

N = 2**24 - 2**17
D = 23
Q = 57
SIZE = 4096


def ceiling_exp(p):
    """Smallest r with p at least 2^-r, for 0 < p <= 1."""
    b = p.denominator.bit_length() - p.numerator.bit_length()
    if p.numerator << b < p.denominator:
        b += 1
    assert F(1, 2**b) <= p < F(2, 2**b)
    return b


def root_bound():
    """Propagate an upper bound on E[2^-R] for binary rank R."""
    z = F(1, 2**128)
    for j in range(2, Q):
        assert 64*j + D <= SIZE
        r = ceiling_exp(z)
        assert r >= 128
        top = r + D - 2 - j + F(N - r + 2, 2**D)
        assert top > 2
        z *= top / (N - j)
        if j+1 in (3, 8, 16, 32, 48, 57):
            b = ceiling_exp(z)
            print("points", j+1, "rank", b, "failure per million below", (10**6*z*2**(b-1)).__ceil__())
    return z


if __name__ == "__main__":
    z = root_bound()
    b = ceiling_exp(z)
    assert b == 957 and z * 2**956 < F(713,1000)
    assert z * 2**828 < F(1, 2**128)
    print("failure at b-128, in units of 2^-128, below", (1000*z*2**(b-1)).__ceil__(), "per thousand")
