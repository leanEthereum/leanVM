"""Finite checks for paper/21-hash-quadratic.md.

1. The embedding products: proj(d_i d_k) = [i = k] e_i, the 120 products with
   i < k span the 31-dimensional kernel of proj, and with the 16 squares they
   span all 47 coefficients.
2. The coordinate counts of the retained vector.
3. The tail inequality of RankBudget.cut_margin_le and the distance 2^-181.
4. The degree budget of the certificate transfer.
"""

from fractions import Fraction as F

# crates/verifier/src/keccak.rs, RMFE_EMBED and RMFE_PROJECT.
EMBED = [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e,
         0x785246, 0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770,
         0x187386, 0x818a16]
PROJECT = [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9,
           0x5cb972e5cb97, 0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690,
           0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750, 0x0ad0c9f715a1,
           0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def proj(p):
    return [bin(p & m).count("1") & 1 for m in PROJECT]


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis)


assert all(e.bit_length() <= 24 for e in EMBED)
prod = {(i, k): clmul(EMBED[i], EMBED[k]) for i in range(16) for k in range(16)}
assert all(p.bit_length() <= 47 for p in prod.values())
for (i, k), p in prod.items():
    assert proj(p) == [int(i == k and j == i) for j in range(16)], (i, k)
off = [prod[i, k] for i in range(16) for k in range(i + 1, 16)]
squares = [prod[i, i] for i in range(16)]
assert rank(off) == 31
assert rank(off + squares) == 47
# The kernel of proj on polynomials of degree at most 46 has dimension 31.
kernel_dim = 47 - rank([sum(proj(1 << c)[j] << c for c in range(47)) for j in range(16)])
assert kernel_dim == 31
e_all = 0
for e in EMBED:
    e_all ^= e
assert e_all == 0xb1b9b1
print("embedding: off-diagonal rank 31, with squares 47, proj kernel 31, e_all", hex(e_all))

# Retained coordinates: per label 31 residual, 1 first endpoint, 34 endpoints,
# 2 segment endpoints and 9 shifted coefficients (6 at the first label).
earlier = 12 * (31 + 1 + 34)
top = 12 * (2 + 9) - 3
assert earlier == 792 and top == 129 and earlier + top == 921
cut_bits = 192 * 12 * (32 + 2 * 17 + 11)
assert cut_bits == 177408 and 192 * 921 == 176832 <= cut_bits
print("retained field elements", earlier + top, "binary", 192 * 921, "budget", cut_bits)

# RankBudget.cut_margin_le.
margin = F(1, 2**470) + 1152 * F(1, 2**410)
total = (cut_bits + 451) * 91 * margin + F(1, 2**450)
assert total < F(1, 2**360)
slack = 0
while total * 2**(360 + slack + 1) < 1:
    slack += 1
print("energy bound below 2^-%d" % (360 + slack))
# Jensen: mean(tv) <= sqrt(mean energy)/2.
print("distance with the good indicator at most 2^-181")

# Transfer degrees: entries below 2^10; twelve minors of order 376, twelve of
# order 58, three of order 78.
deg = (12 * 376 + 12 * 58 + 3 * 78) * 1024
assert deg < 2**23
print("minor degree total", deg, "< 2^23")
# Nondegenerate tapes: 12 labels times (19 rounds, two values each, plus r_1),
# plus three first-label roots, each at most two values.
assert 944 * 2**182 < 2**192
assert 12 * 376 * 24 * 2**174 < 2**192
print("exclusions below 2^-182, sharp readout minors below 2^-174")
