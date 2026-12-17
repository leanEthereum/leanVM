"""Integer certificates for the switch batch. No implementation of a permutation is used."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

# The public embedding from crates/verifier/src/keccak.rs.
embedding = [
    0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246,
    0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16,
]
projection = [
    0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7,
    0x65cb972e5cb9, 0x5cb972e5cb97, 0x6690aec7cd21, 0x5d8f9a42bb1f,
    0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750,
    0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000,
]


def product(a, b):
    """Multiply two binary polynomials."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c


def rank(columns):
    """Binary dimension of a span."""
    t = {}
    for a in columns:
        while a:
            j = a.bit_length()
            if j not in t:
                t[j] = a
                break
            a ^= t[j]
    return len(t)


for i, a in enumerate(embedding):
    for j, b in enumerate(embedding[:i+1]):
        image = sum(((product(a, b) & mask).bit_count() % 2) << k
                    for k, mask in enumerate(projection))
        assert image == (1 << i if i == j else 0)
pairs = {(i, j): product(embedding[i], embedding[j]) for i, j in combinations(range(16), 2)}
assert rank(pairs.values()) == 31
assert rank(v for (i, j), v in pairs.items() if i >= 2) == 29
assert [e for e in pairs if rank(v for f, v in pairs.items() if f != e) < 31] == [(2, 3), (4, 5)]

# Greedy growth with at most s labels left that can grow on one edge.
dim = 12 * 1623 + 70 + 1 + 78
remaining = [0] + [min(dim, 1600*s + 12*13 + dim - 19200) for s in range(1, 16)]
steps = sum(F(remaining[s] - remaining[s-1], s) for s in range(1, 16))
assert steps < 5534
right = 192*dim + 16*5533 + 384*448 + 17*2896 + 15*208
assert right == 4080912
assert 2**22 - right == 113392
assert right + 32*2320 + 2656 < 2**22
assert 384*224 + 2896 + 16*2320 + 2656 < 2**17
assert 384*448 + 18*2896 + 2656 < 2**18 - 2**15 - 256
assert 96*2320 + 2*208 + 2656 < 2**18 - 2**15 - 256

# For z=i/512 use a/1000 <= log2(2/(1+z)), b/1000 >= log2(1/z).
tests = []
for i in range(1, 512):
    a = (1024**1000 // (512+i)**1000).bit_length() - 1
    b = ((512**1000-1) // i**1000).bit_length()
    tests.append((a, b))


def distance(n, s, charge, low=1):
    """Lower bound on weight with n random ratios and a low list of given length."""
    return max(
        (2**(n-j) * (min((low << j)*a//1000, (192-j.bit_length())*s) - charge)
         - 192*s) * 1000 // b
        for j in range(1, n+1) for a, b in tests
    )


def single(n):
    """One label with two disjoint trials on six low bits and two extensions."""
    j = (n-6)//2
    return distance(j, 1, 77, 64) << (n-j-6)


weights = {
    15: [0, 3450, 6900, 9450] + 9*[9950],
    17: [0, 18200, 33800, 42000, 45000, 47000, 48000] + 6*[49000],
}
for n, w in weights.items():
    assert len(w) == 13
    assert single(n) >= w[1], (n, single(n))
    for s in range(2, 13):
        assert distance(n, s, 158) >= w[s], (n, s, distance(n, s, 158))
        assert w[s-1] <= w[s] and w[s-1]*s >= w[s]*(s-1)


def block_bound(k, s):
    """Start by grouping 2^j blocks, cap before multiplying further groups."""
    g = 2**(17-k)
    charge = 148 if s == 1 else 159
    best = 0
    for j in range(18-k):
        lost = 2**max(0, 7-k-j)
        d = min(184*s, 129*2**(k-1+j)//10 - 4)
        b = d - 2 - charge
        best = max(best, (g >> j)*b - d*lost - 1 - 192*s - charge)
    return best


def low_weight(k):
    n = k-1
    w = distance(n, 1, 147, 14)
    if n >= 10:
        j = (n-3)//2
        w = max(w, distance(j, 1, 78, 112) << (n-j-3))
    return min(w, *(distance(n, s, 158, 14) for s in range(2, 13)))


def short_list(w, h, x):
    """Use x/1000 for both thresholds."""
    assert x**(2*h)*2**37 > 1000**(2*h)
    return min(36*w*(1000-x)//25000, 192*(h-7)-20) - 25


def cover(w, d, p):
    """For the weighted subspace argument take the relative mass p/100."""
    # Keep 1/64 in reserve. Each restriction reduces dimension by d+1.
    depth = 1
    while p**depth * 2**(depth*(d+1)) <= 100**depth * 2**1606:
        depth += 1
    codim = (2**6 * 100**depth // p**depth).bit_length()-1
    r = 1280 - 2*codim
    loss = 2 + d*(192-d) + 7
    saving = 36*w*(3200-32*p-100)//80000
    return max(0, min(saving, (192-2*d)*r-loss) - loss - 5)


def large(k):
    """Saving over all blocks before counting coefficients."""
    w = low_weight(k)
    if k in (9, 10, 11):
        h, x = {9: (8, 210), 10: (10, 281), 11: (14, 402)}[k]
        gain = short_list(w, h, x)
        return w, (2**(17-k)-1)*gain
    d, p = {12: (9, 15), 13: (12, 9), 14: (20, 3), 15: (25, 3),
            16: (23, 17), 17: (15, 44), 18: (10, 68)}[k]
    g = 2**(17-k) if k < 18 else 1
    return w, (g-1)*cover(w, d, p) + cover(max(0, w-4096), d, p)


def pack_bounds(k):
    w, high = large(k) if k >= 9 else (0, 0)
    v = [0]
    for s in range(1, 13):
        b = block_bound(k, s) if k <= 11 else 0
        v.append(max(b, high-192*s-159)-384)
    if __name__ == "__main__":
        print("pack", k, "low weight", w, "ranks", v[1], v[2], min(v[3:]), v[-1])
    assert min(v[1:]) >= 10000
    return v


bounds = [pack_bounds(k) for k in range(1, 19)]
right_bounds = [0] + [192*(13*s-2) for s in range(1, 13)]


def count(u, ranks, bits=192):
    n = sum(comb(12, s) << (bits*s) for s in range(1, 13) if ranks[s] <= 2*u)
    return n.bit_length()


def later(u):
    """Logarithm of the number of choices after dropping the product coefficient."""
    # For the segment the difference with zero itself already has rank <= u.
    return (sum((2 if k < 18 else 1)*count(u, r) for k, r in enumerate(bounds, 1))
            + count(u, right_bounds) + count(u, [2*768*s for s in range(13)], 384))


def histograms():
    """Each item gives a class, a count exponent, a lower mean and a sample size."""
    # Only the products invisible on the fourteen slots.
    for s in range(1, 13):
        yield ("missing", s, 384*s+12, 148*weights[15][s]//100, 2**15)
    # Both graphs small on every label.
    yield ("small", 0, 781*12, 2*(98*weights[17][1]//100-128), 2**18)
    # At least one large graph, no label with two large graphs.
    yield ("single", 0, 974*12, 171*weights[17][1]//100-128, 2**17)
    # Some labels have a large graph on both parities.
    for s in range(1, 13):
        yield ("both", s, 6144*s+974*(12-s)+12, 2*(171*weights[17][s]//100-128), 2**18)


def exponent(u, m, mu, n):
    """Expected count of characters with rank at most 2u, in log base two."""
    return m - 72*max(0, mu-u-192)**2//(25*n)


def margins():
    # On [a,b) the bound on the later choices is constant. For each class the
    # margin is convex, with minimum near mu-192-25*n/144 or at an endpoint.
    end = 161280 + 400
    breaks = sorted({0, 768, end} | {768*s for s in range(1, 13)} |
                    {(r+1)//2 for v in bounds + [right_bounds] for r in v if r <= 2*end})
    endpoints = set(breaks[:-1]) | {b-1 for b in breaks[1:]}
    plain = min(u-later(u) for u in endpoints if 768 <= u)
    print("other choices", plain)
    for kind, s, m, mu, n in histograms():
        def gap(u):
            return u-later(u)-exponent(u, m, mu, n)
        points = set(endpoints)
        points.add(max(0, mu-192-25*n//144))
        points.add(max(0, mu-193-25*n//144))
        worst = min(points, key=gap)
        print(kind, s, gap(worst), "at", worst)
        assert gap(worst) >= 600
    return plain


if __name__ == "__main__":
    assert margins() >= 380

# Unconditional charges before dividing by the public acceptance probability.
q = 2**192


def loss(n):
    return F(1, 2**n)


assert 6*loss(32) + loss(27) < F(1, 10**8)
assert F(3, 4)**640 < loss(265)
assert (2*loss(14) + loss(265))**10 < loss(129)
assert F(49, 50) <= F(99, 100)
assert F(148, 100) <= F(3, 2)*F(99, 100)
assert F(171, 100) <= F(7, 4)*F(99, 100)
charges = [
    F(2**22 + 12*(6*2**42 + 15), q-1),
    2**22 * 3 * 2**27 * loss(192),
    2*18*4096*loss(156),
    2*12*((F(6*2**64, q-1))**2 + 2*(6*loss(75))**2),
    10*18*(12*loss(145) + 4096*loss(156)),
    8*12*((F(3*2**112, q-1))**3 + 3*(9*loss(76))**2),
    (22*18+36)*(12*loss(148)+4096*loss(159)),
    3*12*14*2**40*loss(192),
    7*12*2**14*1280*loss(192),
]
assert sum(charges) < loss(133)
assert 5800*(F(q, q-1)*loss(16) + loss(29) + F(15*2**120*17, q-1)) + 2*loss(18) + loss(60) < F(1, 10)
assert (sum(charges) + loss(179))*F(10, 9) < loss(132)
if __name__ == "__main__":
    print("All inequalities passed.")
