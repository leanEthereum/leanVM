"""Integer rank count for a batch of 2^22 calls with public choices of pairs."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import sys

from quadratic import count, cover, distance, loss, pairs, rank, short_list


def ceil_log(n):
    return (n - 1).bit_length()


slots = (2, 3, 5, 7, 8, 10, 11, 13, 14)
three = "--cut" in sys.argv
many = "--groups" in sys.argv or three
shared_rows = "--shared" in sys.argv or many
fresh = "--fresh" in sys.argv or shared_rows
wide = "--wide" in sys.argv or fresh
restriction = 192 * (3 if wide else 2)
last_minor = 58 if wide else 57


def dimension(indices):
    return rank(value for (i, j), value in pairs.items() if i in indices and j in indices)


assert dimension(slots) == 24
assert min(dimension(set(slots) - {i}) for i in slots) == 21
assert min(dimension(set(range(16)) - {i}) for i in range(16)) == 30
assert len({v for (i, j), v in pairs.items() if i in slots and j in slots}) == 36
assert all(pairs.values())

# At most one of 12 labels and two choices of slot set per test need the indicated
# estimates. Both powers and all counts are rounded against the claimed margin.
charge = 28
last_charge = 160 if fresh else charge
edge_loss = 9 if fresh else 21
short = {(9, 10): (12, 344), (9, 11): (20, 527), (16, 9): (11, 312), (16, 10): (18, 491)}
covers = {
    (9, 12): (9, 15), (9, 13): (16, 5), (9, 14): (21, 3), (9, 15): (30, 3),
    (9, 16): (20, 21), (9, 17): (13, 49), (16, 11): (9, 15), (16, 12): (14, 7),
    (16, 13): (20, 3), (16, 14): (27, 3), (16, 15): (21, 17),
}


def pack_part(n, k):
    """A rank bound on n slots, leaving off the common loss from the last hybrids."""
    g = 2**max(0, 15 - k)
    saving = 0
    by_size = [0]*13
    key = (n, k)
    if many and (key in short or key in covers):
        from groups import savings
        by_size = savings(n, k)
    elif key in short or key in covers:
        w = min(distance(k - 1, j, charge, n) for j in range(1, 13))
        if key in short:
            saving = g * short_list(w, *short[key])
        else:
            saving = g * cover(w, *covers[key])
    out = [0]
    for s in range(1, 13):
        b = saving + by_size[s] - 192*s - last_charge
        if k <= 11:
            start_charge = (147 if k == 6 else 150) if fresh and s == 1 else last_charge
            for j in range(16-k):
                d = min(184*s, (10*n - 11) * 2**(k-1+j) // 10 - 4)
                b = max(b, (g >> j)*(d-2-start_charge) - 1 - 192*s - last_charge)
        out.append(max(0, b))
    return out


def pack_bounds(k):
    a = pack_part(9, k)
    b = pack_part(16, k) if k < 16 else [0]*13
    v = [0] + [a[i]+b[i]-restriction for i in range(1, 13)]
    assert min(v[1:]) > (6800 if fresh else 10000)
    print("split", k, "lower bounds", v[1], v[6], v[12])
    return v


bounds = list(map(pack_bounds, range(1, 18)))
right = [0] + [192*(last_minor*j-34-int(wide)) for j in range(1, 13)]
top = [2*192*11*j for j in range(13)]
end = 192*12*(32+2*17+(11 if three else 8)) + 450
if three:
    from cut import classes, shifted_count
elif shared_rows:
    from shared import shifted_count


def paired(r):
    """The two sides use disjoint rows and columns before taking the kernel."""
    return [(r[i]+r[j], (comb(12, i)*comb(12, j)) << (192*(i+j)))
            for i, j in product(range(13), repeat=2) if i+j]


joint = list(map(paired, bounds[:-1]))


def later(u):
    """Upper count in bits for all terms after the first product and parity group."""
    if shared_rows:
        # Fix the top coefficients before bounding differences.
        return (sum(sum(w for r, w in terms if r <= 2*u).bit_length() for terms in joint)
                + count(u, bounds[-1]) + shifted_count(u, right))
    return (sum(sum(w for r, w in terms if r <= 2*u).bit_length() for terms in joint)
            + count(u, bounds[-1]) + count(u, right) + count(u, top, 1536))


breaks = {0, end}
for terms in joint:
    breaks.update((r+1)//2 for r, _ in terms if r <= 2*end)
for v in (bounds[-1], right, top):
    breaks.update((r+1)//2 for r in v if r <= 2*end)
if shared_rows:
    shifts = {s for s, _ in classes} if three else {1056*i for i in range(13)}
    for shift in shifts:
        breaks.add(shift)
        breaks.update((r+1)//2-shift for r in right if (r+1)//2 >= shift)
edges = sorted(breaks)
points = sorted(breaks | {x-1 for x in breaks if x})
steps = [(u, later(u)) for u in points]
uncharged = min(u-l for u, l in steps if u >= (768 if three else 1056 if shared_rows else 192*11))
print("minimum margin without the product count", uncharged)
assert uncharged >= 470


def profiles(n):
    """Maximum probability of missing every edge of a graph with a given size."""
    counts = [1]
    for j in range(1, n+1):
        new = [0] * (len(counts) + j - 1)
        for e, c in enumerate(counts):
            new[e] = max(new[e], c*4)
            new[e+j-1] = max(new[e+j-1], c + 3*2**(j-1))
        counts = new
    assert all(x >= y for x, y in zip(counts, counts[1:]))
    return [F(c, 4**n) for c in counts]


miss = {n: profiles(n) for n in (9, 16)}


@cache
def miss_bound(n, e, star):
    """A star has all its edges incident with one vertex. Use the general bound on it."""
    a = miss[n]
    if star or e == 0:
        return a[e]
    assert e >= 2

    def at(d):
        centre = a[e-d]/4 + F(3, 4) * loss(d) * a[max(0, e-d*d)]
        matching = F(5, 8)**((e+2*d-2)//(2*d-1))
        return min(centre, matching)

    return min(a[e], max(at(d) for d in range(1, min(n, e))))


weights = {
    n: min(distance(n, j, 15 + ceil_log(comb(12, j))) for j in range(1, 13))
    for n in (15, 16)
}
if not shared_rows:
    print("old pack weights", weights)
assert F(5, 8)**128 < loss(86)
assert loss(86) + loss(38 if fresh else 85) < loss(4*edge_loss)


@cache
def score(p, n):
    """Lower bound on the negative logarithm of the mean inverse rank power."""
    N = 2**n
    mean = 1 - 2*weights[n]*(1-p)*(1-loss(edge_loss))/N
    assert 0 < mean <= 1
    # Round the mean up first, then compare powers on groups of 4096 positions.
    a = (mean.numerator*2**24 + mean.denominator-1)//mean.denominator
    return (24*4096 - (a**4096-1).bit_length()) * (N//4096)


@cache
def limit(v):
    """Maximum class bit budget before the safety margin on the Fourier sum."""
    # On each interval also check the two integers nearest the bend.
    kink = (v-restriction)//2
    extra = [(u, later(u)) for u in (kink, kink+1) if 0 <= u <= end]
    return min(u-l-min(0, 2*u+restriction-v) for u, l in steps+extra)


def small(n, e):
    return 192*e + ceil_log(sum(comb(n, i) for i in range(e+1)))


def core_cost(e):
    """Bits per label on one parity, allowing the arbitrary extra endpoint."""
    r = (36 - e).bit_length()
    return min(32*192, 8*192+small(36, e), (32-r)*192+ceil_log(comb(36, r)))


def mixed():
    """Some endpoint coefficient is nonzero. Use both restrictions."""
    for e in range(37):
        b = max(e, 36-e)
        saving = score(miss[9][e], 16) + score(miss[9][b], 16)
        yield limit(saving) - 12*core_cost(e) - 1, e


def stars(n, e):
    if not e or e >= n:
        return [False]
    return [True] if e == 1 else [False, True]


def same():
    """All endpoint coefficients vanish. A largest-cost label supplies the rank."""
    for e in range(37):
        for f in range(max(1, e), 121):
            for x in stars(9, e):
                for y in stars(16, f):
                    if y and e and not x:
                        continue
                    b = min(core_cost(e)-192, small(120, f))
                    if x:
                        b = min(b, 10*192+4)
                    if y:
                        b = min(b, 192+4)
                    a = miss_bound(9, e, x)
                    z = miss_bound(16, f, y)
                    saving = max(2*score(a, 16), score(z, 16), 2*(score(a, 15)+score(z, 15)))
                    # At most six ways to qualify at cost at most b, each nested in its cutoff.
                    yield limit(saving) - 12*(b+3), (e, f, x, y)


if shared_rows:
    from shared import certificate
    certificate(miss, miss_bound, core_cost, small, stars, limit, end, uncharged,
                91 if three else 13)
    sys.exit(0)

terms = list(same())
print("same", min(terms), "mixed", min(mixed()))
assert min(terms)[0] >= 395 and min(mixed())[0] >= 395
assert len(terms)+37 < 2**13
assert (end+1) * (loss(470)+2**13*loss(395)) + loss(450) < loss(360)

# The placement below is for the original abstract batch. See combined.py for the VM.
if wide:
    assert 12*(loss(400-122) + loss(1280-61) + 4*loss(16)) + F(1,200) < F(1,100)
    print("larger layout rank count passed")
    sys.exit(0)

# The left holes are seven slots in packs with bit 16 and bit 17 zero.
left = 192*2320 + 2*208
first = 12*2896
assert first + 2656 < 2**16 and 12*2320 + 2656 < 2**16
assert left + 2656 < 7*2**16
grid = 384*448
assert grid//4 + 2048 + 2896 + 2656 < 2**16
assert grid//2 + 4096 + 15*3104 + 2896 + 60*2896 + 2656 < 2**20
dim = 12*720+149
growth = dim-11*370
right_total = 192*dim + 16*growth + 60*576 + grid + 16*2896 + 15*208 + 4096
assert right_total + 2656 < 2**21
assert growth + 16 + 15 + 192 + 2 < 5000
print("left and right spare positions", 7*2**16-left, 2**21-right_total)
assert 12*(loss(30) + loss(1220) + 4*loss(16)) + F(1, 200) < F(1, 100)

# Charges in the joint draw of the independent public tape and the left input pairs.
q = 2**192
assert all((2*loss(n)+loss(265))**10 < loss(10*n-11) for n in (9, 16))
costs = [
    5000*(loss(29) + F(15*2**120*17,q-1) + F(q,q-1)*loss(16)),
    loss(18) + loss(28) + loss(48),
    3*12*17*loss(13),
    (len(short)+len(covers))*17*4096*loss(26),
    (44*17+68)*4096*loss(28),
    loss(20),
]
assert sum(costs) < F(1,5)
print("public failure below", (sum(costs)*1000).__ceil__(), "per thousand")
