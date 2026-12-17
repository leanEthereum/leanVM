"""Room and selection bounds for three blocks of opening masks on each edge."""

from collections import Counter
from fractions import Fraction as F

from compression import sample_bound


def loss(n):
    return F(1, 2**n)


q = 2**192
second_fold = sum(loss(512-8*j) for j in range(61))
second_polar = sum(loss(512-320-j) for j in range(61))
selection = 12*(3*sample_bound(2, 51, 60, 160) + loss(52) + loss(78)
                + second_fold + second_polar + 4*loss(16))
print("selection loss per million at most", (10**6*selection).__ceil__())
assert selection < F(1, 100)
# Probe estimate with the selection loss above.
from probes import bound
assert 12*sum(bound(b) for b in range(8))/(1-selection) < loss(144)

B = 65536
slots = range(16)
fixed = range(3*4096+1792, 3*4096+2048)
shared = range(11*4096+1792, 11*4096+1792+144)
active, toggled = set(), set()


def mark(b, start, n, order=True):
    """Set full mode for every pack intersecting a range of calls."""
    assert 0 <= start < start+n <= B
    u = B*b+start
    active.update(range(u//16, (u+n+15)//16))
    if order:
        assert u%2 == n%2 == 0
        rows = range(u, u+n, 2)
        assert toggled.isdisjoint(rows)
        toggled.update(rows)


for b in (4, 5, 6):
    for j in range(4096):
        mark(b, 16*j, 2)
        if j < 320:
            for a in (2, 4, 8):
                mark(b, 16*j+a, 2)
assert len(toggled) == 3*5056
assert 3*4096-3648 >= 140 and 2*192-140-2*144 == -44
u = F(q, q-1)
count = F((2**140+6*2**144)*14, q-1) + u**2*loss(44) + u*loss(96)
assert count < loss(30)
# The numerator in the small correction for a block of 5056 pairs is
# bounded by two in tree-energy.py.
assert 2**4224*((1+loss(5056-385))**3-1) < loss(383)

for b, s, n, m in [(0, 4, 1, 800), (1, 16, 2, 400), (2, 64, 8, 100),
                    (3, 256, 32, 25), (7, 1024, 56, 14)]:
    for j in range(4*m):
        mark(b, j*s, 2*n)
        mark(b, j*s+(2 if s == 4 else s//4), 2 if s == 4 else 6, False)
    mark(b, B-2048, 1536)
for b, s in [(8,4096), (9,16384), (10,16384), (12,16384)]:
    for j in range(12 if b == 8 else 4):
        mark(b, j*s, 1024)
        mark(b, j*s+s//4, 1024)
mark(8, 12*4096, 1536)
assert active.isdisjoint(fixed) and active.isdisjoint(shared)
assert all(i//8 in active for i in range(4992))
hist = Counter(i//B for i in toggled)
assert set(hist) == set(range(11)) | {12}
assert min(hist.values()) >= 1344
assert len(active)*16 == 190272+2*B
swaps = 540992+8*2*5056
assert swaps <= 1046144
print("full mode", len(active)*16, "swaps", swaps)


def template(g):
    """Use a triple of blocks plus a new multiplier in the adjacent group."""
    a = set(range(g*16384, g*16384+12288))
    h = (g ^ 1)*16384+12288
    extra = set(range(h, h+120))
    assert a.isdisjoint(extra)
    assert all((i>>14) & 1 == g%2 for i in a)
    assert all((i>>14) & 1 != g%2 for i in extra)
    return a | extra


def even(a):
    return sum((i >> 1) & 1 for i in a)*2 == len(a)


assert all(even(template(g)) for g in range(4))
assert all(template(g).isdisjoint(fixed) and template(g).isdisjoint(shared)
           for g in range(4))
assert len(set.union(*(template(g) for g in range(4)))) == 4*12408
assert even(fixed) and even(shared)
grid = {p for p in range(0, 2*B, 2) if ((p>>9) & 7) != 3}
grid |= {16384+2*j+1 for j in range(512)}
assert len(grid) == 57344+512 and grid.isdisjoint(fixed) and grid.isdisjoint(shared)
budget = 2*(len(grid)+12408)
assert budget == 128800+2*(12408-6544)

matched = {0:10, 1:11, 4:8, 6:8, 9:8, 12:8, 15:8}
assert sum(matched.values()) == 61
assert len(matched) == 7 and max(matched.values())*2320+800+144+2656 <= B
left = (61+96)*2320 + 800 + 7*144
assert 7*B-left == 92704
bins = [(s, g) for s in range(2,16) for g in range(3 if s in matched else 4)][:50]
assert len(bins) == 50
for half in (0,1):
    free = []
    for s in slots:
        used = set(shared)
        if half == 0:
            used.update(fixed)
        if s in (0,1):
            more = {p%B for p in grid if p//B == half}
            assert used.isdisjoint(more)
            used.update(more)
        if half == 1 and s in (2,3):
            assert used.isdisjoint(template(1))
            used.update(template(1))
        if half == 0:
            for t, g in bins:
                if t == s:
                    assert used.isdisjoint(template(g))
                    used.update(template(g))
        assert even(used)
        cost = 2896*(s == 0)
        if half == 0:
            cost += 2896*matched.get(s,0)
        else:
            cost += 400*(s > 0)+2896*(s > 1)
        free.append(B-len(used)-cost)
    print("available before bus", half, free)
    assert min(free) >= 2656
    if half == 1:
        assert all(sum(free[i::4]) >= 8*2896 + 2656 for i in range(4))
        assert sum(free)-4*8*2896 > 61*2896+2656

# Other ordinary coefficient sets are exactly the ones in combined.py --narrow.
D = 12*455+70+8+78
steps = D-11*122
right = (192*D+16*steps+61*576+24*208+budget+16*2896+15*400
         + 50*12408+4096+2*2304)
assert 2**21-right == 393328-52*(12408-6544)
assert 2**21-right > 2656
print("right free", 2**21-right)
base_change = (50*6-9*3+2*3)*(12408-6544)
extra_counts = 2*B*11+4*8*2*5056
saved = 9*61*2320-13*61
remaining = 2223858-base_change-extra_counts+saved
print("remaining cells", remaining)
assert remaining > 65536
