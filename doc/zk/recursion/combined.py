"""Fit the switched calls, order bits and cells of the combined paper placement.

This checks integer counts. It does not test the public rank hypothesis.
"""

from collections import Counter
from fractions import Fraction as F
from sys import argv

narrow = "--narrow" in argv
probes = "--probes" in argv or narrow
responses = "--responses" in argv or probes
early = "--early" in argv or responses
three = "--cut" in argv or early
bands = "--bands" in argv or three

M, L = 2**22, 2**24
B = 2**16
quarter = M//4
assert 16*B == quarter
leaders = (0, 4, 9, 12, 17, 20, 24, 28)
seconds = (1, 5, 7, 11, 21, 23, 29)
others = sorted(set(range(30)) - set(range(13, 17)) - set(leaders) - set(seconds))
assert len(others) == 11
assert [(c+2)//4 for c in leaders] == list(range(8))
assert [c//4 for c in leaders] == list(range(8))
assert [(c+2)//4 for c in seconds] == [0, 1, 2, 3, 5, 6, 7]
assert not set(leaders).intersection((8, 25))

# All the leaders can use the same calls. Select the first row of each pair.
pairs = set()
state = set()


def mark(block, start, n, order=True):
    """Select n consecutive rows in the second quarter and round modes out to packs."""
    assert 0 <= block < 16 and 0 <= start < start+n <= B
    i = block*B + start
    state.update(range(i//16, (i+n+15)//16))
    if order:
        assert start%2 == n%2 == 0
        places = range(i, i+n, 2)
        assert pairs.isdisjoint(places)
        pairs.update(places)


if three:
    for j in range(4096):
        mark(1, 16*j, 2)
    for j in range(320):
        for offset in (2, 4, 8):
            mark(1, 16*j+offset, 2)
else:
    mark(0, 0, 2*4096)
    for j in (12, 13, 14):
        mark(0, 2 << j, 2*320)
d = 57*64 + 3*192
assert d+768 <= len(pairs) == 5056
assert 4096 - 57*64 >= 140 and 3*192-140-3*160 == -44
for b, s, n, m in [(1, 4, 1, 800), (2, 16, 2, 400), (3, 64, 8, 100),
                   (4, 256, 32, 25), (5, 1024, 56, 14)]:
    if three and b == 1:
        b = 0
    for h in range(4*m):
        mark(b, h*s, 2*n)
        if s == 4:
            mark(b, h*s+2, 2, False)
        else:
            assert 2*n <= s//4
            mark(b, h*s+s//4, 6, False)
    assert 4*m*s <= B-2048
    mark(b, B-2048, 1536)
for b, s in ((6, 4096), (7, 16384), (8, 16384), (12, 16384)):
    for h in range(12 if b == 6 else 4):
        mark(b, h*s, 1024)
        mark(b, h*s+s//4, 1024)
mark(6, 12*4096, 1536)
assert 16*len(state) <= (192000 if three else 136000)
if three:
    assert all(i//8 in state for i in range(1344))
    assert 384-140-2*144 == -44
other_blocks = {0, 1, 2, 3, 4, 8, 12}
hist = Counter(i//B for i in pairs)
assert set(hist) == set(range(9)) | {12}
assert min(hist[b] for b in other_blocks) >= 1344 == 768 + 3*192

# The same aligned runs outside the second quarter give roots on the other quarters.
fixed = range(7*256, 8*256)
shared = range(9*4096 + 7*256, 9*4096 + 7*256 + 144)
assert (16*shared.start)//B == (16*(shared.stop-1))//B == 9
assert state.isdisjoint(fixed) and state.isdisjoint(shared)
assert all((p >> 8) & 7 == 7 for p in list(fixed)+list(shared))
assert set(fixed).isdisjoint(shared) and 16*len(shared) == 2*1152
protected = {2, 3, 5, 7, 8, 10, 11, 13, 14}
assert {2, 3, 10, 11} <= protected
assert {1//4, 5//4, 9//4, 13//4} == set(range(4))
assert 576*2 == 1152 == 768+2*192
toggles = (8*len(pairs) + (7*len(other_blocks)+len(others))*1344
           + ((8+7)*3+3)*1152)
if early:
    assert 8 in others and 16 not in leaders+seconds+tuple(others)
    assert all(i//8 in state for i in range(d+768))
    assert 2*(d+768) <= 12800
    toggles += d+768-1344
print("state rows, first group sizes, total swaps", 16*len(state), sorted(hist.items()), toggles)
assert toggles <= 1046144

# The left seven-slot pool includes every pack other than the extra 144 full packs.
h = 61
probe = (4, 6, 9, 12, 15)
assert protected.isdisjoint(probe)
imbalance = 2656
pencil = 12*(8 if three else 11)
left = (h+pencil)*2320 + 2*400 + 7*len(shared)
assert 13*2320 + len(shared) + imbalance < B
assert left + imbalance <= 7*B
print("left spare", 7*B-left)

# The low part of the grid has one free slot bit, six low free pack bits,
# then two pack bits other than 11. The high part drops a three-bit prefix.
old_grid = 384*448
assert old_grid == 2*64*3*7*64
main_grid = {p for p in range(0,2*B,2) if ((p >> 9) & 7) != 3}
other_grid = {16384+2*j+1 for j in range(512)}
small_grid = {B+16384+j for j in range(6424)} | {B+24576+j for j in range(7900,8020)}
assert len(main_grid) == 256*224 and len(small_grid) == 6544
assert main_grid.isdisjoint(other_grid)
band_grid = 2*(len(main_grid) + len(other_grid) + len(small_grid))
for s in (main_grid | other_grid, small_grid):
    assert s.isdisjoint(fixed) and s.isdisjoint(shared)
    for qtr in range(2):
        pts = [p for p in s if p//B == qtr]
        assert len(pts) <= old_grid//4
        assert len(pts) == 2*sum((p >> 1) & 1 for p in pts)
for j in range(7):
    for k in (0, 1 << 16):
        for a in (0, 1 << (9+j)):
            assert a+k in main_grid
axes = [12,13,14,15,16,9,10,11]
actual = {sum((int(bool(p & (1<<i))) ^ (i==11)) << j for j,i in enumerate(axes))
          for p in main_grid}
assert actual == set(range(224))
for a in map(set, (fixed,shared)):
    assert len(a) == 2*sum((p >> 1) & 1 for p in a)
grid = band_grid if bands else old_grid
assert old_grid//4 + len(fixed) + len(shared) + 2896 + imbalance < B

# Fifty basis edges, including e and e'. Each gets a single slot in quarter two.
# The large piece uses 6424 consecutive packs. The extra positions toggle bit 13.
basis = 50
basis_rows = 6544
bins = [(slot, b) for slot in range(2, 16) for b in (1, 2, 3, 5)
        if slot not in probe or b != 5][:basis]
assert len(bins) == len(set(bins)) == basis
aperture = Counter()
for slot, b in bins:
    main = range(b*8192, b*8192 + 6424)
    extra = range((b ^ 1)*8192 + 7900, (b ^ 1)*8192 + 8020)
    assert 0 <= main.start < main.stop <= B and 0 <= extra.start < extra.stop <= B
    assert len(main) + len(extra) == basis_rows and set(main).isdisjoint(extra)
    assert all(set(places).isdisjoint(exc) for places in (main, extra) for exc in (fixed, shared))
    for pset in (main, extra):
        assert len(pset) == 2*sum((p >> 1) & 1 for p in pset)
    aperture[slot] += basis_rows
assert 6424-57*64 == 15*192-104
assert max(aperture[i] for i in probe) + 13*2896 + len(fixed)+len(shared)+imbalance < B

# Split on pack bit one within each remaining pool for the two-copy layout.
D = 12*(455 if narrow else 593 if probes else 527 if responses else 492 if three else 582) + 70 + 8 + 78
growth = D-11*2*h
copies = 8*3*208
# Each growing bus label can take its primary set on residue zero, then 3 extra sets.
# The first h probes already have a fixed residue, which may differ between probes.
right = (192*D + 16*growth + h*576 + copies + grid + 16*2896 + 15*400
         + basis*basis_rows + 4096 + 2*2304)
assert 2**21-right > imbalance
print("right spare", 2**21-right)
# The main set of a bus growth step needs the same residue throughout.
# The first h probes can be put in their fixed slots in quarter two. In quarter
# three reserve primary/extra bus sets before the next h ordinary positions.
for residue in range(4):
    room = (4*B - old_grid//4 - 4*3296 - 4*len(shared) - 2896)
    assert room > 8*2896 + imbalance
assert 2**20 - old_grid//2 - 16*3296 - 2304 - 8*4*2896 > h*2896 + imbalance
assert 4*279+1 < 1344 and 4*119+3 < 1344
coeffs = growth + 24 + 16 + 15 + h + pencil + 2 + basis + 2
coeffs += int(bands)
assert coeffs < (6200 if probes else 5500 if responses else 5000 if three else 6200)
q = 2**192
charge = F(1, 2**29) + F(15*2**120*17, q-1) + F(q, (q-1)*2**16)
print("coefficient sets and failure per thousand", coeffs, (1000*coeffs*charge).__ceil__())
assert coeffs*charge < F(1,10)

# Graph cells are counted at their memory ends, so each edge is charged just once.
# Includes P_i and R_i access from preceding group, the extra B to Q_0 and the
# 128 consecutive unused cells in one R block in sector zero.
graph_cells = (4096*(8+8+15+8+8+15+4*8) + 2047*(4+24+24) + 8 + 128)
assert graph_cells <= 4096*120+136
# Cell budget. Widths count entire input groups of four when a single word of
# a group changes. Groups used many times need one shared constant background.
# The extra 24 sets pay for three copies of the bus tests. In the worst case all
# of them are on common pairs. At a growth step using a common pair that has
# more than twelve growing labels pay 9 more cells per extra position.
shared_steps = 2*h
protected_calls = 25*B
left_common = h*2320
base_costs = {
    "left protected": 15*protected_calls,
    "left common": 15*left_common,
    "left pencil": 6*pencil*2320,
    "left two edges": 3*800,
    "left state outputs": 11*(16*len(state) + 2304),
    "left additional inputs": 15*7*len(shared),
    "right common": 15*h*(2896+2320),
    "right growth": (D-12*shared_steps)*208*6 + h*576*9,
    "right bus copies": 15*copies,
    "right grid": 3*(grid + 16*2896 + 15*400),
    "right basis": (6*basis - (3*9 if probes else 0))*basis_rows,
    "right extra calls": 26*2*2304,
    "shared input backgrounds": 13*(growth+basis+pencil+10),
    "ordinary program and its padding": 260000,
    "multiplication and unused": 4096*120+136 + (160*8 if early else 0),
    "other operations": 20000,
    "extra reads": 4*toggles+50000,
}
capacity = 3*L-2*2**20
cells = sum(base_costs.values())
print("total memory", cells, "available", capacity, "remaining", capacity-cells)
print(base_costs)
assert cells < capacity

# Keep the 1024-cell groups apart from all multiword runs. One may choose the
# graph between private data and masks. Its remaining holes and at most 12
# unfillable places per component can all be used for singletons.
singles = 5*protected_calls
assert singles > 4096*1024 + 12*(4096+100)
assert 216868+1596*13+1024 < base_costs["ordinary program and its padding"]
assert 256*3 + 64*2 + 96*2 + 1024 < base_costs["other operations"]
assert 15*256*3 + 1024*3 + 1024 < base_costs["extra reads"]-4*toggles
assert 436+44 == 3*160
assert cells + 65536 < capacity

# Conjugate intervals of the two copies, above the single coefficient set.
if three:
    count_cost = F(2**140*12+6*2**144*12, q-1) + F(q, q-1)**2*(F(1,2**44)+F(1,2**96))
    assert count_cost < F(1,2**30)
if bands:
    a = 112
    u = 192-a
    assert a*2 == 224
    assert 3648+46*192+128 < 256*224//2
    assert all((a+2**j-1)//2**j <= 128//2**j for j in range(8))
    join = F(32*(2**(2*u)-2**u), q-1)
    assert join < F(1, 2**27)
    odd = F(2**256*8**2,(q-1)**2) + F(2*2**160*8, q-1) + F(q, 2**32*(q-1))
    assert odd < F(1, 2**20)
    extension = F(2*2**128*17, q-1) + F(q,2**64*(q-1))
    band = F(7*2**128 + 80*(2**a-1) + 224*8*8 + 32, q-1)
    cost = join + odd + 24*extension + band
    print("grid cost beyond one coefficient set, times 2^25", float(cost*2**25))
    assert cost < F(1, 2**19)
