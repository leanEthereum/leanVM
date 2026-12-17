"""Check counts, subintervals and probability bounds for the low query range."""

from fractions import Fraction as F
from math import comb
from sys import argv

from compression import sample_bound
from probes import bound
from twice import a, position, loss

# Keep the marked blocks and the earlier allowances, including the pencil columns.
assert "--narrow" in argv
import combined as layout


q = 2**192
positions = sum(comb(57, i)*F(4, 7)**i*F(3, 7)**(57-i) for i in range(33))
given = positions + position - 1
print("indices given range", float(given))
assert given > F(44,100)
assert given*F(4,5) > F(1,4)
assert a**57/4 > loss(469)
# Folded ranks for the three lists, from narrowest to widest input.
fold = (sum(loss(512-8*j) for j in range(61))
        + sum(loss(1024-8*j) for j in range(61,118))
        + sum(loss(200-j) for j in range(118,179)))
segment = sum(loss(512-320-j) for j in range(61)) + 4*loss(16)
selection = 12*(3*sample_bound(2,51,60,160)+loss(52)+fold+segment)
print("list exceptions", float(selection))
assert selection < F(1,100)
assert 12*sum(bound(b) for b in range(8))/(1-selection) < loss(144)

# Grid and the price of joining two copies twice.
high = {x for x in range(128) if x%8 != 7}
assert len(high) == 112
assert {sum(((x>>i)&1)<<j for j,i in enumerate((3,4,5,6,0,1,2)))
        for x in high} == set(range(112))
high.update({128} | {128+(1<<j) for j in range(7)})
high.update(sorted(set(range(128,256)) - high - {151,152,153})[:144-len(high)])
assert len(high) == 144
assert {0,128} | {i+(1<<j) for i in [0,128] for j in range(7)} <= high
assert all((56+2**j-1)//2**j <= 64//2**j for j in range(7))
assert (30+2+12)*192+128 < 144*64
first = F(7*2**128 + 14*2**56 + 112*7*7+32 + 30*2**56, q-1)
join = F(30*(2**112-2**56+2**160-2**80), q-1)
add = 48*(F(2*2**128*17,q-1)+F(q,2**64*(q-1)))
grid_loss = first + join + add + layout.odd
assert grid_loss < loss(19)

B = 2**16
fixed = set(range(1792,2048))
shared = set(range(9*4096+1792,9*4096+1792+600))
assert layout.state.isdisjoint(fixed|shared)
assert {j//4096 for j in shared} == {9}
assert len(shared)*8 == 4800 == 3648+2*192+768
assert {c for c in layout.leaders+layout.seconds if c%4 == 0} == {0,4,12,20,24,28}
swaps = layout.toggles+6*(4800-1152)
assert swaps == 562880 and swaps < 1046144


def balanced(s, bit):
    return 2*sum((p>>bit)&1 for p in s) == len(s)


grid = {256*h+2*j for h in high for j in range(128)}
grid.update(16384+2*j+1 for j in range(512))
assert len(grid) == 144*128+512
assert grid.isdisjoint(fixed|shared)
assert all(balanced(s,1) for s in (grid, fixed, shared))
assert all(balanced({i for i in grid if i>>15 == t},1) for t in (0,1))

# R0. Use opposite pairs of sets, even and odd packs as the two sides.
r0 = []
for upper,d,n in [(0,3648,7), (1,2048,8)]:
    side = [p for p in range(0,B,2) if p>>15 == upper and p not in shared]
    assert all(p+1 not in shared for p in side)
    main, extra = d+2776, d//2+120
    assert main+extra == (5968 if upper else 8368)
    for residue in range(4):
        pool = [16*p+slot for slot in range(residue,16,4) for p in side]
        assert n*(main+extra) <= len(pool)
        for j in range(n):
            k = j*(main+extra)
            s = pool[k:k+main+extra]
            if (upper,residue,j) == (1,0,0):
                assert all(i%16 == 0 for i in s)
            for base, more in [(s[:main], [i+16 for i in s[:extra]]),
                               ([i+16 for i in s[extra:]], s[main:])]:
                assert len(base) == main and len(more) == extra
                assert {i^16 for i in more} <= set(base)
                assert len({i//16%2 for i in base}) == 1
                r0 += base+more
assert len(set(r0)) == len(r0) == 56*8368 + 64*5968
assert max(r0) < 16*B
print("R0 spare", 16*(B-len(shared))-len(r0))

# R1 fixed-slot sets. After each reserve, the signed imbalance can be reversed.
matched = {0:10, 1:11, 4:8, 6:8, 9:8, 12:8, 15:8}
assert sum(matched.values()) == 61
assert set(matched).isdisjoint(layout.protected)
imb = 2656
assert set(range(16))-layout.protected == set(matched)
assert 11*2320+800+len(shared)+imb < B
left = (61+12*8)*2320 + 800 + 7*len(shared)
assert left+imb < 7*B
print("left spare", 7*B-left)
# Fixed e' in slot zero uses two sets in separate halves.
for t in (0,1):
    assert B//2-len([p for p in grid|fixed|shared if p>>15==t]) > 2896+imb
room = []
for i in range(16):
    rem = B-len(shared)-len(fixed)
    if i < 4:
        rem -= len(grid)
    rem -= (2*2896 if i == 0 else 400)+(2896 if i >= 4 else 0)
    rem -= matched.get(i,0)*2896
    assert rem > imb
    room.append(rem)
for residue in range(4):
    assert sum(room[residue::4]) > 8*2896 + 24*208 + imb
remaining = layout.D-12*179
r1 = sum(room)-remaining*208-24*208
print("R1 spare", r1)
assert r1 == 9568 and r1 > imb
sets = remaining+24+179+61+12*8+2+2+14+15
assert sets < 6200
assert 2**2776*F(17,q-1)**15 < loss(29)
assert sets*layout.charge < F(1,10)

# Keep only the nine protected slots in L0 outside the shared region.
cells = layout.base_costs.copy()
cells.update({
    "right basis": 0,
    "left state outputs":11*(190272+9600),
    "left additional inputs":15*7*600,
    "right common":15*61*2896+6*(56*8368+5*5968)+10*57*5968,
    "right growth":6*208*remaining,
    "right grid":3*(4*len(grid)+14*2896+15*400+2*5968),
    "right extra calls":26*2*9600,
    "extra reads":4*swaps+50000,
})
assert cells["shared input backgrounds"] >= 13*(remaining+118+12*8+10)
spare = layout.capacity-sum(cells.values())
print("sets",sets, "order pairs",swaps, "memory spare",spare)
assert spare == 456138 and spare > 65536
assert sum((2**17,2**20,2048,2**21,8192,2**22))*2 < 2**24

# A failed test uses every run with nonzero high scale.
# For an unopened position fix its character before counting the others.
for trials,runs in [(420,1023), (57+5*40+15,511), (57+5*14+15,255)]:
    assert (192-71)*runs > 192*(trials+5)
assert (192-6)*127 > 192*(57+15+5)
assert 16*(1024*9+64*3+63)+15 < 2**18
assert 2**74*loss(192*3) < loss(480)
# The same allowance for the other passes, even at the last restriction.
import budget
assert budget.cost+loss(56) < F(1,5)
assert budget.algebra*F(5,4) < loss(137)
slow_branch = sum(comb(1024,i) for i in range(64))*loss(1024)
false_fast = F(comb(1024,64),400000**64)
assert slow_branch < loss(670)
assert false_fast < loss(512)
assert (loss(134)+loss(135)+loss(137)+loss(170)+false_fast+F(3,4)**1024
        < loss(130))
print("low range and choice checks passed")
