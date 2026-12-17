"""Check the common placement and bounds in single.md."""

from fractions import Fraction as F
from sys import argv

# Include the count, grid and rejection bounds for the low path.
assert "--narrow" in argv
import low as previous


q = 2**192
loss = previous.loss
c = previous.layout
B = 2**16
m = 16*B
full = previous.fixed | previous.shared
high = {i for i in range(128) if i%8 != 7}
high.update({128} | {128+(1<<i) for i in range(7)})
high.update(sorted(set(range(256))-high-{7,151,152,153})[:192-len(high)])
assert len(high) == 192 and previous.high <= high
grid = {256*h+2*j for h in high for j in range(128)}
grid.update(16384+2*j+1 for j in range(512))
assert len(grid)==25088 and grid.isdisjoint(full)
assert 192*64 >= (30+2+12)*192+3648+128
extra = 30*F(2**56-1,q-1)
assert previous.grid_loss+extra < loss(19)


def positions(b):
    return ({8192*b+j for j in range(6424)}
            | {8192*(b^1)+j for j in range(7900,8020)})


s0 = positions(1)
s1 = positions(2)
assert len(s0)==len(s1)==6544 and s0.isdisjoint(s1)
assert (s0|s1).isdisjoint(full)
assert max(s0|s1) < B//2
assert all(previous.balanced(a,1) for a in (s0,s1,grid,full))
reserved = [grid]*4 + [s1]*4 + [s0|s1]*8
free = []
for i,p in enumerate(reserved):
    space = B-len(full)-len(p)
    if i==0:
        for side in range(2):
            assert sum((u>>15)==side for u in p|full)+2896+2656 < B//2
    space -= (2*2896 if i==0 else 400)+(2896 if i>=4 else 0)
    space -= previous.matched.get(i,0)*2896
    assert space > 2656
    free.append(space)
# The implementation concatenates pools without reversing a half.
assert previous.matched[0] == 10
assert free[0] == 4840 and free[0]+10*2896 == 33800
residues = [sum(free[r::4]) for r in range(4)]
assert residues == [109936, 135600, 167456, 167456]
assert min(residues) > 24*208+4*2656
r1 = sum(free)-24*208-197*2320
assert r1 == 118416 > 16*2656
assert 7*(B-600)-61*2320-800 == 312232
assert m-56*8368-64*5968-9600==188416
assert 61+61+57+197 == 376 == 200+16*11
assert 120+2+15+12+2+2*61+24+197 == 494
print("common layout checks passed")

cells = c.base_costs.copy()
cells.update({
    "left pencil":0,
    "right basis":16*6544*6,
    "left state outputs":11*(190272+9600),
    "left additional inputs":15*7*600,
    "right common":15*61*2896+3*(56*8368+62*5968),
    "right growth":3*197*2320,
    "right grid":3*(4*len(grid)+4*6544+14*2896+15*400+2*5968),
    "right extra calls":26*2*9600,
    "extra reads":4*562880+50000,
})
assert cells["shared input backgrounds"] >= 13*(16+376+1)
assert c.capacity-sum(cells.values())==7845498
print("spare active cells in upper bound", c.capacity-sum(cells.values()))

# Extra tests use no conditioning on the other ranks.
assert (12*376+12*58+3*78)*1024 < 2**23
extra_rank = F(2**32+2**25,q)
assert extra_rank < loss(159)
new_tests = (494+6)*c.charge + loss(19) + loss(30)
new_tests += F(12*12*7*2**128+12*8*2**144+15*4*2**16,q-1)
# Use the earlier bounds without subtracting the scalar tests twice.
charges = previous.budget.charges.copy()
for replaced in ["scalar sets","old weights","large groups","joining two copies","count block"]:
    del charges[replaced]
other = new_tests+sum(charges.values())
assert other < F(8,1000)
print("additional test loss", float(other))
assert (previous.budget.algebra+extra_rank)*F(5,4) < loss(137)
assert previous.budget.p0*(1-other)/400000*2**26>100
assert previous.given*(1-other)>F(1,4)
print("conditional mean at half", float(2/previous.budget.p0/(1-other)))
print("conditional mean at full", float(1/previous.budget.p0/(1-other)))

# The wider fast range in mixed.md.
from math import comb

assert 562880 + 6*(4800-1152) == 584768 < 1046144
assert c.capacity-sum(cells.values())-4*21888 > 7700000
base = F(2047,2048)**57 - F(16*comb(57,2),2**28)
tails = sum(comb(57,k)*F(size,2048)**k for k,size in [(15,1),(41,3),(33,4)])
assert base-tails > F(972,1000)
assert base/400000*F(992,1000)*2**26>160
assert 1/(base*F(992,1000)) < F(1037,1000)
assert base*F(992,1000)-tails > F(964,1000)
print("new position lower bound", float(base-tails), "mean bound times h", float(1/(base*F(992,1000))))
