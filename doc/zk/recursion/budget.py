"""Size, rejection and view bounds for the combined argument."""

from fractions import Fraction as F
from math import comb
from sys import argv


def loss(n):
    return F(1, 2**n)


q, k = 2**192, 2**64
narrow = "--narrow" in argv
probes = "--probes" in argv or narrow
responses = "--responses" in argv or probes
early = "--early" in argv or responses
p0 = (F(127,128) if early else F(31,32))**57 - F(16*comb(57,2), 2**28)
assert p0 > F(16, 100)
# Costs conditional on the query cutoff and distinct quotients, before
# intersecting the additional three rank conditions in combined-weights.md.
# In the early case the bounds apply at each fixed list passing the words test.
charges = {
    "scalar sets": 6200*(loss(29) + F(15*2**120*17, q-1) + F(q, q-1)*loss(16)),
    "old weights": 3*12*17*loss(13),
    "large groups": 15*17*4096*loss(26),
    "other groups": (44*17+68)*4096*loss(28),
    "rank sum": loss(20),
    "specialization and other batch tests": loss(25),
    "count block": loss(24),
    "pointer": loss(30),
    "unused and arithmetic field tests": loss(12),
    "plane and orbit checks": loss(22),
}
three = "--cut" in argv or early
many = "--groups" in argv or three
shared = "--shared" in argv or many
fresh = "--fresh" in argv or shared
if three:
    charges["scalar sets"] *= F(5000,6200)
    charges["position pencils"] = F(2**28, q)
    charges["count block"] = loss(30)
if early:
    charges["joint multiplication ranks"] = F(2**30,k)
if responses:
    charges["scalar sets"] *= F(6200 if probes else 5500, 5000)
if probes:
    charges["full degree segments"] = F(2**100,q)
if "--bands" in argv or fresh:
    charges["joining two copies"] = loss(19)
assert 2**140*12 + 9*2**160*12 + 2**436*F(q, q-1)**3*loss(480)*(q-1) < loss(24)*(q-1)
assert 12*1024*(1+2**28) + 2**47 < k*loss(12)
assert 2**25*50 < k*loss(22)
# Fix the public pairs with one average over tape rejection and over the
# products. No private data enter either cost.
tree = 8*loss(170) + (7*7+11+3*15+3)*loss(192)
bad = tree/loss(156)
if fresh:
    bad = 0
    charges["old weights"] /= 17
    charges["large groups"] /= 17
    if shared:
        charges["old weights"] = 3*12*128*F(2**128, q-1)
    if many:
        charges["large groups"] = 15*12*4*F(2**144, q-1)
    charges["other groups"] = charges["rank sum"] = 0
cost = sum(charges.values())
assert cost/(1-bad) < F(21,100)
print("cutoff per thousand at least", int(1000*p0), "other losses at most",
      (1000*cost/(1-bad)).__ceil__())
other_bound = F(10 if probes else 9 if responses else 8 if early else 10 if many else 11 if fresh else 21,100)
assert cost/(1-bad) < other_bound
if early:
    tries = 2**26
    p = p0*(1-other_bound)/400000
    assert p0 > F(639,1000)
    assert F(8,3)**97 > 2**136
    assert tries*p > F(193,2)
    assert F(8,3)**193 > 2**272
    half = p0*(1-other_bound)/2
    assert 1/half < (F(348,100) if probes else F(344,100) if responses else F(34,10)) and (1-half)**288 < loss(136)
    print("minimum coverage 1/400000, mean below", (1/p).__ceil__(), "cap", tries)
    print("half coverage, mean below", float(1/half), "sufficient cap", 288)
else:
    p = p0*(F(1,2) - other_bound)
    tries = 1472 if many else 1536 if fresh else 2048
    assert p > F(46,1000)
    assert (1-p)**tries < loss(136)
    print("conditional pass per thousand at least", int(1000*p), "trials at most", (1/p).__ceil__(), "in mean")

# Shape and upper bound on permutation transitions, including grinding.
depth, first, grinds = 28, 2**28, 6
other = sum(2**d for d in range(23, 28))
total = tries*(5*first + 4*other + grinds*2**25 + 2**26) + 2**32
assert total < 2**(58 if early else 43)
print("native transition allowance used", total)
# Account for duplex failures, tree collisions and the guessed hidden leaf.
# e^(-256) < 2^-360 by e > 8/3, or use the actual geometric tail.
assert F(8,3)**256 > 2**360
limit = 58 if early else 44
native = 32*2**(2*limit)*loss(256) + 2**limit*first*loss(240) + tries*grinds*loss(360)
assert native < loss(134 if early else 160)

# Distances per attempt including the pass indicator. With fresh inputs use
# the average with this indicator over the inputs and tape.
algebra = loss(140) + loss(158) + loss(156) + loss(150)
assert 2**36*F(1,q) + loss(170) < loss(150)
if fresh:
    small = 4*12*(loss(147) + 10*loss(150)) + 44*4096*loss(160)
    markov = 68*4096*loss(160)
    lists = 12*(4*20*2**40 + 11*1280*2**14 + 2**38)*loss(192)
    if many:
        lists = 12*(sum(range(8,21))*2**33 + 132*1280*2**14 + 2**38)*loss(192)
    # The coupling on the ratios can be charged here or among the tape tests.
    rare = small + markov + lists + loss(170)
    if shared:
        rare += 3*(4096*loss(158)+12*loss(154))
    if many:
        rare += 15*(4096*loss(160) + 12*loss(153))
    if three:
        rare += F(32,q)
    if responses:
        rare += loss(141 if narrow else 148) + F(2**28,q)
        if probes:
            rare += loss(144) + F(2**27+2**12,q)
        else:
            rare += loss(139)
    print("untested exceptions times 2^139", float(rare*2**139))
    assert 4096*loss(180)/2 == loss(169)
    algebra = loss(140)+loss(150)+tree+loss(169)+rare
if early:
    assert algebra/(1-other_bound) < loss(137)
    assert algebra/(1-other_bound) + native + loss(136) < loss(134)
    print("total including exhaustion times 2^134",
          float((algebra/(1-other_bound)+native+loss(136))*2**134))
else:
    print("all tries times 2^128", float((tries*algebra+native)*2**128))
    print("with coverage times 2^134", float((algebra/p+native+loss(136))*2**134))
    assert tries*algebra + native < loss(128)
    assert algebra/p + native + loss(136) < loss(134)
    print("view with failure below 2^-128, with half coverage below 2^-134")
