"""Test an allowance for missing binary rows in the count columns."""

from fractions import Fraction as F
from math import comb


def loss(n):
    return F(1, 2**n)


q, k = 2**192, 2**64
# The affine defect is at most 208 except for a public rejection.
missing = 208
N = 127*2**20
t = (1-F(260096, N))**57
mean = (3648 - 32768*(1-t))/(1-F(comb(57,2)*8, N))
allowed = 1-mean/(missing+1)
assert allowed > F(78, 1000)
print("mean loss per thousand at most", (1000*mean).__ceil__(),
      "pass per thousand at least", int(1000*allowed))

# Linear measurements over an arbitrary subspace of the base-symbol space.
assert (1344+missing)//4 - missing >= 128
assert (1344+missing)//2 - missing - 2*192 >= 128
fail = F(2*2**128*16, q-1) + F(q, q-1)*loss(64)
assert 3*16*fail < loss(50)

# The reserve factor and the cost of nonzero characters of the new sums.
# The first item in each tuple gives the number of equal-profile blocks.
small = [(1, 4, 1, 992), (1, 16, 2, 496), (1, 64, 8, 124),
         (1, 256, 32, 31), (2, 1024, 56, 9)]
reserve, limb = 1+loss(383), 1+loss(127)
B = 65536
for count, s, n, m in small:
    assert 4*m*s+2048 <= B
    assert 4*m*n+768 >= 1024
    if s == 4:
        b = (1+F(2, k))/2
    else:
        assert 2*n <= s//4 and s//4+6 <= s
        b = loss(n)+F(2*n+5, k)
    assert b**(m*count) < loss(972)
    assert reserve**count*((1+q**2*loss(972))**4-1) < loss(572)

factor = F(q, (q-1)**2)
for r in range(1, 9):
    assert 4*r-r//4 >= 4*(r-r//4) >= r+3
cost = limb**32 * sum(comb(8, r)*(q-1)**r*factor**(4*(r-r//4)) for r in range(1, 9))
assert cost < loss(572)
# The sum uses the sharp exponents on the large supports.
# All new blocks have more than 1024 order pairs, including any reserves.
assert (1+loss(639))**4 - 1 < loss(636)
assert (loss(1000)*(1+loss(636)+loss(572))**7)*2**missing < loss(700)
assert 7*(1+loss(636)+loss(572))**7*(loss(636)+loss(572))*2**missing + loss(700) < loss(360)
print("energy passed")

# Run description. The values of pairs are first indices, on even rows.
pairs, state = set(), set()


def mark(block, start, n, swaps=True):
    """Reserve full output and optionally an aligned order bit every two calls."""
    assert 0 <= start < start+n <= B
    u = block*B + start
    state.update(range(u//16, (u+n+15)//16))
    if swaps:
        assert n%2 == start%2 == 0
        places = range(u, u+n, 2)
        assert pairs.isdisjoint(places)
        pairs.update(places)


mark(1, 0, B)
for blocks, (count, s, n, m) in zip([(0,), (2,), (3,), (4,), (5, 10)], small, strict=True):
    assert len(blocks) == count
    for block in blocks:
        for h in range(4*m):
            mark(block, h*s, 2*n)
            if s == 4:
                mark(block, h*s+2, 2, False)
            else:
                mark(block, h*s+s//4, 6, False)
        mark(block, B-2048, 1536)
for block, s in [(6, 4096), (7, 16384), (8, 16384), (11, 16384), (12, 16384)]:
    for h in range(B//s):
        mark(block, h*s, 1024)
        mark(block, h*s+s//4, 1024)

fixed = range(1792, 2048)
extra = (1152+missing)//8
assert 8*extra == 1152+missing and extra%2 == 0 and extra <= 256
# Skip two further packs only when placing the coefficient sets.
reserved = extra+2
shared = range(9*4096+1792, 9*4096+1792+reserved)
assert reserved <= 256 and all((p ^ 2) in shared for p in shared)
assert all((p ^ 2) in fixed for p in fixed)
grid = {p for p in range(0, 2*B, 2) if ((p>>9) & 7) != 3}
grid |= {16384+2*j+1 for j in range(512)}
for half in range(2):
    covered = {p%B for p in grid if p//B == half}
    assert covered.isdisjoint(shared) and covered.isdisjoint(fixed)
    assert all((p ^ 2) in covered for p in covered)
    assert len(covered)+reserved+len(fixed)+2896+2656 < B
    assert 4*B-43008-4*3296-4*reserved-2896 > 8*2896+2656
    assert 16*B-2*43008-16*(3296+reserved)-32*2896 > 61*2896+2656
for b in (1, 2, 3, 5):
    runs = (range(b*8192, b*8192+6424), range((b ^ 1)*8192+7900, (b ^ 1)*8192+8020))
    for places in runs:
        assert set(places).isdisjoint(shared) and set(places).isdisjoint(fixed)
        assert all((p ^ 2) in places for p in places)
assert 13*2320+reserved+2656 < B
assert state.isdisjoint(fixed) and state.isdisjoint(shared)
for b in (0, 1, 2, 3, 4, 8, 12):
    assert (
        sum(block//4096 == b for block in state)*8 >= 1344+missing)
assert all(i//8 in state for i in range(4992))
assert 4992 == 768 + 3*192 + 3648
assert 7*len(shared)+157*2320+800+2656 < 7*B
assert 13*2896+3*6544+len(fixed)+len(shared)+2656 < B
assert reserved+len(fixed)+4*6544+2656 < B

toggles = (8*len(pairs) + (7*7+11)*(1344+missing) + (3*15+3)*(1152+missing)
           + 4992-(1344+missing))
free_reads = 1046144-toggles
added = 16*(len(state)+extra-190272//16-144)*11 + 4*(toggles-540992)
added += (7*15+2*26*16)*(extra-144)
print("state rows", 16*len(state), "order bits", toggles, "spare reads in pairs", free_reads)
print("extra memory", added, "remaining cells", 2223858-added)
assert free_reads >= 0 and 2223858-added > 65536
print("left spare", 92704-7*(reserved-144), "right spare", 393328-2*16*(reserved-144))
