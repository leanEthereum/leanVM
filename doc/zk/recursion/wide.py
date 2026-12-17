"""Check the integer sizes and ranks of the proposed last sector and linear masks."""

from fractions import Fraction as F
from rank import check

M = 2**22
L = 4*M
N = 8*L
deref = M//2
mul = M//4
xor = M//32
jump = 8192
set_rows = 2048
code = 4*M

# Index from the start of the committed stack, in words.
reads = 64*M + 4*N + code + 35*M
arith = reads + 15*deref
adds = arith + 15*mul
length = adds + 15*xor + 14*jump + 8*set_rows
assert reads == 231*M and length <= 61*L
assert [(reads+i*deref)//L for i in (7, 8, 9, 10)] == [58, 58, 58, 59]
assert [(arith+i*mul)//L for i in (5, 6, 7, 8, 9, 10)] == [59, 60, 60, 60, 60, 60]
assert adds//L == 60

# Offsets from the end of memory on push and pull, in words.
assert code+32*M == 36*M
assert code+32*M+5*(deref+mul) == 40*M-mul
assert 5*xor+5*jump+3*set_rows+1 <= mul
assert N+40*M < 2**29
assert 31*M+4*(deref+mul+xor)+4*jump+2*set_rows < 2**28
print("stack words", length, "unused", 2**30-length)
print("table rows", M+deref+mul+xor+jump+set_rows, "bytecode slots", code)


def path(start):
    """Use three specializations, one per embedding of E over the base field."""
    high = (1 << 20) | start
    end = high ^ (deref-1)
    return [high ^ ((1 << j)-1) for j in range(21)] + [end ^ i for i in range(4)]


# Full rank at the projection on the three local limbs. The first 57 sites
# are for the novel basis. Only the smaller readout needs to be sampled.
anchors = [i for start in (0, 5, 40) for i in path(start)]
assert min(anchors) >= (1 << 19)
assert len(anchors) == len(set(anchors)) == 75
d_blocks = {0} | {i >> 8 for i in anchors}
assert d_blocks.isdisjoint(range(1, 5))
assert min(d_blocks) >= 0 and max(d_blocks) < deref//256
assert sum(i < mul//256 for i in d_blocks) > 0 and sum(i >= mul//256 for i in d_blocks) > 0
d_spare = deref - 1024 - 256*len(d_blocks)
print("local groups", len(d_blocks), "available paired reads", d_spare//2)
assert len(d_blocks) <= 76
assert 512-192 >= 192
q = 2**192
assert (F(6) / (2**48))**512 * q**(65+4) * 256 < F(1, q**4)
assert (4096 + 32*(1+1024)) * 2**360 < q**2

# At scale s the child digit is the same for all three sizes.
offs = [84*c for c in range(4)]
other = [p + (((p//b + j)%4) - (p//b)%4)*b for p in offs for b in (1, 4, 16) for j in (1, 2)]
assert len(set(offs+other)) == 28
assert all(i % 16 != 15 and 0 <= i < 256 for i in offs+other)
assert max(sum(p%16 == r for p in offs+other) for r in range(16)) <= 14
assert min(sum(i%3 == j for i in range(2, 4096, 2)) for j in range(3)) >= 682

# Leave a prefix free in sectors 1 and 2. For each of the twelve
# intervals use paths from the first available block of size 1024.
graph = set()
for v in range(3):
    start = (1 << 20) if v else 0
    for c in range(4):
        x = max(start, c*M)
        graph.add((v, x))
        for j in range(10, 22, 2):
            y = (x >> (j+2)) << (j+2)
            for i in range(4):
                a = y+(i<<j)
                if a < start:
                    continue
                graph.add((v, a))
    assert sum(w == v for w, _ in graph) <= 76
    for j in range(8, 22, 2):
        s = 1 << j
        children = {(x+p)//s for w, x in graph if v == w for p in range(0, 1024, 256)}
        count = sum(all(4*h+i in children for i in range(4)) for h in range(L//(4*s)))
        assert count >= 2
assert len(graph) <= 228
print("minimum paths fit", len(graph))
check(12)
