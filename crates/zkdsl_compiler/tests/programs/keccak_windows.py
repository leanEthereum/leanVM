# KECCAK's windows and place mode. A window writes a digest's first 18 bytes at an
# even byte offset of two cells, zeros around them; place mode writes those of the
# cells it reads. The asserts tie the modes together: the whole digest placed is its
# window at 0, a window placed again moves it, and a heap window is the stack one.
# Two windows with disjoint supports add into the concatenation X | Y of the 18-byte
# X = H(5, 7, 5, 7) and Y = H(5, 7, 9). Published: the two digest cells of H(X | Y),
# from an independent Keccak-256.
# public_input: 267565139208966758097564828065139494644, 77198154173372640437088671487288809705
from snark_lib import *


def main():
    a = StackBuf(2)
    a[0] = 5
    a[1] = 7
    d = StackBuf(2)
    keccak(a, a, d)
    x = StackBuf(2)
    keccak(a, a, x, window=0)
    p0 = StackBuf(2)
    keccak_place(d, p0, window=0)
    assert p0[0] == x[0]
    assert p0[1] == x[1]
    x2 = StackBuf(2)
    keccak(a, a, x2, window=2)
    p2 = StackBuf(2)
    keccak_place([x[0], x[1]], p2, window=2)
    assert p2[0] == x2[0]
    assert p2[1] == x2[1]
    y = StackBuf(2)
    keccak_cells([a[0], a[1], 9], y, window=2)
    y0 = StackBuf(2)
    keccak_cells([a[0], a[1], 9], y0, window=0)
    y14 = StackBuf(2)
    keccak_cells([a[0], a[1], 9], y14, window=14)
    p14 = StackBuf(2)
    keccak_place(y0, p14, window=14)
    assert p14[0] == y14[0]
    assert p14[1] == y14[1]
    hb = HeapBuf(2)
    keccak_cells([a[0], a[1], 9], hb[0:2], window=6)
    y6 = StackBuf(2)
    keccak_cells([a[0], a[1], 9], y6, window=6)
    assert hb[1] == y6[0]
    assert hb[GEN] == y6[1]
    run = StackBuf(3)
    run[0] = x[0]
    run[1] = x[1] + y[0]
    run[2] = y[1]
    h = StackBuf(2)
    keccak_cells(run, h, len=36)
    p = GEN ** 0
    p[1] = h[0]
    p[GEN] = h[1]
    return
