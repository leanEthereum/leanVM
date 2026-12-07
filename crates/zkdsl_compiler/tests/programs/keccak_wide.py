# KECCAK's six windows. A window into thirteen cells writes, as each value pair (0, 1),
# (2, 3), (4, 5), (6, 7), (9, 10) and (11, 12), the window of the output's 18 bytes the
# pair holds in the even layout, and cell 8 the output's lane 16; place mode does the
# same with the cells it reads. The asserts tie the modes together: a wide hash is six
# single windows, placing a state is hashing into it, and one pair placed alone is its
# wide placement's pair.
from snark_lib import *


def main():
    a = StackBuf(2)
    a[0] = 5
    a[1] = 7
    st = StackBuf(13)
    keccak(a, a, st)
    w = StackBuf(13)
    keccak(a, a, w, window=4)
    x = StackBuf(2)
    keccak(a, a, x, window=4)
    assert x[0] == w[0]
    assert x[1] == w[1]
    p = StackBuf(13)
    keccak_place(st, p, window=4)
    for c in unroll(0, 13):
        assert p[c] == w[c]
    p6 = StackBuf(13)
    keccak_place(st, p6, window=6)
    for v in unroll(0, 6):
        q = StackBuf(2)
        keccak_place([st[2 * v + v // 4], st[2 * v + 1 + v // 4]], q, window=6)
        assert q[0] == p6[2 * v + v // 4]
        assert q[1] == p6[2 * v + 1 + v // 4]
    return
