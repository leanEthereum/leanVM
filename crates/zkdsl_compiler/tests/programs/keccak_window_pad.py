# KECCAK's padded windows. With pad=1 a window also holds 0x01 at byte s + 18 of its
# pair, Keccak-256's first padding byte after the value: the unpadded window plus that
# byte, for a window at 2 and six placed at 4; one at 12, the last that fits it, puts
# the byte in a high limb, which a literal does not spell, and is proven alone. A hash
# whose message ends with the padded window, `padded=1`, is the one of the unpadded.
from snark_lib import *


def main():
    a = StackBuf(2)
    a[0] = 5
    a[1] = 7
    u = StackBuf(2)
    keccak(a, a, u, window=2)
    p = StackBuf(2)
    keccak(a, a, p, window=2, pad=1)
    assert p[0] == u[0]
    assert p[1] == u[1] + 2 ** 32
    hp = StackBuf(2)
    keccak(a, p, hp, len=52, padded=1)
    hu = StackBuf(2)
    keccak(a, u, hu, len=52)
    assert hp[0] == hu[0]
    assert hp[1] == hu[1]
    u12 = StackBuf(2)
    keccak_cells([a[0], a[1], 9], u12, window=12)
    p12 = StackBuf(2)
    keccak_cells([a[0], a[1], 9], p12, window=12, pad=1)
    assert p12[0] == u12[0]
    st = StackBuf(13)
    keccak(a, a, st)
    wu = StackBuf(13)
    keccak_place(st, wu, window=4)
    wp = StackBuf(13)
    keccak_place(st, wp, window=4, pad=1)
    for v in unroll(0, 6):
        assert wp[2 * v + v // 4] == wu[2 * v + v // 4]
        assert wp[2 * v + 1 + v // 4] == wu[2 * v + 1 + v // 4] + 2 ** 48
    assert wp[8] == wu[8]
    return
