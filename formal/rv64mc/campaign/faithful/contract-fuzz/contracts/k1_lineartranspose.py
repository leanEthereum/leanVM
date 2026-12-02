# `linear_transpose::<E>` (`LinearTransposeC`, `ProofF/Keccak/LinearTranspose/Defs.lean`, track K, wave K1): the slot
# `a0` (8-aligned, on the caller's stack), the slice `(a1, a2)` (`ESliceH`); on return a fresh `Vec<E>` of the
# transposed weights in the slot, its one block `bufs`, peak and drift `alignSize(16 * 1600)`. The exact stop
# (`a0 = 2` where the length is not 1600, or without room) is checked by `stop` (`stop_exact`) and the unit fuzzer.
# `MUT` names a deliberate mutation: `lt-post-col` reads the wrong column sum in the reference.
from contracts.common import Contract, in_window, stop_exact, MUT
from contracts.common import STACKLIM, STACKTOP

M64 = (1 << 64) - 1
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
PI = [i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]
BITS = 1600
LT_P = 16 * BITS   # alignSize(25600)


def linear_transpose(w, mut=False):
    """`Model.linearTransposeRust` on limb pairs: additions in `E` are XORs of both limbs."""
    assert len(w) == BITS
    g = [None] * BITS
    for lane in range(25):
        for z in range(64):
            g[64 * lane + z] = w[64 * PI[lane] + (z + RHO[lane]) % 64]
    cols = [(0, 0)] * 320
    for j, (a, b) in enumerate(g):
        c = 64 * (j // 64 % 5) + j % 64
        cols[c] = (cols[c][0] ^ a, cols[c][1] ^ b)
    out = []
    for j in range(BITS):
        x, z = j // 64 % 5, j % 64
        p = cols[64 * ((x + (2 if mut else 1)) % 5) + z]
        q = cols[64 * ((x + 4) % 5) + (z + 1) % 64]
        out.append((g[j][0] ^ p[0] ^ q[0], g[j][1] ^ p[1] ^ q[1]))
    return out


def slice_ok(sp, ptr, n):
    """`ESliceH`'s address facts (F1's, `b9be43ce5`): a nonempty slice 8-aligned, in a window and outside the
    callee's stack; an empty slice asks nothing of its pointer."""
    if n == 0:
        return True
    return ptr % 8 == 0 and in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or sp <= ptr)


def read_es(e, ptr, n):
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)]


class LinearTransposeC(Contract):
    name = 'LinearTransposeC'
    modules = ('Verifier.Keccak.LinearTransposeE',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        a0, ptr, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if not (a0 % 8 == 0 and sp <= a0 and a0 + 24 <= STACKTOP):
            return 'SlotOk'
        if not slice_ok(sp, ptr, n):
            return 'ESliceH'
        return None

    def snap(self, c):
        ptr, n = c.regs[11], c.regs[12]
        return read_es(c.emu, ptr, n) if n == BITS else None

    def post(self, c, r):
        if c.data is None:
            return 'returned on a slice of length %d' % c.regs[12]
        a0 = c.regs[10]
        e = c.emu
        cap, ptr, ln = e.peek(a0), e.peek(a0 + 8), e.peek(a0 + 16)
        if cap != BITS or ln != BITS:
            return 'header cap %d len %d' % (cap, ln)
        want = linear_transpose(c.data, 'lt-post-col' in MUT)
        if read_es(e, ptr, BITS) != want:
            return 'elements differ'
        return None

    def stop(self, c, x, mem):
        return stop_exact(c, x, LT_P, c.regs[12] != BITS)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def P(self, c):
        return LT_P

    def D(self, c):
        return LT_P

    def bufs(self, c, r):
        return [(c.emu.peek(c.regs[10] + 8), LT_P)]

    def site(self, c):
        return 'slot %s; w %s; len %d' % (c.region(c.regs[10], 24), c.region(c.regs[11], 16 * c.regs[12]),
                                          c.regs[12])


CONTRACTS = {'k1lineartranspose': [LinearTransposeC()]}
