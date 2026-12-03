# Two contracts of wave F2 for the capture fuzzer: `ScaledMulC` (`ProofF/Field/ScaledMul/Defs.lean`) and
# `MultilinearEvalKC` (`ProofF/Multilinear/MultilinearEvalK/Defs.lean`), with `field_f2.py`'s ports and
# `f1model.py` as the reference. `ScaledMulC`: the tables as a slice `(a0, a1)` (`ESliceH`, `field_f1.eslice`) of at
# least 1408 entries, `a`'s limbs in `a2`, `a3`; `Model.scaledMul` in `a0`, `a1`. `MultilinearEvalKC`: the result
# slot at `a0` (24 bytes, 8-aligned, `DstOk`, in a window), the two `K`s in `a1`, `a2`, the point's limbs in `a3`,
# `a4`; tag `0` and `a1 + (a1 + a2) r`'s limbs in the slot, which is its only write outside its stack. Mutations:
# `f2b-scaled` starts the second limb's tables one table later; `f2b-mlek` swaps the two `K`s in the reference.
from contracts.common import Contract, MUT, in_window, dst_ok
from contracts.field_f1 import eslice, elems
import f1model as fm


def times_x(v): return ((v << 1) & fm.M64) ^ (0x1B if v >> 63 else 0)


def scaled_mul(tables, a):
    acc, t = fm.ZERO, 0
    for li, limb in enumerate((a[0], a[1])):
        if li == 1 and 'f2b-scaled' in MUT:
            t = 12
        for w in range(11):
            k = (t << 6) | ((limb >> (6 * w)) % 64)
            acc = fm.eadd(acc, tables[k] if k < len(tables) else fm.ZERO)
            t += 1
    return acc


class ScaledMulC(Contract):
    name = 'ScaledMulC'
    modules = ('Verifier.Field.Scaled.Mul',)

    def pre(self, c):
        if c.regs[11] < 1408:
            return 'fewer than 1408 tables'
        return eslice(c, c.regs[10], c.regs[11])

    def snap(self, c):
        return elems(c, c.regs[10], c.regs[11])

    def post(self, c, r):
        return None if (r[10], r[11]) == scaled_mul(c.data, (c.regs[12], c.regs[13])) else 'value differs'


class MultilinearEvalKC(Contract):
    name = 'MultilinearEvalKC'
    modules = ('Verifier.Multilinear.MultilinearEvalK',)

    def pre(self, c):
        a = c.regs[10]
        if a % 8:
            return 'slot not 8-aligned'
        if not (dst_ok(c.sp, a, 24) and in_window(a, 24)):
            return 'slot not writable'
        return None

    def post(self, c, r):
        k0, k1 = c.regs[11], c.regs[12]
        if 'f2b-mlek' in MUT:
            k0, k1 = k1, k0
        rr = (c.regs[13], c.regs[14])
        want = fm.eadd((k0, 0), fm.emul((k0 ^ k1, 0), rr))
        a = c.regs[10]
        got = (c.emu.peek(a), c.emu.peek(a + 8), c.emu.peek(a + 16))
        return None if got == (0, want[0], want[1]) else 'slot differs'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def site(self, c):
        return 'slot %s' % c.region(c.regs[10], 24)


ALL = {'scaled_mul': [ScaledMulC()], 'mle_k': [MultilinearEvalKC()]}
