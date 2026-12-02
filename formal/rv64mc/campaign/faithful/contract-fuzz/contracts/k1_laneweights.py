# Wave K1: `try_from_fn` with `verify_layer`'s closure 4, the 25 lane weights (`LaneWeightsC`,
# `ProofF/Keccak/LaneWeights/Defs.lean`). `MUT` names a deliberate mutation: `k1lw-swap` swaps the two shifted lanes
# in the reference. Standard library only.
from contracts.common import Contract, dst_ok, in_window, STACKLIM, MUT
from contracts.field import e_mul

MOD = 'Core.Array.TryFromFnNeverShortCircuHc949fc7d'


def along(j, k):
    lane, z = j // 64, j % 64
    return 64 * ((lane % 5 + k) % 5 + 5 * (lane // 5)) + z


def lane_weights(eq, beta):
    """`laneWeights eqLane beta` on limbs: `eq[lane] + beta * (eq[s4] + beta * eq[s3])`."""
    out = []
    for lane in range(25):
        s4, s3 = along(64 * lane, 4) // 64, along(64 * lane, 3) // 64
        if 'k1lw-swap' in MUT:
            s4, s3 = s3, s4
        t = e_mul(beta[0], beta[1], *eq[s3])
        t = (t[0] ^ eq[s4][0], t[1] ^ eq[s4][1])
        t = e_mul(beta[0], beta[1], *t)
        out.append((t[0] ^ eq[lane][0], t[1] ^ eq[lane][1]))
    return out


def eslice_ok(sp, ptr, n):
    """`ESliceH`'s address conjuncts (F1's, `b9be43ce5`): unless empty, 8-aligned, in a window and outside the
    callee's stack; an empty slice asks nothing of its pointer."""
    return n == 0 or (ptr % 8 == 0 and in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or sp <= ptr))


class LaneWeightsC(Contract):
    """`a0` the array's slot (400 bytes, 8-aligned, `DstOk`), the slice `eq_lane` at `(a1, a2)` (`ESliceH`, at least
    25 elements), `beta` in `(a3, a4)`; on return the slot holds the 25 lane weights; writes its stack and the slot;
    no stop."""
    name = 'LaneWeightsC'
    modules = (MOD,)

    def pre(self, c):
        sret, ptr, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        if sret % 8 or not dst_ok(sp, sret, 400):
            return 'sret'
        if not eslice_ok(sp, ptr, n):
            return 'ESliceH'
        if n < 25:
            return 'length below 25'
        return None

    def snap(self, c):
        ptr = c.regs[11]
        return [(c.emu.peek(ptr + 16 * k), c.emu.peek(ptr + 16 * k + 8)) for k in range(25)]

    def post(self, c, r):
        want = lane_weights(c.data, (c.regs[13], c.regs[14]))
        sret = c.regs[10]
        got = [(c.emu.peek(sret + 16 * k), c.emu.peek(sret + 16 * k + 8)) for k in range(25)]
        if got != want:
            k = next(i for i in range(25) if got[i] != want[i])
            return 'weight %d differs' % k
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 400

    def site(self, c):
        return 'sret %s; eq_lane %s, len %d' % (c.region(c.regs[10], 400), c.region(c.regs[11], 16 * c.regs[12]),
                                              c.regs[12])


CONTRACTS = {'k1laneweights': [LaneWeightsC()]}
