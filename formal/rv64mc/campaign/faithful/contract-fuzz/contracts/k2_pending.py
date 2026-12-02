# Wave K2's twins of its callees' contracts, now the owners' (review of K2's statements, M1): T's transcript
# contracts are `contracts/t2.py`'s and `t2b.py`'s (`SampleC`, `GrindCheckC`, `NextScalarsC`, `SumcheckC`, and the
# `TranscSlotPre` check `heap_pre`), re-exported under the `k2pending` key; F's `eq_kernel` has no Python twin yet, so
# `EqKernelC` here checks F's `EqKernelPre` (`SlotH`, `ESliceH`, `KeptH`, the slot apart from the point, fewer than 64
# coordinates; `formal/rv64mc-faithful-wf3` `0cd273a88`). `open_fail` and `vl_fail` evaluate `OpenC`'s and
# `VerifyLayerC`'s `Fail` (a transcript call's panic at `absorb`) with T's references. `MUT`: `k2-ek-one`.
import copy
from contracts.common import Contract, read_ok, apart, stop_exact, in_window, BOT, TOP, STACKTOP, MUT
from contracts.field import e_mul
from contracts.t2 import read_transcript, sample, Panic, SampleC, GrindCheckC, NextScalarsC
from contracts.t2b import heap_pre, next_scalars, sumcheck_ref, grind_ref, grinding_bits, poly_eval, Err, SumcheckC
from llff import align_size


def vec(e, a):
    return e.peek(a), e.peek(a + 8), e.peek(a + 16)          # cap, ptr, len


def open_fail(c, tr, sb, v):
    """`openFail`: `sumcheck`'s panic, degree 3, `sb` rounds without equalities, from the value `v`."""
    t = copy.deepcopy(read_transcript(c.emu, tr))
    return sumcheck_ref(c.emu, t, v, 3, [None] * sb)[0] == 'panic'


def vl_fail(c, tr, point):
    """`vlFail`, up to the checks between the calls (a failed check ends the Model before a later call: not modelled,
    so this is lenient there): a panic in `next_scalars(47)`, `grind_check`, the two `sumcheck`s, `next_scalars(3)` or
    the second `grind_check`, each reached when the calls before it succeed."""
    e = c.emu
    t = copy.deepcopy(read_transcript(e, tr))
    try:
        product = next_scalars(e, t, 47)
        if grind_ref(e, t, grinding_bits(46)) == 'err':
            return False
        s = sample(t['sponge'])
        k, _, v1 = sumcheck_ref(e, t, poly_eval(product, s), 3, list(point))
        if k != 'ok':
            return k == 'panic'
        k, _, _ = sumcheck_ref(e, t, v1, 4, [None] * 11)
        if k != 'ok':
            return k == 'panic'
        next_scalars(e, t, 3)
        grind_ref(e, t, grinding_bits(2))
    except Panic:
        return True
    except Err:
        return False
    return False


def eq_kernel(pt):
    out = [(0, 0)] * (1 << len(pt))
    out[0] = (1, 0)
    for k, r in enumerate(pt):
        for i in range(1 << k):
            v = out[i]
            h = e_mul(v[0], v[1], r[0], r[1])
            out[i + (1 << k)] = h
            out[i] = (v[0] ^ h[0], v[1] ^ h[1])
    return out



SCALED = align_size(16 * 1408)


class EqKernelC(Contract):
    name = 'EqKernelC'
    modules = ('Verifier.Multilinear.EqKernel',)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        s, p, n, sp = c.regs[10], c.regs[11], c.regs[12], c.sp
        live = {b: z for b, (z, _) in c.cap.live.items()}
        if s % 8 or not in_window(s, 24) or not (sp <= s and s + 24 <= STACKTOP or
                                                 any(b <= s and s + 24 <= b + z for b, z in live.items())):
            return 'SlotH'
        if n >= 64:
            return 'len'
        if n and (p % 8 or not read_ok(sp, p, 16 * n)):
            return 'ESliceH point'
        if n and not (p >= sp or any(b <= p and p + 16 * n <= b + z for b, z in live.items()) or
                      p + 16 * n <= BOT or TOP <= p):
            return 'KeptH point'
        if n and not apart(s, 24, p, 16 * n):
            return 'slot overlaps the point'
        return None

    def snap(self, c):
        e, p, n = c.emu, c.regs[11], c.regs[12]
        return [(e.peek(p + 16 * k), e.peek(p + 16 * k + 8)) for k in range(n)]

    def post(self, c, r):
        e, s, n = c.emu, c.regs[10], c.regs[12]
        cap, ptr, ln = vec(e, s)
        if n > 16:
            return None if ln == 1 << n else 'length'
        want = eq_kernel(c.data)
        if 'k2-ek-one' in MUT:
            want = [(1, 0)] + want[1:]
        got = [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(ln)]
        return None if ln <= cap and got == want else 'table'

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + 24

    def bufs(self, c, r):
        cap, ptr, _ = vec(c.emu, c.regs[10])
        return [(ptr, align_size(16 * cap))] if cap else []

    def D(self, c):
        return align_size(16 * (1 << c.regs[12]))

    def P(self, c):
        return self.D(c) + (SCALED if c.regs[12] >= 9 else 0)

    def stop(self, c, x, mem):
        return stop_exact(c, x, self.P(c), False)


CONTRACTS = {'k2pending': [SampleC(), GrindCheckC(), NextScalarsC(), SumcheckC(), EqKernelC()],
             'k2ek': [EqKernelC()]}
