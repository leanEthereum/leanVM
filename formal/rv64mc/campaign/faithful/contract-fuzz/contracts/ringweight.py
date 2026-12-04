# Wave W2's draft of `RingWeight::evaluate`'s contract (`Rv64mcFaithful/ProofF/Whir/RingWeight/Contract.lean`,
# `RingEvalC`), against the Python port of `Model.RingWeightRust.evaluate` (`ring_weight` inlined; `whir2.ring_eval_r`,
# the port of `Model.ringWeightRust` definition by definition). `RingEvalC` checks every conjunct of `RingEvalPre`, in
# the Lean's order, the post's value, the stop's exact form (`a0 = 2 ∧ (¬ Room ∨ Fail)`) and, through `capture.Cap`,
# the frame (`ScopedXTH`'s `MayWriteH`, `Out` empty), the scoped heap post and the peak `ringEvalP`. `MUT` names a
# deliberate mutation (a negative control):
#   rw-pre-kept      `RingEvalPre` drops the point's `KeptH` (a Pre conjunct; refuted only by a placed point)
#   rw-stop-nofail   the stop allows no Model failure (a stop; caught by a run whose lengths differ)
#   rw-p-low         the peak `ringEvalP` one coordinate short (the exact stop and capture's peak check read it: caught
#                    by a `noroom` run whose top gap is `16 n` or `16 n + 8`)
#   rw-post-swap     the post expects the limbs swapped
# Standard library only.
from contracts.common import Contract, MUT, read_ok, stop_exact, BOT, TOP
from contracts.whir2 import ring_eval_r, evec, evec_blocks, in_heap_b, kept, eslice_ok, eslice
from contracts.t2b import alloc_p

RW_MOD = 'Verifier.RingSwitch.RingWeight.Evaluate'


def evec_ok(e, a):
    """`EVecAtH`'s side conditions: `len ≤ cap`, `cap < 2^64`, `ptr + 16 cap < 2^64`."""
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    return ln <= cap and ptr + 16 * cap < 1 << 64


def read_ring_weight(e, a):
    """`RingWeightOwnsH`: the weight `(point, coefficients)` and its blocks (point's, then coefficients')."""
    pt, co = evec(e, a), evec(e, a + 24)
    if pt is None or co is None or not evec_ok(e, a) or not evec_ok(e, a + 24):
        return None, None
    return (pt, co), evec_blocks(e, a) + evec_blocks(e, a + 24)


def ring_eval_p(w):
    """`ringEvalP` (`Whir/Callees.lean`)."""
    n = max(0, len(w[0]) - (1 if 'rw-p-low' in MUT else 0))
    return alloc_p(16 * n)


class RingEvalC(Contract):
    name = 'RingEvalC'
    modules = (RW_MOD,)
    stops = True
    shape = 'scoped'

    def pre(self, c):
        R, e = c.regs, c.emu
        if R[10] % 8:
            return 'aligned'
        if not read_ok(c.sp, R[10], 48):
            return 'ReadOk'
        w, bs = read_ring_weight(e, R[10])
        if w is None:
            return 'RingWeightOwnsH'
        if any(c.cap.live.get(b, (None,))[0] != s or not in_heap_b((b, s)) for b, s in bs):
            return 'weight blocks'
        n = R[12]
        if n > 1 << 12:
            return 'n too large to check'
        if not eslice_ok(c, R[11], n):
            return 'ESliceH'
        if 'rw-pre-kept' not in MUT and not kept(c, R[11], 16 * n):
            return 'KeptH'
        return None

    def snap(self, c):
        R, e = c.regs, c.emu
        w, _ = read_ring_weight(e, R[10])
        x = eslice(e, R[11], R[12])
        return w, x, ring_eval_r(w, x)

    def P(self, c):
        return ring_eval_p(c.data[0])

    def stop(self, c, x, mem):
        fail = c.data[2] is None and 'rw-stop-nofail' not in MUT
        return stop_exact(c, x, self.P(c), fail)

    def post(self, c, r):
        v = c.data[2]
        if v is None:
            return 'returned where the Model fails'
        if 'rw-post-swap' in MUT:
            v = (v[1], v[0])
        return None if (r[10], r[11]) == v else 'value differs'


CONTRACTS = {'ringweight': [RingEvalC()]}
