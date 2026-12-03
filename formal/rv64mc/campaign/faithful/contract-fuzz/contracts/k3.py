# Wave K3's contract `VerifyKeccakC` (`ProofF/Keccak/VerifyKeccak/Defs.lean`): `verify_keccak` against a Python
# port of `Model.verifyKeccakRust` built from T's transcript references (`t2.py`, `t2b.py`) and K1's and K2's
# kernels (`k1_laneweights.py`, `k1_lineartranspose.py`, `k1_sumlocal.py`, `k2_verifylayer.py`, `k2_open.py`).
# `pre` checks each conjunct of `VkPre`: the slot (8-aligned, on the caller's stack), `TranscSlotPre` (`heap_pre`),
# the transcript on the caller's stack, `depth = 12`, `instance` (`ESliceH`, `OffFree`, apart from the transcript and
# the slot where nonempty), `output` (25 `E`s, `ESliceH`, `OffFree`, apart from both). `post` checks `VkPost` case by
# case on the reference: `Ok` exactly where it has openings (the slot's first word not the niche; the inputs' point
# and slices, the outputs' point and word or the `None` niche; the transcript at the final state, its proof reference
# kept; the three returned blocks 8-aligned, `bufs`), `Err` exactly where it fails without a panic. `stop` is the
# exact `a0 = 2 ∧ (¬ Room ∨ vkFail)`, `vkFail` the reference's panic. `P` and `D` are `vkP`.
# `MUT`: `k3-pre-depth` (`Pre`: depth 11 wanted), `k3-post-slices` (the reference's first slice changed),
# `k3-stop-noroom` (the stop: `¬ Room` not allowed), `k3-err-ok` (the `Err` post: an `Err` refused), `k3-p-low`
# (`P` only the weights' buffer). The cut predicates (`Cut.lean`) are `k3_cuts.py`'s, merged into `CUTS` here.
# Standard library only.
import copy
from contracts.common import Contract, apart, stop_exact, stop_fail, STACKTOP, MUT
from contracts.field import e_mul
from contracts.t2 import read_transcript, sponge_eq, next_scalar_ref, sample, Panic, collect_p
from contracts.t2b import heap_pre, off_free, next_scalars, sumcheck_ref, grind_ref, grinding_bits, poly_eval, Err, \
    sumcheck_p
from contracts.k1_laneweights import lane_weights, eslice_ok
from contracts.k1_lineartranspose import linear_transpose
from contracts.k1_sumlocal import at_local, dot
from contracts.k2_verifylayer import projected, iota, instance_weights, esum, xor, emul, segments, vl_p, read_vec
from contracts.k2_pending import eq_kernel
from contracts.k2_open import open_row
from llff import align_size

M64 = (1 << 64) - 1
SEEN = []  # each call's reference outcome and the scalars it read, for the unit driver's report
MOD = 'Verifier.Keccak.VerifyKeccak'
BASE = 0x800223f4
ZERO = (0, 0)
SLOT, TRANSCRIPT = 88, 360


def log2_ceil(v):
    return (max(v, 1) - 1).bit_length()


def slot_bits(depth):
    return log2_ceil(25 * segments(depth))


def getd(xs, i):
    return xs[i] if 0 <= i < len(xs) else ZERO


def mle(table, point):
    """`Model.multilinearEvalRust`."""
    if not (len(point) < 64 and len(table) == 1 << len(point)):
        return None
    cur = list(table)
    for r in point:
        cur = [xor(cur[2 * i], emul(xor(cur[2 * i], cur[2 * i + 1]), r)) for i in range(len(cur) // 2)]
    return getd(cur, 0)


def checked(t):
    return t['checked'] & 1


def next_scalar(e, t):
    k, v = next_scalar_ref(e, t)
    if k == 'err':
        raise Err()
    t['off'] += 1
    return v


def sc(e, t, claim, count, eqs):
    k, pt, v = sumcheck_ref(e, t, claim, count, eqs)
    if k == 'panic':
        raise Panic()
    if k == 'err':
        raise Err()
    return pt, v


def vl_ref(e, t, ls, depth, step, c):
    """`Model.verifyLayerRust ⟨ls, depth⟩ step c` on `t`: the next claim, or `Err`/`Panic` raised."""
    product = next_scalars(e, t, 47)
    if checked(t):
        segs = eq_kernel(c['point'][ls - 4:])
        io = iota(segs, min(segments(depth), len(segs)), depth, step, c['weights'])
        if xor(projected(c['mu'], product), emul(io, esum(c['mu']))) != c['value']:
            raise Err()
    if grind_ref(e, t, grinding_bits(46)) == 'err':
        raise Err()
    s = sample(t['sponge'])
    mu = instance_weights(s)
    kappa = esum(mu)
    point, value = sc(e, t, poly_eval(product, s), 3, list(c['point']))
    lp, value = sc(e, t, value, 4, [None] * 11)
    ts = next_scalars(e, t, 3)
    eq_z, eq_lane = eq_kernel(lp[:6]), eq_kernel(lp[6:])
    if checked(t):
        al = at_local(c['weights'], eq_z, eq_lane)
        if al is None or emul(al, xor(emul(kappa, ts[0]), emul(xor(kappa, ts[1]), ts[2]))) != value:
            raise Err()
    if grind_ref(e, t, grinding_bits(2)) == 'err':
        raise Err()
    beta = sample(t['sponge'])
    lw = lane_weights(eq_lane, beta)
    w = linear_transpose([emul(lw[j // 64], eq_z[j % 64]) for j in range(1600)])
    return dict(value=xor(ts[0], emul(beta, xor(ts[1], emul(beta, ts[2])))), mu=mu, point=point, weights=w)


def open_ref(e, t, ls, depth, c, first, count, value):
    """`Model.openRust`: `(slot, row, value)`."""
    slot, v = sc(e, t, value, 3, [None] * slot_bits(depth))
    return slot, open_row(eq_kernel(c['point'][ls - 4:]), eq_kernel(slot), c['weights'], first, count), v


def vk_ref(e, tr, ls, depth, inst, output):
    """`Model.verifyKeccakRust ⟨ls, depth⟩ inst output` on the transcript at `tr`: `(outcome, openings, t)`, the
    outcome `ok`, `err` (the Model's `none` without a panic) or `panic` (`vkFail`)."""
    t = copy.deepcopy(read_transcript(e, tr))
    if not (len(inst) == ls and len(output) == 25 and ls >= 4):
        return 'err', None, t
    try:
        nseg = segments(depth)
        sb = log2_ceil(nseg)
        if grind_ref(e, t, grinding_bits(sb + 5)) == 'err':
            return 'err', None, t
        segment = [sample(t['sponge']) for _ in range(sb)]
        lanes = eq_kernel([sample(t['sponge']) for _ in range(5)])
        weights = [emul(getd(lanes, j // 64), (1 << (j % 64), 0)) for j in range(1600)]
        d = dot(lanes[:25], output)
        if d is None:
            return 'err', None, t
        last = emul(getd(eq_kernel(segment), max(nseg - 1, 0)), d)
        committed = next_scalar(e, t) if nseg > 1 else ZERO
        first = dict(value=xor(committed, last), mu=eq_kernel(inst[:4]), point=inst[4:] + segment, weights=weights)
        claim = first
        for step in [0] + list(range(1, depth)):
            claim = vl_ref(e, t, ls, depth, step, claim)
        outputs = None
        if nseg > 1:
            slot, row, v = open_ref(e, t, ls, depth, first, 1, nseg - 1, committed)
            word = next_scalar(e, t)
            if checked(t) and emul(row[0], word) != v:
                return 'err', None, t
            outputs = (inst + slot, word)
        low, v = sc(e, t, claim['value'], 3, [None] * 4)
        slot, row, v = open_ref(e, t, ls, depth, claim, 0, nseg, v)
        slices = next_scalars(e, t, 64)
        if checked(t):
            al, dd = mle(claim['mu'], low), dot(row, slices)
            if al is None or dd is None or emul(al, dd) != v:
                return 'err', None, t
        return 'ok', dict(outputs=outputs, inputs=(low + claim['point'][:ls - 4] + slot, slices)), t
    except Panic:
        return 'panic', None, t
    except Err:
        return 'err', None, t


def alloc_p(n):
    return 0 if n == 0 else align_size(n)


def ek_p(n):
    return align_size(16 * (1 << n)) + (align_size(16 * 1408) if n >= 9 else 0)


def open_p():
    """`vkOpenP`."""
    return align_size(24 * 6) + sumcheck_p(3, 6) + ek_p(1) + ek_p(6)


def mle_p(t, n):
    if n < 64 and t == 1 << n:
        return align_size(16 * t) + (align_size(16 * 1408) if 256 <= t // 2 else 0)
    return 0


def vk_p(ls):
    """`vkP` (`VerifyKeccak/Defs.lean`)."""
    m3, m4 = max(ls - 3, 0), max(ls - 4, 0)
    if 'k3-p-low' in MUT:
        return align_size(16 * 1600)
    return (alloc_p(16) + alloc_p(16 * m3) + align_size(80) + ek_p(5) + align_size(16 * 1600) + ek_p(1) + ek_p(4) +
            12 * vl_p(ls, m3) + open_p() + alloc_p(16 * (ls + 6)) + sumcheck_p(3, 4) + open_p() + collect_p(64) +
            mle_p(16, 4) + alloc_p(16 * (4 + m4 + 6)))


def es(e, ptr, n):
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)]


class VerifyKeccakC(Contract):
    name = 'VerifyKeccakC'
    modules = (MOD,)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        x, sp, e = c.regs, c.sp, c.emu
        slot, tr, ip, n, op = x[10], x[11], x[14], x[15], x[16]
        if not (slot % 8 == 0 and sp <= slot and slot + SLOT <= STACKTOP):
            return 'slot not 8-aligned on the caller stack'
        f = heap_pre(c, tr, slot, SLOT)
        if f:
            return 'TranscSlotPre: ' + f
        if not (sp <= tr and tr + TRANSCRIPT <= STACKTOP):
            return 'transcript not on the caller stack'
        if x[13] != (11 if 'k3-pre-depth' in MUT else 12):
            return 'depth %d' % x[13]
        # `n < 2^59` is what Lean's `inWindow` gives (`ESliceH`'s window), stated here directly
        if n >= 1 << 59 or not eslice_ok(sp, ip, n) or ip + 16 * n >= 1 << 64:
            return 'instance ESliceH'
        if not off_free(c, ip, 16 * n):
            return 'instance in the free heap'
        if n and not (apart(ip, 16 * n, tr, TRANSCRIPT) and apart(ip, 16 * n, slot, SLOT)):
            return 'instance meets the transcript or the slot'
        if not eslice_ok(sp, op, 25):
            return 'output ESliceH'
        if not off_free(c, op, 400):
            return 'output in the free heap'
        if not (apart(op, 400, tr, TRANSCRIPT) and apart(op, 400, slot, SLOT)):
            return 'output meets the transcript or the slot'
        return None

    def snap(self, c):
        x, e = c.regs, c.emu
        inst, output = es(e, x[14], x[15]), es(e, x[16], 25)
        off0 = e.peek(x[11] + 336)
        t0 = copy.deepcopy(read_transcript(e, x[11]))
        outcome, o, t = vk_ref(e, x[11], x[12], x[13], inst, output)
        SEEN.append((outcome, t['off'] - off0))
        # the entry's transcript, arguments and heap, for the cut predicates (`k3_cuts.py`)
        return dict(outcome=outcome, o=o, t=t, proof0=e.peek(x[11] + 328), ls=x[12], t0=t0, inst=inst,
                    output=output, live0=dict(c.cap.live), tau=c.tau, seen=set(), hash0={}, cont={}, rec=None)

    def post(self, c, r):
        d, e, a0 = c.data, c.emu, c.regs[10]
        if d is None:
            return 'no snapshot'
        if e.peek(a0) == M64:
            if d['outcome'] != 'err' or 'k3-err-ok' in MUT:
                return 'Err where the Model has %s' % d['outcome']
            return None
        if d['outcome'] != 'ok':
            return 'Ok where the Model has %s' % d['outcome']
        o = d['o']
        pt, sl = read_vec(e, a0)[2], read_vec(e, a0 + 24)[2]
        want_sl = list(o['inputs'][1])
        if 'k3-post-slices' in MUT:
            want_sl[0] = xor(want_sl[0], (1, 0))
        if pt != o['inputs'][0]:
            return 'the inputs\' point differs'
        if sl != want_sl:
            return 'the slices differ'
        if o['outputs'] is None:
            if e.peek(a0 + 48) != M64:
                return 'outputs not None'
        else:
            if read_vec(e, a0 + 48)[2] != o['outputs'][0]:
                return 'the outputs\' point differs'
            if (e.peek(a0 + 72), e.peek(a0 + 80)) != o['outputs'][1]:
                return 'the outputs\' word differs'
        if any(p % 8 for p, _ in self.bufs(c, r)):
            return 'a result buffer is not 8-aligned'
        tr = c.regs[11]
        if e.peek(tr + 328) != d['proof0']:
            return 'the transcript\'s proof reference moved'
        got, want = read_transcript(e, tr), d['t']
        for k in ('proof', 'off', 'opening', 'checked'):
            if got[k] != want[k]:
                return 'transcript %s differs' % k
        return None if sponge_eq(e, tr, want['sponge']) else 'the sponge differs'

    def stop(self, c, x, mem):
        d = c.data or {}
        if 'k3-stop-noroom' in MUT:
            return stop_fail(c, x, d.get('outcome') == 'panic')
        return stop_exact(c, x, self.P(c), d.get('outcome') == 'panic')

    def bufs(self, c, r):
        e, a0 = c.emu, c.regs[10]
        if e.peek(a0) == M64:
            return []
        out = []
        for off in (0, 24) + (() if e.peek(a0 + 48) == M64 else (48,)):
            cap, ptr = e.peek(a0 + off), e.peek(a0 + off + 8)
            if cap:
                out.append((ptr, align_size(16 * cap)))
        return out

    def out(self, c, a):
        a0, tr = c.regs[10], c.regs[11]
        return a0 <= a < a0 + SLOT or tr <= a < tr + TRANSCRIPT

    def P(self, c):
        x = c.regs
        return vk_p(x[12]) if x[12] == x[15] and x[12] >= 4 else 0

    def D(self, c):
        return self.P(c)

    def site(self, c):
        return 'slot %s; transcript %s; instance %s (%d); output %s; depth %d; checked %d' % (
            c.region(c.regs[10], SLOT), c.region(c.regs[11], TRANSCRIPT), c.region(c.regs[14], 16 * c.regs[15]),
            c.regs[15], c.region(c.regs[16], 400), c.regs[13], c.emu.rb(c.regs[11] + 352) & 1)


CONTRACTS = {'k3': [VerifyKeccakC()]}
CUTS = {}
from contracts.k3_cuts import CUTS as _CUTS  # noqa: E402 (the cut predicates use this module)
CUTS.update(_CUTS)
