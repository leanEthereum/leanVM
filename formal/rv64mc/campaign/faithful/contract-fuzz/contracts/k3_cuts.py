# Wave K3's cut predicates of `verify_keccak` (`ProofF/Keccak/VerifyKeccak/Cut.lean`), one `cut_*` per Lean
# predicate, each checking every conjunct in the Lean order under the same names. The Model's values at a cut are
# those of a staged port of `Model.verifyKeccakRust` (`vk_run`, recording each stage's transcript state and values),
# run once per call from the entry's transcript; `Run*` holds by construction where the stage is reached, and the
# run from the entry is compared with `k3.vk_ref`. `Cont` runs the rest from the stage's state and values and
# compares its outcome, openings and final transcript with the whole run's (both of `Cont`'s equations: the result,
# and the panic as the outcome `panic`). `Fr`'s `FrameW` is capture's continuous frame check of the call in flight
# (no write outside the write set so far: the call's `bad` list), which also keeps `Static`; `M.code` is kept by the
# emulator (a store into code faults); `Ent` is `VkPre` at the entry (the call is snapshotted only where `pre`
# held). `Heap`'s `AllocAt` is the shadow heap's agreement with memory (capture checks it at every allocator call).
# `MUT` names a deliberate mutation of a cut: `k3-cut-slot88` (C252 wants `0x88 = log_steps + 1`), `k3-cut-j`
# (C294's cursor without its `+ 8`), `k3-cut-step` (C564's claim taken after `s + 1` layers), `k3-cut-blocks`
# (E948 without the segment's block), `k3-cut-cont` (`Cont` wanting another outcome), `k3-cut-apart` (C892's slot
# required to meet `mu`), `k3-cut-cap` (`Lp`'s and `Tl`'s weights capacity 1601), `k3-cut-errcap` (E1042's
# outputs block with its capacity from `x19`, not `0x50`: an `Err` entry's address equation).
import copy
from contracts.common import MUT, in_window, STACKLIM, apart
from contracts.t2 import read_transcript, sponge_eq, sample, Panic
from contracts.t2b import next_scalars, grind_ref, grinding_bits, Err
from contracts.k1_sumlocal import dot
from contracts.k2_verifylayer import xor, emul, segments
from contracts.k2_pending import eq_kernel
from contracts import k3
from llff import align_size

MOD = k3.MOD
BASE = k3.BASE
M64 = (1 << 64) - 1
FRAME = 0xa50
ALLOCA, HOLESA = 0xa0002008, 0xa0002010
SAVED = [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]   # at 0xa48 down to 0x9e8
ZERO = (0, 0)
OFFS = []  # each traced call's stream offset at each stage, for the unit driver's report
SAMPLE_J = {0, 1, 2, 63, 64, 65, 799, 1535, 1598, 1599}


MLE = 'Verifier.Multilinear.MultilinearEvalE'


def pc(label):
    return BASE + 4 * label


# ---- the staged Model ----

def first_claim(ls, depth, inst, seg, lp, c, d):
    """`vkFirst`."""
    lanes = eq_kernel(lp)
    w = [emul(k3.getd(lanes, j // 64), (1 << (j % 64), 0)) for j in range(1600)]
    last = emul(k3.getd(eq_kernel(seg), max(segments(depth) - 1, 0)), d)
    return dict(value=xor(c, last), mu=eq_kernel(inst[:4]), point=inst[4:] + seg, weights=w)


def vk_run(e, t, ls, depth, inst, output, start=0, v=None, rec=None):
    """`Model.verifyKeccakRust` from stage `start` (0 the entry, 1 after `grind_check`, 2 the segment, 3 the lanes,
    4 `committed` and the first claim, `4 + s` after `s` layers, 17 the outputs, 18 the pack's `sumcheck`, 19 the
    inputs' `open`, 20 the slices) at the state `t` with the values `v`: `(outcome, openings, t)`. Records each
    stage's `(t, values)` in `rec`."""
    v = dict(v or {})

    def mark(k):
        if rec is not None:
            rec[k] = (copy.deepcopy(t), copy.deepcopy(v))
    nseg = segments(depth)
    sb = k3.log2_ceil(nseg)
    try:
        if start <= 0:
            if not (len(inst) == ls and len(output) == 25 and ls >= 4):
                return 'err', None, t
            if grind_ref(e, t, grinding_bits(sb + 5)) == 'err':
                return 'err', None, t
            mark(1)
        if start <= 1:
            v['seg'] = [sample(t['sponge']) for _ in range(sb)]
            mark(2)
        if start <= 2:
            v['lp'] = [sample(t['sponge']) for _ in range(5)]
            mark(3)
        if start <= 3:
            d = dot(eq_kernel(v['lp'])[:25], output)
            if d is None:
                return 'err', None, t
            v['d'] = d
            v['c'] = k3.next_scalar(e, t) if nseg > 1 else ZERO
            v['first'] = first_claim(ls, depth, inst, v['seg'], v['lp'], v['c'], d)
            mark(4)
        if start <= 4 + depth - 1:
            s0 = max(start - 4, 0)
            claim = v['cl'] if s0 > 0 else v['first']
            for step in range(s0, depth):
                claim = k3.vl_ref(e, t, ls, depth, step, claim)
                v['cl'] = claim
                mark(5 + step)
        if start <= 16:
            if nseg > 1:
                v['os'] = k3.open_ref(e, t, ls, depth, v['first'], 1, nseg - 1, v['c'])
                v['w'] = k3.next_scalar(e, t)
                if k3.checked(t) and emul(v['os'][1][0], v['w']) != v['os'][2]:
                    return 'err', None, t
            mark(17)
        cl = v['cl']
        if start <= 17:
            v['low'], v['v'] = k3.sc(e, t, cl['value'], 3, [None] * 4)
            mark(18)
        if start <= 18:
            v['is'] = k3.open_ref(e, t, ls, depth, cl, 0, nseg, v['v'])
            mark(19)
        if start <= 19:
            v['sl'] = next_scalars(e, t, 64)
            mark(20)
        if k3.checked(t):
            al, dd = k3.mle(cl['mu'], v['low']), dot(v['is'][1], v['sl'])
            if al is None or dd is None or emul(al, dd) != v['is'][2]:
                return 'err', None, t
        outs = (inst + v['os'][0], v['w']) if nseg > 1 else None
        return 'ok', dict(outputs=outs, inputs=(v['low'] + cl['point'][:ls - 4] + v['is'][0], v['sl'])), t
    except Panic:
        return 'panic', None, t
    except Err:
        return 'err', None, t


# ---- the call, its trace ----

def _call(cap):
    """The current `verify_keccak` frame, its call record and snapshot, or `(f, None, None)`."""
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'VerifyKeccakC' and cc.data is not None:
            return f, cc, cc.data
    return f, None, None


def trace(cap, f, d):
    """The staged run from the entry's transcript (once per call), cross-checked with `vk_ref`'s outcome."""
    if d['rec'] is None:
        rec = {}
        x = f.regs
        out = vk_run(cap, copy.deepcopy(d['t0']), x[12], x[13], d['inst'], d['output'], 0, {}, rec)
        d['rec'], d['run'] = rec, out
        OFFS.append({k: rec[k][0]['off'] - d['t0']['off'] for k in sorted(rec)})
        d['runok'] = out[0] == d['outcome'] and out[1] == d['o']
    return d['rec']


def stage(cap, f, d, k):
    """`Run_k`: the stage reached; its `(t, values)`."""
    rec = trace(cap, f, d)
    if not d['runok']:
        return None, 'the staged run differs from vk_ref'
    if k not in rec:
        return None, 'Run: the Model does not reach stage %d' % k
    return rec[k], None


def first(*rs):
    for r in rs:
        if r is not None:
            return r
    return None


# ---- the frame, the heap, the transcript, the continuation ----

def fr(cap, f, cc):
    """`Fr`: `Ent` (the snapshot exists: `pre` held), `sp`, `Saved`, `FrameW` (no bad write so far); `Static`, code."""
    x = cap.x
    if cc.pre_fail is not None:
        return 'Ent: Pre failed'
    if x[2] != (f.sp - FRAME) & M64:
        return 'sp'
    for k, r in enumerate(SAVED):
        if cap.peek(x[2] + 0xa48 - 8 * k) != f.regs[r]:
            return 'Saved x%d' % r
    if cc.bad:
        return 'FrameW: a write outside the write set at %x' % cc.bad[0]
    return None


def heap(cap, d, own, delta, cut):
    """`Heap X own delta`: the blocks in use exactly `own` (the call's, named) and the entry's; `own` distinct, fresh,
    8-aligned, each ending at most `delta` above `tau`; the top too; every entry block's words as at the entry."""
    if isinstance(own, str):
        return own
    live, live0, tau = cap.live, d['live0'], d['tau']
    if len(set(own)) != len(own):
        return 'Heap: own blocks not distinct %r' % own
    want = {b: z for b, (z, _) in live0.items()}
    for b, z in own:
        if b in want:
            return 'Heap: own block %x is an entry block' % b
        want[b] = z
    got = {b: z for b, (z, _) in live.items()}
    if got != want:
        extra = sorted(set(got.items()) - set(want.items()))[:3]
        miss = sorted(set(want.items()) - set(got.items()))[:3]
        return 'Heap: live set differs: extra %s missing %s' % (
            ['%x+%d' % q for q in extra], ['%x+%d' % q for q in miss])
    for b, z in own:
        if b + z > tau + delta or b % 8:
            return 'Heap: own block %x+%d above tau + %d or unaligned' % (b, z, delta)
    if cap.hi > tau + delta:
        return 'Heap: the top %x above tau + %d' % (cap.hi, delta)
    if cut not in d['seen']:
        d['seen'].add(cut)
        for b, (z, _) in live0.items():
            h = hash(cap.get_bytes(b, z))
            if d['hash0'].setdefault(b, h) != h:
                return 'Heap: a word of an entry block changed'
    return None


def tr(cap, f, d, tk):
    """`Tr`: the transcript in memory at `tk`, its proof where it was."""
    a = f.regs[11]
    got = read_transcript(cap, a)
    for k in ('proof', 'off', 'opening', 'checked'):
        if got[k] != tk[k]:
            return 'Tr: %s %r, want %r' % (k, got[k], tk[k])
    if cap.peek(a + 328) != d['proof0']:
        return 'Tr: the proof reference moved'
    return None if sponge_eq(cap, a, tk['sponge']) else 'Tr: the sponge differs'


def cont(cap, f, d, k):
    """`Cont`: the rest from stage `k` gives the whole run's outcome (so its panic), openings and transcript."""
    if k not in d['cont']:
        t, v = d['rec'][k]
        x = f.regs
        r = vk_run(cap, copy.deepcopy(t), x[12], x[13], d['inst'], d['output'], k, v)
        whole = d['run']
        ok = r[0] == whole[0] and r[1] == whole[1] and (
            r[0] != 'ok' or all(r[2][q] == whole[2][q] for q in ('off', 'opening', 'checked', 'sponge')))
        if 'k3-cut-cont' in MUT:
            ok = ok and r[0] != whole[0]
        d['cont'][k] = None if ok else 'Cont: the rest from stage %d gives %s, the whole run %s' % (k, r[0], whole[0])
    return d['cont'][k]


def mnone(d):
    """`MNone`: the Model's run is `none` and `vkFail` false (the outcome `err`)."""
    return None if d['outcome'] == 'err' else 'MNone: the Model has %s' % d['outcome']


# ---- representations ----

def bufh(ptr, n):
    """`BufH ptr n`'s blocks."""
    return [(ptr, align_size(n))] if n else []


def es_ok(cap, p, xs):
    """`ES M p xs`."""
    if p + 16 * len(xs) >= 1 << 64:
        return False
    return all((cap.peek(p + 16 * k), cap.peek(p + 16 * k + 8)) == tuple(xs[k]) for k in range(len(xs)))


def evecw(cap, cw, p, lw, xs, what):
    """`EVecW M cap ptr len xs`: its blocks, or a failure."""
    if xs is not None and lw != len(xs):
        return '%s: len %d, want %d' % (what, lw, len(xs))
    n = lw if xs is None else len(xs)
    if not (n <= cw and p + 16 * cw < 1 << 64):
        return '%s: cap %x len %d' % (what, cw, n)
    if xs is not None and not es_ok(cap, p, xs):
        return '%s: elements differ' % what
    return bufh(p, 16 * cw)


def evec(cap, a, xs, what):
    """`EVecAtH M a xs` (`xs = None`: `∃ es`): its blocks, or a failure."""
    return evecw(cap, cap.peek(a), cap.peek(a + 8), cap.peek(a + 16), xs, what)


def claim(cap, a, c, what):
    """`KeccakClaimAtH M a c` (`c = None`: `∃ c`): its blocks `bm ++ bp ++ bw`, or a failure."""
    out = []
    for off, k in ((0, 'mu'), (24, 'point'), (48, 'weights')):
        b = evec(cap, a + off, None if c is None else c[k], '%s.%s' % (what, k))
        if isinstance(b, str):
            return b
        out += b
    if c is not None and (cap.peek(a + 72), cap.peek(a + 80)) != tuple(c['value']):
        return '%s.value differs' % what
    return out


def eb(ptr, cw, what):
    """`EB ptr cap`: its blocks, or a failure."""
    return '%s: 16 cap overflows' % what if 16 * cw >= 1 << 64 else bufh(ptr, 16 * cw)


def eslice(cap, sp, ptr, lw, xs, what):
    """`ESliceH env sp ptr len xs M`."""
    if lw != len(xs) or not es_ok(cap, ptr, xs):
        return '%s: ESliceH contents' % what
    n = len(xs)
    if n and not (ptr % 8 == 0 and in_window(ptr, 16 * n) and (ptr + 16 * n <= STACKLIM or sp <= ptr)):
        return '%s: ESliceH window' % what
    return None


def sized(ls, c):
    return None if (len(c['point']) == ls - 3 and len(c['mu']) == 16 and len(c['weights']) == 1600) else 'Sized'


def limbs_in(lo, hi, e, what):
    return None if (lo, hi) == tuple(e) else '%s: limbs differ' % what


class Ctx:
    """The cut's view: registers `x`, the frame slot `at(o)`, the entry `f`, the call `cc`, its snapshot `d`."""

    def __init__(self, cap):
        self.cap = cap
        self.f, self.cc, self.d = _call(cap)
        self.x = cap.x
        self.sp = cap.x[2]
        if self.d is not None:
            self.e = self.f.regs
            self.ls = self.e[12]

    def at(self, o):
        return self.cap.peek(self.sp + o)

    def slots(self, want):
        for o, v in want:
            if self.at(o) != v & M64:
                return 'slot %x: %x, want %x' % (o, self.at(o), v & M64)
        return None

    def regs(self, want):
        for r, v in want:
            if self.x[r] != v & M64:
                return 'x%d: %x, want %x' % (r, self.x[r], v & M64)
        return None

    def inst_h(self):
        return eslice(self.cap, self.sp, self.e[14], self.e[15], self.d['inst'], 'InstH')

    def out_h(self):
        return eslice(self.cap, self.sp, self.e[16], 25, self.d['output'], 'OutH')

    def sh(self):
        return self.slots([(0x90, self.e[12]), (0x98, 12)])

    def sres(self):
        return self.slots([(0x60, self.e[10]), (0x48, self.ls - 4)])

    def sin(self):
        return self.slots([(0x50, self.e[14]), (0x88, self.ls)])

    def seg_b(self):
        r = self.slots([(0x58, 16), (0x78, 1)])
        return r if r else bufh(self.at(0x68), 16)


def collect(*parts):
    """Each part a failure (str), `None` (passed) or a list of blocks; the blocks in order, or the first failure."""
    out = []
    for p in parts:
        if isinstance(p, str):
            return p
        if p is not None:
            out += p
    return out


def checked_cut(label):
    """A cut's predicate run only inside a checked `verify_keccak` call (its snapshot taken)."""
    def wrap(pred):
        def full(cap):
            X = Ctx(cap)
            if X.d is None:
                return None
            return pred(X)
        full.label = label
        return full
    return wrap


# ---- part A ----

@checked_cut(109)
def cut_109(X):
    """`C109`: Fr, Heap [] 0, Run1, Tr t1, Cont (kGrind), Sh, 0x80 = output, InstH, OutH, x18 = 1, x21 = a5,
    x26 = a4, x24 = 12, x22 = transcript, x25 = result."""
    (t1, v), r = stage(X.cap, X.f, X.d, 1)
    return first(fr(X.cap, X.f, X.cc), heap(X.cap, X.d, [], 0, 109), r, tr(X.cap, X.f, X.d, t1),
                 cont(X.cap, X.f, X.d, 1), X.sh(), X.slots([(0x80, X.e[16])]), X.inst_h(), X.out_h(),
                 X.regs([(18, 1), (21, X.e[15]), (26, X.e[14]), (24, 12), (22, X.e[11]), (25, X.e[10])]))


def _stage(X, k):
    rec, r = stage(X.cap, X.f, X.d, k)
    return (rec if rec else (None, None)), r


# ---- parts B to D ----

@checked_cut(149)
def cut_149(X):
    """`C149`: Fr, Heap [bS] (vkS149), Run2, Tr t2, Cont (kSeg), Sh, 0x80 = output, InstH, OutH, x18 = 1,
    x19 = 16, BufH x20 16 bS, ES x20 seg, x21 = a5, x22, x23, x24 = 12, x25 = result, x26 = a4."""
    (t2, v), r = _stage(X, 2)
    if r:
        return r
    c = X.cap
    bS = bufh(X.x[20], 16)
    return first(fr(c, X.f, X.cc), heap(c, X.d, bS, vk_s(1, X.ls), 149), tr(c, X.f, X.d, t2), cont(c, X.f, X.d, 2),
                 X.sh(), X.slots([(0x80, X.e[16])]), X.inst_h(), X.out_h(),
                 X.regs([(18, 1), (19, 16)]), None if es_ok(c, X.x[20], v['seg']) else 'ES x20 seg',
                 X.regs([(21, X.e[15]), (22, X.e[11]), (23, ALLOCA), (24, 12), (25, X.e[10]), (26, X.e[14])]))


@checked_cut(252)
def cut_252(X):
    """`C252`: Fr, Heap (bL ++ bP ++ bS) (vkS252), Run3, Tr t3, Cont (kLanes), Sh, 0x80 = output, 0x88 = ls,
    0x48 = ls - 4, InstH, OutH, EVecAtH 0xa0 (inst[4..] ++ seg) bP, BufH x9 80 bL, ES x9 lp[..4], (x10, x11) lp[4],
    x18 = 1, x19 = 16, BufH x20 16 bS, ES x20 seg, x21 = holes, x22, x23, x24, x25, x26."""
    (t3, v), r = _stage(X, 3)
    if r:
        return r
    c = X.cap
    want88 = X.ls + (1 if 'k3-cut-slot88' in MUT else 0)
    bP = evec(c, X.sp + 0xa0, X.d['inst'][4:] + v['seg'], 'EVecAtH 0xa0')
    own = collect(bufh(X.x[9], 80), bP, bufh(X.x[20], 16))
    return first(fr(c, X.f, X.cc), heap(c, X.d, own, vk_s(3, X.ls), 252), tr(c, X.f, X.d, t3),
                 cont(c, X.f, X.d, 3), X.sh(), X.slots([(0x80, X.e[16]), (0x88, want88), (0x48, X.ls - 4)]),
                 X.inst_h(), X.out_h(), None if es_ok(c, X.x[9], v['lp'][:4]) else 'ES x9 lp[..4]',
                 limbs_in(X.x[10], X.x[11], v['lp'][4], 'x10 x11'), X.regs([(18, 1), (19, 16)]),
                 None if es_ok(c, X.x[20], v['seg']) else 'ES x20 seg',
                 X.regs([(21, HOLESA), (22, X.e[11]), (23, ALLOCA), (24, 12), (25, X.e[10]), (26, X.e[14])]))


def wt(X, j, full=True):
    """`Wt X V t3 j`: Fr, Heap (bW ++ bL ++ bP ++ bS) (vkS294), Run3, Tr t3, Cont (kLanes), Sh, 0x80 = output, Sres,
    Sin, SegB, ES 0x68 seg, InstH, OutH, EVecAtH 0xa0 point bP, EVecAtH 0xb8 lanes bL, BufH 0x70 25600 bW,
    ES 0x70 (vkWeights lanes)[..j], x22, x23, x24 = 12, x27 = 0xc0, x9 = 0xc8. Away from the sampled `j`: the
    registers and the last weight written."""
    (t3, v), r = _stage(X, 3)
    if r:
        return r
    c = X.cap
    wp = X.at(0x70)
    w = v.get('_w')
    if w is None:
        w = v['_w'] = first_claim(X.ls, X.e[13], X.d['inst'], v['seg'], v['lp'], ZERO, ZERO)['weights']
    regs = X.regs([(22, X.e[11]), (23, ALLOCA), (24, 12), (27, X.at(0xc0)), (9, X.at(0xc8))])
    if not full:
        return first(regs, None if j == 0 or es_ok(c, wp + 16 * (j - 1), w[j - 1:j]) else 'ES 0x70: weight j - 1')
    sb = X.seg_b()
    own = collect(bufh(wp, 25600), evec(c, X.sp + 0xb8, eq_kernel(v['lp']), 'EVecAtH 0xb8'),
                  evec(c, X.sp + 0xa0, X.d['inst'][4:] + v['seg'], 'EVecAtH 0xa0'), sb)
    return first(fr(c, X.f, X.cc), heap(c, X.d, own, vk_s(5, X.ls), 294), tr(c, X.f, X.d, t3),
                 cont(c, X.f, X.d, 3), X.sh(), X.slots([(0x80, X.e[16])]), X.sres(), X.sin(),
                 None if es_ok(c, X.at(0x68), v['seg']) else 'ES 0x68 seg', X.inst_h(), X.out_h(),
                 None if es_ok(c, wp, w[:j]) else 'ES 0x70 weights[..%d]' % j, regs)


@checked_cut(294)
def cut_294(X):
    """`C294 j` (`j = x11`): Wt j, j < 1600, x11 = j, x20 = 0x70 + 16 j + 8, x21 = 1, x25 = 1600 (Wt in full at
    the sampled `j`)."""
    j = X.x[11]
    if j >= 1600:
        return 'j < 1600'
    off = 16 * j + (0 if 'k3-cut-j' in MUT else 8)
    return first(X.regs([(20, X.at(0x70) + off), (21, 1), (25, 1600)]), wt(X, j, j in SAMPLE_J))


@checked_cut(336)
def cut_336(X):
    """`C336`: Wt 1600."""
    return wt(X, 1600)


# ---- part E ----

@checked_cut(488)
def cut_488(X):
    """`C488`: Fr, Heap (bMu ++ bW ++ bL ++ bP ++ bS) (vkS488), Run4, Tr t4, Cont (kBody), Sh, Sres, Sin, SegB,
    InstH, 0x80 = c.lo, x20 = c.hi, EVecAtH 0xa0 first.point bP, EVecAtH 0xb8 lanes bL, BufH 0x70 25600 bW,
    ES 0x70 first.weights, EVecAtH 0xd0 first.mu bMu, (x8, x9) first.value, x22, x23, x24, x27 = 0xc0."""
    (t4, v), r = _stage(X, 4)
    if r:
        return r
    c, fc = X.cap, v['first']
    wp = X.at(0x70)
    own = collect(evec(c, X.sp + 0xd0, fc['mu'], 'EVecAtH 0xd0'), bufh(wp, 25600),
                  evec(c, X.sp + 0xb8, eq_kernel(v['lp']), 'EVecAtH 0xb8'),
                  evec(c, X.sp + 0xa0, fc['point'], 'EVecAtH 0xa0'), X.seg_b())
    return first(fr(c, X.f, X.cc), heap(c, X.d, own, vk_s(7, X.ls), 488), tr(c, X.f, X.d, t4),
                 cont(c, X.f, X.d, 4), X.sh(), X.sres(), X.sin(), X.inst_h(),
                 X.slots([(0x80, v['c'][0])]), X.regs([(20, v['c'][1])]),
                 None if es_ok(c, wp, fc['weights']) else 'ES 0x70 first.weights',
                 limbs_in(X.x[8], X.x[9], fc['value'], 'x8 x9'),
                 X.regs([(22, X.e[11]), (23, ALLOCA), (24, 12), (27, X.at(0xc0))]))


# ---- parts F and G ----

# `Lp`'s and `Tl`'s weights capacity (the `Err` paths free the first claim's weights by it, label 1008);
# `k3-cut-cap` asks another (read at the check: `MUT` is filled after import).
def cap1600():
    return 1601 if 'k3-cut-cap' in MUT else 1600


def lp(X, v):
    """`Lp`: Fr, Sh, Sres, Sin, SegB, InstH, 0x80 = c.lo, 0x40 = c.hi, EVecAtH 0xb8 lanes bL, KeccakClaimAtH 0xd0
    first bF, 0x70 = 0x108, 0x100 = 1600, Sized cl, x22, x23, x24 = 12, x27 = 0xc0: the blocks `bF ++ bL ++ bS`, or a failure."""
    c = X.cap
    bS = X.seg_b()
    r = first(fr(c, X.f, X.cc), X.sh(), X.sres(), X.sin(), bS if isinstance(bS, str) else None, X.inst_h(),
              X.slots([(0x80, v['c'][0]), (0x40, v['c'][1])]))
    if r:
        return r
    bL = evec(c, X.sp + 0xb8, eq_kernel(v['lp']), 'EVecAtH 0xb8')
    bF = claim(c, X.sp + 0xd0, v['first'], 'first')
    r = first(bL if isinstance(bL, str) else None, bF if isinstance(bF, str) else None,
              X.slots([(0x70, X.at(0x108)), (0x100, cap1600())]), sized(X.ls, v['cl']),
              X.regs([(22, X.e[11]), (23, ALLOCA), (24, 12), (27, X.at(0xc0))]))
    return r if r else bF + bL + bS


@checked_cut(564)
def cut_564(X):
    """`C564 s` (`s = x18`): Lp, Heap (bC ++ bF ++ bL ++ bS) (vkSL s), 1 <= s < 12, RunL s, Tr, Cont (kFrom s),
    KeccakClaimAtH 0x128 cl bC, x18 = s, x8 = 0x130, x26 = 0x128, x19 = sp + 0x140, x21 = sp + 0x5d8."""
    s = X.x[18]
    if not 1 <= s < 12:
        return '1 <= s < 12'
    k = 4 + s + (1 if 'k3-cut-step' in MUT else 0)
    (ts, v), r = _stage(X, k)
    if r:
        return r
    rest = lp(X, v)
    if isinstance(rest, str):
        return rest
    bC = claim(X.cap, X.sp + 0x128, v['cl'], 'claim 0x128')
    own = collect(bC, rest)
    return first(heap(X.cap, X.d, own, vk_s(7 + s, X.ls), 564), tr(X.cap, X.f, X.d, ts), cont(X.cap, X.f, X.d, k),
                 X.regs([(8, X.at(0x130)), (26, X.at(0x128)), (19, X.sp + 0x140), (21, X.sp + 0x5d8)]))


@checked_cut(541)
def cut_541(X):
    """`C541 s` (`s = x18 + 1`): Lp, Heap (bm ++ bp ++ bw ++ bF ++ bL ++ bS) (vkSL s), 2 <= s <= 12, RunL s, Tr,
    Cont (kFrom s), EVecW (x20, x9, x25) cl.mu bm, EVecAtH 0x180 cl.point bp, EVecAtH 0x198 cl.weights bw,
    EAtH 0x1b0 cl.value, x18 = s - 1, x19 = sp + 0x140, x21 = sp + 0x5d8."""
    s = X.x[18] + 1
    if not 2 <= s <= 12:
        return '2 <= s <= 12'
    (ts, v), r = _stage(X, 4 + s)
    if r:
        return r
    rest = lp(X, v)
    if isinstance(rest, str):
        return rest
    c, cl = X.cap, v['cl']
    own = collect(evecw(c, X.x[20], X.x[9], X.x[25], cl['mu'], 'EVecW mu'),
                  evec(c, X.sp + 0x180, cl['point'], 'EVecAtH 0x180'),
                  evec(c, X.sp + 0x198, cl['weights'], 'EVecAtH 0x198'), rest)
    return first(heap(c, X.d, own, vk_s(7 + s, X.ls), 541), tr(c, X.f, X.d, ts), cont(c, X.f, X.d, 4 + s),
                 X.slots([(0x1b0, cl['value'][0]), (0x1b8, cl['value'][1])]),
                 X.regs([(19, X.sp + 0x140), (21, X.sp + 0x5d8)]))


@checked_cut(682)
def cut_682(X):
    """`C682`: Lp, Heap (bC ++ bF ++ bL ++ bS) (vkSL 12), RunL 12, Tr, Cont (kTail), KeccakClaimAtH 0x128 cl bC,
    x20 = 0x128, x9 = 0x130, x25 = 0x138."""
    (t5, v), r = _stage(X, 16)
    if r:
        return r
    rest = lp(X, v)
    if isinstance(rest, str):
        return rest
    own = collect(claim(X.cap, X.sp + 0x128, v['cl'], 'claim 0x128'), rest)
    return first(heap(X.cap, X.d, own, vk_s(19, X.ls), 682), tr(X.cap, X.f, X.d, t5), cont(X.cap, X.f, X.d, 16),
                 X.regs([(20, X.at(0x128)), (9, X.at(0x130)), (25, X.at(0x138))]))


# ---- parts H to K ----

def tl(X, v):
    """`Tl`: Fr, Sres, SegB, EVecAtH 0xb8 lanes bL, KeccakClaimAtH 0xd0 first bF, 0x70 = 0x108, KeccakClaimAtH 0x128
    cl bC, Sized cl, x20 = 0x128, x9 = 0x130, x23, x27 = 0xc0: the blocks `bC ++ bF ++ bL ++ bS`, or a failure."""
    c = X.cap
    bS = X.seg_b()
    bL = evec(c, X.sp + 0xb8, eq_kernel(v['lp']), 'EVecAtH 0xb8')
    bF = claim(c, X.sp + 0xd0, v['first'], 'first')
    bC = claim(c, X.sp + 0x128, v['cl'], 'claim 0x128')
    r = first(fr(c, X.f, X.cc), X.sres(), *[b for b in (bS, bL, bF) if isinstance(b, str)],
              X.slots([(0x70, X.at(0x108)), (0x100, cap1600())]), bC if isinstance(bC, str) else None,
              sized(X.ls, v['cl']),
              X.regs([(20, X.at(0x128)), (9, X.at(0x130)), (23, ALLOCA), (27, X.at(0xc0))]))
    return r if r else bC + bF + bL + bS


@checked_cut(823)
def cut_823(X):
    """`C823`: Tl, Heap (bO ++ bC ++ bF ++ bL ++ bS) (vkS823), RunO, Tr t7, Cont (kInputs), Sh, 0x88 = ls,
    EVecAtH 0x1c0 (inst ++ os.slot) bO, x19 = 0x1c0, 0x30 = 0x1c8, 0x28 = 0x1d0, 0x40 = w.lo, 0x38 = w.hi,
    x25 = 0x138, x22, x24 = 12."""
    (t7, v), r = _stage(X, 17)
    if r:
        return r
    rest = tl(X, v)
    if isinstance(rest, str):
        return rest
    c = X.cap
    own = collect(evec(c, X.sp + 0x1c0, X.d['inst'] + v['os'][0], 'EVecAtH 0x1c0'), rest)
    return first(heap(c, X.d, own, vk_s(21, X.ls), 823), tr(c, X.f, X.d, t7), cont(c, X.f, X.d, 17), X.sh(),
                 X.slots([(0x88, X.ls)]), X.regs([(19, X.at(0x1c0))]),
                 X.slots([(0x30, X.at(0x1c8)), (0x28, X.at(0x1d0)), (0x40, v['w'][0]), (0x38, v['w'][1])]),
                 X.regs([(25, X.at(0x138)), (22, X.e[11]), (24, 12)]))


def inn(X, v, delta, cut, t10):
    """`In`: Tl, bs = bSl ++ bIs ++ bLow ++ bO ++ (Tl's), Heap bs delta, RunN, Tr t10, EVecW (0x50, 0x30, 0x28)
    (inst ++ os.slot) bO, 0x40 = w.lo, 0x38 = w.hi, EVecW (x18, 0x80, x21) low bLow, EVecW (x19, 0x88, x8) is.slot
    bIs, ES 0x1c0 is.row, EVecW (x24, 0x20, 0x18) sl bSl, 0x10 = iv.lo."""
    rest = tl(X, v)
    if isinstance(rest, str):
        return rest
    c, x = X.cap, X.x
    own = collect(evecw(c, x[24], X.at(0x20), X.at(0x18), v['sl'], 'slices'),
                  evecw(c, x[19], X.at(0x88), x[8], v['is'][0], 'inputs slot'),
                  evecw(c, x[18], X.at(0x80), x[21], v['low'], 'low'),
                  evecw(c, X.at(0x50), X.at(0x30), X.at(0x28), X.d['inst'] + v['os'][0], 'outputs'), rest)
    return first(heap(c, X.d, own, delta, cut), tr(c, X.f, X.d, t10),
                 X.slots([(0x40, v['w'][0]), (0x38, v['w'][1])]),
                 None if es_ok(c, X.sp + 0x1c0, v['is'][1]) else 'ES 0x1c0 row',
                 X.slots([(0x10, v['is'][2][0])]))


def checked_tr(X):
    return X.cap.rb(X.e[11] + 352) & 1


@checked_cut(892)
def cut_892(X):
    """`C892`: In (vkS892), t10.checked, ContF, 0x8 = iv.hi, x10 = sp + 0x5c0, x11 = x9, x12 = x25, x25 = 0x138,
    x13 = 0x80, x14 = x21, Apart (sp + 0x5c0) 24 x11 (16 |mu|), Apart (sp + 0x5c0) 24 x13 (16 |low|), x1 = hi
    (the `auipc` half of the call at 891: `pc(891)` plus the target's offset rounded to its upper 20 bits)."""
    (t10, v), r = _stage(X, 20)
    if r:
        return r
    x, a = X.x, X.sp + 0x5c0
    e = next(ad for ad, i in X.cap.entry_fi.items() if X.cap.mods[i] == MLE)
    hi = (pc(891) + ((e - pc(891) + 0x800) & ~0xfff)) % (1 << 64)
    ap1 = apart(a, 24, x[11], 16 * len(v['cl']['mu']))
    if 'k3-cut-apart' in MUT:
        ap1 = not ap1
    return first(inn(X, v, vk_s(24, X.ls), 892, t10), None if checked_tr(X) else 't10.checked',
                 cont(X.cap, X.f, X.d, 20), X.slots([(0x8, v['is'][2][1])]),
                 X.regs([(10, a), (11, x[9]), (12, x[25]), (25, X.at(0x138)), (13, X.at(0x80)), (14, x[21]),
                         (1, hi)]),
                 None if ap1 else 'Apart slot mu',
                 None if apart(a, 24, x[13], 16 * len(v['low'])) else 'Apart slot low')


@checked_cut(1094)
def cut_1094(X):
    """`C1094`: In (vkS892), not t10.checked, ContF."""
    (t10, v), r = _stage(X, 20)
    if r:
        return r
    return first(inn(X, v, vk_s(24, X.ls), 1094, t10), 'not t10.checked' if checked_tr(X) else None,
                 cont(X.cap, X.f, X.d, 20))


@checked_cut(1174)
def cut_1174(X):
    """`C1174`: In (vkS1174), t10.checked, ContF, 0x8 = iv.hi, mle(cl.mu, low) = a with (x25, x22) a,
    x26 = holes."""
    (t10, v), r = _stage(X, 20)
    if r:
        return r
    a = k3.mle(v['cl']['mu'], v['low'])
    return first(inn(X, v, vk_s(25, X.ls), 1174, t10), None if checked_tr(X) else 't10.checked',
                 cont(X.cap, X.f, X.d, 20), X.slots([(0x8, v['is'][2][1])]),
                 'multilinear_eval none' if a is None else limbs_in(X.x[25], X.x[22], a, 'x25 x22'),
                 X.regs([(26, HOLESA)]))


@checked_cut(1096)
def cut_1096(X):
    """`C1096`: In (vkS1174), the run `some (opening, t10)`, not vkFail, x25 = result, x26 = holes."""
    (t10, v), r = _stage(X, 20)
    if r:
        return r
    d = X.d
    ok = d['outcome'] == 'ok' and d['run'][1] == d['o']
    return first(inn(X, v, vk_s(25, X.ls), 1096, t10), None if ok else 'the run is not some (opening, t10)',
                 X.regs([(25, X.e[10]), (26, HOLESA)]))


# ---- the `Err` entries ----

def ebase(X):
    """`EBase`: Fr, MNone, 0x60 = result, x23."""
    return first(fr(X.cap, X.f, X.cc), mnone(X.d), X.slots([(0x60, X.e[10])]), X.regs([(23, ALLOCA)]))


def lanes_b(X):
    return evec(X.cap, X.sp + 0xb8, None, 'LanesB')


def first_b(X):
    """`FirstB`: ∃ c, KeccakClaimAtH 0xd0 c, 0x70 = 0x108, 0x100 = 1600."""
    r = X.slots([(0x70, X.at(0x108)), (0x100, 1600)])
    return r if r else claim(X.cap, X.sp + 0xd0, None, 'FirstB')


def cur_b(X):
    return claim(X.cap, X.sp + 0x128, None, 'CurB')


def drops(X):
    """`Drops`: CurB, FirstB, LanesB, SegB: `bC ++ bF ++ bL ++ bS`."""
    return collect(cur_b(X), first_b(X), lanes_b(X), X.seg_b())


def out_b(X, cw):
    return eb(X.at(0x30), cw, 'OutB')


def err_cut(label, blocks, more=None):
    """An `Err` entry: EBase, Heap (blocks) (vkP), the blocks' predicates (in `blocks`), then `more`."""
    @checked_cut(label)
    def pred(X):
        r = ebase(X)
        if r:
            return r
        own = blocks(X)
        return first(heap(X.cap, X.d, own, k3.vk_p(X.ls), label), more(X) if more else None)
    pred.__doc__ = blocks.__doc__
    return pred


def b627(X):
    """`E627`: Heap (bF ++ bL ++ bS), FirstB, LanesB, SegB, x10 = niche."""
    return collect(first_b(X), lanes_b(X), X.seg_b())


def b637(X):
    """`E637`: Heap (bW ++ bL ++ bP ++ bS), BufH 0x70 25600 bW, LanesB, x27 = 0xc0, ∃ es EVecAtH 0xa0, SegB."""
    return collect(bufh(X.at(0x70), 25600), lanes_b(X), X.regs([(27, X.at(0xc0))]),
                   evec(X.cap, X.sp + 0xa0, None, 'EVecAtH 0xa0'), X.seg_b())


def b670(X):
    """`E670`, `E917`: Heap (bC ++ bF ++ bL ++ bS), Drops; x26 = 0x128 and x8 (670) or x9 (917) = 0x130."""
    return drops(X)


def b925(X):
    """`E925`, `E929`: Heap (bOs ++ bC ++ bF ++ bL ++ bS), Drops, EB x21 x18 bOs, x26 = 0x128, x9 = 0x130."""
    return collect(eb(X.x[21], X.x[18], 'EB x21 x18'), drops(X))


def b902(X):
    """`E902`: Heap (bSl ++ bIs ++ bLow ++ bO ++ Drops), Drops, EB 0x20 x24, EB 0x88 x19, EB 0x80 x18, OutB 0x50,
    x20 = 0x128, x9 = 0x130, x25 = result, x12 in {8, 16}, x26 = holes."""
    x = X.x
    d = drops(X)
    return collect(eb(X.at(0x20), x[24], 'EB slices'), eb(X.at(0x88), x[19], 'EB inputs slot'),
                   eb(X.at(0x80), x[18], 'EB low'), out_b(X, X.at(0x50)), d)


def b1034(X):
    """`E1034`: Heap (bO ++ Drops), Drops, OutB x19, x26 = niche, x20 = 0x128, x9 = 0x130."""
    return collect(out_b(X, X.x[19]), drops(X))


def b1042(X):
    """`E1042`: Heap (bLow ++ bO ++ Drops), Drops, EB 0x80 x18, OutB 0x50, x20 = 0x128, x9 = 0x130."""
    cw = X.x[19] if 'k3-cut-errcap' in MUT else X.at(0x50)
    return collect(eb(X.at(0x80), X.x[18], 'EB low'), out_b(X, cw), drops(X))


def b1051(X):
    """`E1051`: Heap (bIs ++ bLow ++ bO ++ Drops), Drops, EB 0x88 x19, EB 0x80 x18, OutB 0x50, x10 = niche,
    x20 = 0x128, x9 = 0x130."""
    return collect(eb(X.at(0x88), X.x[19], 'EB inputs slot'), eb(X.at(0x80), X.x[18], 'EB low'),
                   out_b(X, X.at(0x50)), drops(X))


def edone(X):
    """`EDone`'s part past `EBase`: the niche in the slot's first word, x8 = 1, x21 = 16."""
    return first(None if X.cap.peek(X.e[10]) == M64 else 'the slot\'s first word is not the niche',
                 X.regs([(8, 1), (21, 16)]))


def b948(X):
    """`E948`: EDone, Heap (bC ++ bF ++ bL ++ bS), Drops, x26 = 0x128, x26 != 0, x9 = 0x130."""
    r = edone(X)
    if r:
        return r
    d = drops(X)
    if 'k3-cut-blocks' in MUT and not isinstance(d, str):
        d = d[:-1]
    return d


def b957(X):
    """`E957`: EDone, Heap (bp ++ bw ++ bF ++ bL ++ bS), ∃ EVecAtH 0x140, ∃ EVecAtH 0x158, FirstB, LanesB, SegB."""
    r = edone(X)
    return r if r else collect(evec(X.cap, X.sp + 0x140, None, 'EVecAtH 0x140'),
                               evec(X.cap, X.sp + 0x158, None, 'EVecAtH 0x158'), first_b(X), lanes_b(X), X.seg_b())


def b1015(X):
    """`E1015`: EDone, Heap (b ++ bS), EB x11 x13 b, x13 != 0, SegB, x9 = holes."""
    r = edone(X)
    return r if r else collect(eb(X.x[11], X.x[13], 'EB x11 x13'), X.seg_b())


def b1023(X):
    """`E1023`: EDone, Heap bS, SegB, x9 = holes."""
    r = edone(X)
    return r if r else X.seg_b()


def regs_of(*want):
    """A check of registers, each `(reg, f(X))`."""
    def more(X):
        return X.regs([(r, g(X)) for r, g in want])
    return more


def nz(r):
    def more(X):
        return None if X.x[r] else 'x%d != 0' % r
    return more


def both(*ms):
    def more(X):
        return first(*[m(X) for m in ms])
    return more


def x12_8_16(X):
    return None if X.x[12] in (8, 16) else 'x12 in {8, 16}'


A128 = lambda X: X.at(0x128)   # noqa: E731
A130 = lambda X: X.at(0x130)   # noqa: E731

CUTS = {
    'vk-109': (MOD, pc(109), cut_109),
    'vk-149': (MOD, pc(149), cut_149),
    'vk-252': (MOD, pc(252), cut_252),
    'vk-294': (MOD, pc(294), cut_294),
    'vk-336': (MOD, pc(336), cut_336),
    'vk-488': (MOD, pc(488), cut_488),
    'vk-564': (MOD, pc(564), cut_564),
    'vk-541': (MOD, pc(541), cut_541),
    'vk-682': (MOD, pc(682), cut_682),
    'vk-823': (MOD, pc(823), cut_823),
    'vk-892': (MOD, pc(892), cut_892),
    'vk-1094': (MOD, pc(1094), cut_1094),
    'vk-1174': (MOD, pc(1174), cut_1174),
    'vk-1096': (MOD, pc(1096), cut_1096),
    'vk-e627': (MOD, pc(627), err_cut(627, b627, regs_of((10, lambda X: M64)))),
    'vk-e637': (MOD, pc(637), err_cut(637, b637)),
    'vk-e670': (MOD, pc(670), err_cut(670, b670, regs_of((26, A128), (8, A130)))),
    'vk-e917': (MOD, pc(917), err_cut(917, b670, regs_of((10, lambda X: M64), (26, A128), (9, A130)))),
    'vk-e925': (MOD, pc(925), err_cut(925, b925, regs_of((26, A128), (9, A130)))),
    'vk-e929': (MOD, pc(929), err_cut(929, b925, both(regs_of((26, A128), (9, A130)), x12_8_16))),
    'vk-e902': (MOD, pc(902), err_cut(902, b902, both(regs_of((20, A128), (9, A130), (25, lambda X: X.e[10])),
                                                      x12_8_16, regs_of((26, lambda X: HOLESA))))),
    'vk-e1034': (MOD, pc(1034), err_cut(1034, b1034, regs_of((26, lambda X: M64), (20, A128), (9, A130)))),
    'vk-e1042': (MOD, pc(1042), err_cut(1042, b1042, regs_of((20, A128), (9, A130)))),
    'vk-e1051': (MOD, pc(1051), err_cut(1051, b1051, regs_of((10, lambda X: M64), (20, A128), (9, A130)))),
    'vk-e948': (MOD, pc(948), err_cut(948, b948, both(regs_of((26, A128)), nz(26), regs_of((9, A130))))),
    'vk-e957': (MOD, pc(957), err_cut(957, b957)),
    'vk-e1015': (MOD, pc(1015), err_cut(1015, b1015, both(nz(13), regs_of((9, lambda X: HOLESA))))),
    'vk-e1023': (MOD, pc(1023), err_cut(1023, b1023, regs_of((9, lambda X: HOLESA)))),
}


def vk_s(k, ls):
    """`vkS k ls`: the first `k` charges of `charges` (`Cut.lean`)."""
    m3, m4 = max(ls - 3, 0), max(ls - 4, 0)
    ch = ([k3.alloc_p(16), k3.alloc_p(16 * m3), align_size(80), k3.ek_p(5), align_size(16 * 1600), k3.ek_p(1),
           k3.ek_p(4)] + [k3.vl_p(ls, m3)] * 12 +
          [k3.open_p(), k3.alloc_p(16 * (ls + 6)), k3.sumcheck_p(3, 4), k3.open_p(), k3.collect_p(64),
           k3.mle_p(16, 4), k3.alloc_p(16 * (4 + m4 + 6))])
    assert sum(ch) == k3.vk_p(ls) or 'k3-p-low' in MUT
    return sum(ch[:k])


