# The cut predicates of `read_ood` (`Rv64mcFaithful/ProofF/Whir/ReadOod/Cuts.lean`), wave W2. Each `ro-*` cut checks,
# at every visit of its label in a `ReadOodC` call whose `Pre` holds, every conjunct of its Lean cut in the Lean's
# order, and names the first that fails:
#   `R0At`  the registers and memory the entry's (by construction at label 0), `TranscSlotPre` (`ReadOodC`'s `Pre`,
#           `whir2.ReadOodC.pre`), the top at most `tau`; it records the Model's run from the entry: the transcript
#           after the grind (`t2.grind_ref` at 15 bits), then one `t2.sample` per R1 visit
#   `Fr`    sp, the nine saved words at 0x18 .. 0x58, `s8` .. `s11` as at the entry (`FrameW` is capture's continuous
#           frame check; `Static` likewise)
#   `Kp`    x8 = a0, x9 = a2, x18 = a1
#   R1's own: `k < vars` (`k` the R1 visits so far in this call), `|zs| = k`, x21 = x19 + 16 k + 8, x22 = vars - k,
#           x10 = the word at a1 (the sponge's ground tag)
#   R2's own: `|zs| = vars` (the R1 visits numbered `vars`)
#   `Buf`   x20 = a2; `BodyE`: `|zs| <= vars`, x19 + 16 vars < 2^64, `BufH` (for vars > 0 the block at x19 of
#           `alignSize (16 vars)` in use, for vars = 0 none), `EListAtH` (x19 + 16 |zs| < 2^64, sample j's limbs at
#           x19 + 16 j)
#   `Hp`    the function's blocks (in use, allocated in the call) exactly `bP`, none in use at the entry; every entry
#           block still in use with its size; the top at most `tau + readOodP vars`; with `--bound`,
#           `common.bound_cut` from R0's `tau`
#   `Tr`    the transcript at the cut's Model state (`whir2.tr_eq`: proof, offsets, checked, sponge) and its proof
#           where it was
#   `nPending`  the cut's Model state's queue empty (R1 and R2; `Tr` puts it at a1 + 320)
#   `Rest`, `PRest`  by construction: the recorded state is the Model's on the path the run takes
# `MUT` names a deliberate mutation (one per conjunct class): `ro-fr-slot` (x9's save read at 0x40), `ro-s8` (`s8`
# against the entry's `s9`), `ro-kp` (x18 against a0), `ro-cursor` (x21 without the + 8), `ro-left` (x22 one less),
# `ro-tag` (x10 against the ground's first limb), `ro-cap` (x20 against a2 + 1), `ro-elem` (a sample's limbs swapped),
# `ro-hp-delta` (the budget `tau`, no buffer), `ro-tr-k` (the transcript one sample ahead), `ro-r2-len` (R2's
# `|zs| = vars - 1`), `ro-r0-tau` (R0's top at most `tau - 16`), `ro-npend` (the queue's count `1`).
# Standard library only.
import collections
from contracts.common import MUT, bound_cut
from contracts.t2 import read_transcript, grind_ref, sample, Panic, M64
from contracts.whir2 import tr_eq, read_ood_p
from llff import align_size

RO = 'Verifier.ReadOod'
RO_BASE = 0x80008ce8
FRAME = 0x60
ST = {}                          # per call (the frame's id): the record R0 made, None where `Pre` was refused
STOPS = collections.Counter()    # visits per cut, for the fuzzer's tally


def L(n):
    return RO_BASE + 4 * n


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


def _call(f):
    for cc in f.cons or []:
        if cc.con.name == 'ReadOodC':
            return cc
    return None


def fr(cap, f):
    sp, R = cap.x[2], f.regs
    need(sp == (f.sp - FRAME) & M64, 'Fr: sp')
    saved = [(0x58, 1), (0x50, 8), (0x48, 9), (0x40, 18), (0x38, 19), (0x30, 20), (0x28, 21), (0x20, 22), (0x18, 23)]
    for o, r in saved:
        o = 0x40 if 'ro-fr-slot' in MUT and r == 9 else o
        need(cap.peek(sp + o) == R[r], 'Fr: saved x%d at %#x' % (r, o))
    for r in (24, 25, 26, 27):
        want = R[25] if 'ro-s8' in MUT and r == 24 else R[r]
        need(cap.x[r] == want, 'Fr: x%d as at the entry' % r)


def kp(cap, f):
    R = f.regs
    need(cap.x[8] == R[10] and cap.x[9] == R[12], 'Kp: x8 = a0, x9 = a2')
    need(cap.x[18] == (R[10] if 'ro-kp' in MUT else R[11]), 'Kp: x18 = a1')


def buf(cap, f, zs):
    """`Buf`: the capacity, `BodyE`; returns `bP`."""
    R, x = f.regs, cap.x
    v, ptr = R[12], x[19]
    need(x[20] == ((R[12] + 1) & M64 if 'ro-cap' in MUT else R[12]), 'Buf: x20 = vars')
    need(len(zs) <= v, 'BodyE: |zs| <= vars')
    need(ptr + 16 * v < 1 << 64, 'BodyE: ptr + 16 vars < 2^64')
    bp = []
    if v:
        need(cap.live.get(ptr, (None,))[0] == align_size(16 * v), 'BodyE: BufH, the block at x19 not in use')
        bp.append(ptr)
    need(ptr + 16 * len(zs) < 1 << 64, 'EListAtH: bound')
    for j, z in enumerate(zs):
        want = (z[1], z[0]) if 'ro-elem' in MUT else z
        need((cap.peek(ptr + 16 * j), cap.peek(ptr + 16 * j + 8)) == want, 'EListAtH: sample %d' % j)
    return bp


def hp(cap, f, rec, bp):
    own = {a for a, (s, q) in cap.live.items() if q >= f.seq0}
    need(own == set(bp), 'Hp: the function\'s blocks are not bP')
    need(not (own & set(rec['live0'])), 'Hp: a function block was in use at the entry')
    for a, s in rec['live0'].items():
        need(cap.live.get(a, (None,))[0] == s, 'Hp: an entry block no longer in use')
    delta = 0 if 'ro-hp-delta' in MUT else read_ood_p(f.regs[12])
    need(cap.hi <= f.tau + delta, 'Hp: top %d above tau + %d' % (cap.hi - f.tau, delta))
    r = bound_cut(cap, f.tau + delta)
    need(r is None, 'Hp: %s' % r)


def tr(cap, f, rec, t):
    a = f.regs[11]
    r = tr_eq(cap, a, t)
    need(r is None, r or '')
    need(cap.peek(a + 328) == rec['proof'], 'Tr: proofAddr moved')


def npend(rec):
    need(rec['t']['sponge']['n'] == (1 if 'ro-npend' in MUT else 0), "nPending: t'.sponge.nPending = 0")


def _rec(cap):
    f = cap.stack[-1]
    return f, ST.get(id(f))


def cut_r0(cap):
    f = cap.stack[-1]
    c = _call(f)
    if c is None or c.pre_fail is not None:
        ST[id(f)] = None
        return None
    R = f.regs
    need(all(cap.x[k] == R[k] for k in range(32)), 'R0: the registers are the entry\'s')
    need(cap.hi <= f.tau - (16 if 'ro-r0-tau' in MUT else 0), 'R0: top above tau')
    r = bound_cut(cap, f.tau)
    need(r is None, 'R0: %s' % r)
    t = read_transcript(cap, R[11])
    try:
        g = grind_ref(cap, t, 15)
    except Panic:
        g = 'panic'
    ST[id(f)] = dict(live0={a: s for a, (s, q) in cap.live.items()}, proof=cap.peek(R[11] + 328), grind=g, t=t,
                     zs=[], k=0)
    return None


def cut_r1(cap):
    f, rec = _rec(cap)
    if rec is None:
        return None
    need(rec['grind'] == 'ok', 'R1: reached where the grind does not succeed')
    x, R, k = cap.x, f.regs, rec['k']
    v = R[12]
    fr(cap, f)
    kp(cap, f)
    need(k < v, 'R1: k < vars')
    need(len(rec['zs']) == k, 'R1: |zs| = k')
    need(x[21] == (x[19] + 16 * k + (0 if 'ro-cursor' in MUT else 8)) & M64, 'R1: x21 = x19 + 16 k + 8')
    need(x[22] == (v - k - (1 if 'ro-left' in MUT else 0)) & M64, 'R1: x22 = vars - k')
    need(x[10] == cap.peek(R[11] + (8 if 'ro-tag' in MUT else 0)), 'R1: x10 = the ground tag word')
    bp = buf(cap, f, rec['zs'])
    hp(cap, f, rec, bp)
    if 'ro-tr-k' in MUT:
        import copy
        t2 = copy.deepcopy(rec['t'])
        sample(t2['sponge'])
        tr(cap, f, rec, t2)
    else:
        tr(cap, f, rec, rec['t'])
    npend(rec)
    rec['zs'].append(sample(rec['t']['sponge']))
    rec['k'] = k + 1
    return None


def cut_r2(cap):
    f, rec = _rec(cap)
    if rec is None:
        return None
    need(rec['grind'] == 'ok', 'R2: reached where the grind does not succeed')
    R = f.regs
    fr(cap, f)
    kp(cap, f)
    need(len(rec['zs']) == (R[12] - 1 if 'ro-r2-len' in MUT else R[12]), 'R2: |zs| = vars')
    bp = buf(cap, f, rec['zs'])
    hp(cap, f, rec, bp)
    tr(cap, f, rec, rec['t'])
    npend(rec)
    return None


def wrap(name, body):
    def pred(cap):
        STOPS[name] += 1
        try:
            return body(cap)
        except Fail as e:
            return str(e)
    return pred


TABLE = [('ro-r0', 0, cut_r0), ('ro-r1', 72, cut_r1), ('ro-r2', 85, cut_r2)]
CUTS = {name: (RO, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
