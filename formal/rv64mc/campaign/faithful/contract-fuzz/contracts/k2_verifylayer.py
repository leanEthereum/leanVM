# `verify_layer` (`VerifyLayerC`, `ProofF/Keccak/VerifyLayer/Defs.lean`, track K, wave K2) and its cut predicates
# (`VerifyLayer/Cuts.lean`, the cuts of `maps/verify-layer.md`). The contract: the result slot `a0` (88 bytes, on the
# caller's stack), the transcript at `a1` (writable), `log_steps`, `depth`, `step` in `a2` to `a4`, the claim at `a5`
# (`KeccakClaimAtH`, its buffers in blocks in use); on `Ok` a claim whose three buffers are fresh (`bufs`), its `mu`
# the instance weights of the `s` sampled, its `value` `t0 + beta (t1 + beta t2)`, its `weights` the transpose of the
# next weights; `Err` (`-1` in word 0) exactly where a check fails or a callee returns `Err`. Peak and drift: `vl_p`.
# The cut predicates check the registers and frame slots each cut states, and the Model's values so far, computed
# here from the claim and from the callees' results read in memory (the callees are trusted: their contracts).
# `MUT` names a deliberate mutation: `vl-post-value` (the reference's `value` with `t1` and `t2` swapped),
# `vl-cut-proj` (the projected accumulator's reference off by one term).
from contracts.common import Contract, in_window, dst_ok, read_ok, stop_exact, MUT, STACKLIM, STACKTOP
from contracts.k2_pending import vl_fail
from contracts.t2 import collect_p, read_transcript, sponge_eq, next_scalar_ref, grind_ref, sample, Panic
from contracts.t2b import heap_pre, sumcheck_p, sumcheck_ref, next_scalars, poly_eval, grinding_bits, Err
import copy
from contracts.field import e_mul
from contracts.k1_lineartranspose import linear_transpose
from contracts.k1_laneweights import lane_weights
from llff import align_size
import bcmodel

MOD = 'Verifier.Keccak.VerifyLayer'
BASE = 0x8002070c
M64 = (1 << 64) - 1
FRAME = 0x4e0
RMFE_EMBED = [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc, 0x109e7e,
              0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]
RMFE_PROJECT = [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97, 0x6690aec7cd21,
                0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750, 0x0ad0c9f715a1,
                0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]
RC = bcmodel.RC
ONE = (1, 0)
ZERO = (0, 0)
SAVED = [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]   # at 0x4d8 down to 0x478


def pc(label):
    return BASE + 4 * label


def xor(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def esum(xs):
    r = ZERO
    for x in xs:
        r = xor(r, x)
    return r


def emul(a, b):
    return e_mul(a[0], a[1], b[0], b[1])


def segments(depth):
    n = 0
    for s in range(1, 25):
        if (s * depth) & M64 > 24:
            break
        n += 1
    return n


def functional(mu, c):
    return esum(mu[i] for i in range(16) if RMFE_PROJECT[i] >> c & 1)


def projected(mu, product, upto=47):
    return esum(emul(functional(mu, c), product[c]) for c in range(upto))


def rc_sum(weights, constant):
    return esum(weights[z] for z in range(64) if constant >> z & 1)


def iota(segs, nseg, depth, step, weights, upto=None):
    r = ZERO
    for seg in range(nseg if upto is None else upto):
        r = xor(r, emul(segs[seg], rc_sum(weights, RC[depth * (seg + 1) - step - 1])))
    return r


def powers(s):
    p = [ONE]
    for _ in range(1, 24):
        p.append(emul(p[-1], s))
    return p


def instance_weights(s):
    p = powers(s)
    return [esum(p[b] for b in range(24) if e >> b & 1) for e in RMFE_EMBED]


def read_es(e, ptr, n):
    return [(e.peek(ptr + 16 * k), e.peek(ptr + 16 * k + 8)) for k in range(n)]


def read_vec(e, a):
    """A `Vec<E>` header at `a`: `(cap, ptr, elements)`."""
    cap, ptr, ln = e.peek(a), e.peek(a + 8), e.peek(a + 16)
    return cap, ptr, read_es(e, ptr, ln) if ln < 1 << 20 else None


def ns_p(n):
    """`Pending.nsP`: T's `collectP`."""
    return collect_p(n)


def ek_p(n):
    """`Pending.ekP`: `eq_kernel`'s table and, from 9 coordinates on, one `Scaled` table."""
    return align_size(16 * (1 << n)) + (align_size(16 * ((2 * 11) << 6)) if n >= 9 else 0)


def sc_p(count, n):
    """`Pending.scP count n`: T's `sumcheckP`."""
    return sumcheck_p(count, n)


def vl_p(log_steps, npt):
    """`VerifyLayer.vlP`: every allocation of the call and of its callees, `alignSize`-charged."""
    return (ns_p(47) + ek_p(max(0, npt - (log_steps - 4))) + align_size(256) + align_size(24 * npt) + sc_p(3, npt) +
            sc_p(4, 11) + ns_p(3) + ek_p(6) + ek_p(5) + align_size(16 * 1600) + align_size(16 * 1600))


def claim_at(e, a):
    return dict(mu=read_vec(e, a), point=read_vec(e, a + 24), weights=read_vec(e, a + 48),
                value=(e.peek(a + 72), e.peek(a + 80)))


import os as _os
import re as _re

_ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../../..'))


def _link_data():
    """`VlDataAt`'s fifteen regions at the image's link: `(addr, words)` of each `d_c<n>_..` reference of
    `verify_layer`'s link (`Rv64mc/GenF/Link/Verifier/Keccak.lean`)."""
    out, on = [], False
    for line in open(_os.path.join(_ROOT, 'Rv64mc/GenF/Link/Verifier/Keccak.lean')):
        if line.startswith('namespace Rv64mc.GenF.Verifier.Keccak.VerifyLayer'):
            on = True
        elif line.startswith('end Rv64mc.GenF.Verifier.Keccak.VerifyLayer'):
            break
        m = _re.match(r'\s+d_c(\d+)_[0-9a-f]+ := ⟨[^,]+, [^,]+, (0x[0-9a-f]+)#64⟩', line) if on else None
        if m and len(out) < 15:
            out.append((int(m.group(2), 16), int(m.group(1)) // 8))
    return out


DATA = _link_data()


def data_words(e):
    return {a + 8 * k: e.peek(a + 8 * k) for a, n in DATA for k in range(n)}


def stable_at(live, sp, a, n):
    """`StableAt live sp a n` (`HdrAtN live [] sp a n`): 8-aligned, on the caller's stack or inside a block in use."""
    return a % 8 == 0 and ((sp <= a and a + n <= STACKTOP) or any(b <= a and a + n <= b + z for b, (z, _) in
                                                                   live.items()))


def vl_trace(e, tr, point):
    """The Model's transcript at each step of `verifyLayerRust` (`t` at the entry, `t1` after `next_scalars(47)`,
    `t2` after `grind_check` and `sample`, `t3`, `t4` after the two `sumcheck`s, `t5` after `next_scalars(3)`, `tf`
    after the second `grind_check` and `sample`), as far as the run gets, and how it ends: `ok`, `err` (a callee's
    `Err`) or `panic` (`absorb`'s assertion). The checks between the calls do not change the transcript."""
    t = copy.deepcopy(read_transcript(e, tr))
    st = {'t': copy.deepcopy(t)}
    try:
        product = next_scalars(e, t, 47)
        st['t1'] = copy.deepcopy(t)
        if grind_ref(e, t, grinding_bits(46)) == 'err':
            return st, 'err'
        s = sample(t['sponge'])
        st['t2'] = copy.deepcopy(t)
        k, pt, v1 = sumcheck_ref(e, t, poly_eval(product, s), 3, list(point))
        if k != 'ok':
            return st, k
        st['t3'] = copy.deepcopy(t)
        st['point'], st['v1'] = pt, v1
        k, lp, v2 = sumcheck_ref(e, t, v1, 4, [None] * 11)
        if k != 'ok':
            return st, k
        st['t4'] = copy.deepcopy(t)
        st['local'], st['v2'] = lp, v2
        next_scalars(e, t, 3)
        st['t5'] = copy.deepcopy(t)
        if grind_ref(e, t, grinding_bits(2)) == 'err':
            return st, 'err'
        sample(t['sponge'])
        st['tf'] = copy.deepcopy(t)
    except Panic:
        return st, 'panic'
    except Err:
        return st, 'err'
    return st, 'ok'


def _call(cap):
    """The current `verify_layer` frame and its contract call's snapshot, or `(f, None)`."""
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'VerifyLayerC' and cc.data is not None:
            return f, cc.data
    return f, None


def ns_d(n):
    return collect_p(n)


def ek_d(n):
    return align_size(16 * (1 << n))


def spent_of(d, n):
    """The `spent` charges of the cuts' `Base` (`Cuts.lean`), cumulative, step `n` of: `nsD 47`, `ekD (npt - pb)`,
    `alignSize 256`, `alignSize (24 npt)`, `scD npt`, then `spentL`'s `scD 11 + nsD 3 + ekD 6 + ekD 5`, then
    `nwP 0 1600 + ltP`."""
    npt, pb = d['npoint'], d['log_steps'] - 4
    parts = [ns_d(47), ek_d(max(0, npt - pb)), align_size(256), align_size(24 * npt), align_size(16 * npt),
             align_size(16 * 11) + ns_d(3) + ek_d(6) + ek_d(5), 2 * align_size(16 * 1600)]
    return sum(parts[:n])


def base_ok(cap, f, d, n, cut, extra=0):
    """`Base`'s heap and static parts (`sp`, the saved slots and the proof reference are `common`'s; `FrameW` is
    capture's continuous frame check of the call in flight): the entry's blocks all in use with their sizes and
    words, every other block in use the call's own, ending at most `spent` above `τ`, the top too; the static data's
    words as at the entry; `M.code` unchanged (the emulator faults on a store into code)."""
    spent = spent_of(d, n) + extra
    live, live0, tau = cap.live, d['live0'], d['tau']
    for b, (z, _) in live0.items():
        if b not in live or live[b][0] != z:
            return 'Heap: an entry block was freed or changed'
    for b, (z, q) in live.items():
        if b in live0:
            continue
        if b + z > tau + spent:
            return 'Heap: a block of the call ends above tau + spent (%d)' % n
    if cap.hi > tau + spent:
        return 'Heap: the top above tau + spent (%d)' % n
    if cut not in d['seen']:
        d['seen'].add(cut)
        for b, (z, _) in live0.items():
            h = hash(cap.get_bytes(b, z))
            if d['hash0'].setdefault(b, h) != h:
                return 'Heap: a word of an entry block changed'
    if data_words(cap) != d['data0']:
        return 'Static: a data word changed'
    return None


def tr_ok(cap, f, d, stage):
    """`Tr`: the transcript at the Model's state `stage` (sponge, stream and opening offsets, `checked`, the proof
    reference)."""
    want = d['states'].get(stage)
    if want is None:
        return 'Tr: the Model does not reach %s' % stage
    got = read_transcript(cap, f.regs[11])
    for k in ('proof', 'off', 'opening', 'checked'):
        if got[k] != want[k]:
            return 'Tr: %s %r, want %r at %s' % (k, got[k], want[k], stage)
    return None if sponge_eq(cap, f.regs[11], want['sponge']) else 'Tr: sponge differs at %s' % stage


# The cuts' `Base` charge (step of `spent_of`) and `Tr` stage, by label (`Cuts.lean`); `None`: no `Tr`.
SHAPE = {74: (1, 't1'), 300: (1, 't1'), 421: (2, 't1'), 449: (2, 't1'), 361: (2, 't1'), 459: (2, 't1'),
         465: (2, 't1'), 1193: (2, 't1'), 549: (2, 't1'), 627: (2, 't2'), 684: (2, 't2'), 764: (3, 't2'),
         857: (3, 't2'), 1093: (3, 't2'), 1185: (3, 't2'), 1249: (4, 't2'), 1257: (4, 't2'),
         1351: (6, 't5'), 1589: (6, 't5'), 1444: (6, None), 1658: (7, 'tf')}


def checked_parts(label, pred):
    """A cut's predicate with `Base`'s and `Tr`'s parts (`base_ok`, `tr_ok`) at its charge and stage."""
    n, stage = SHAPE[label]

    def full(cap):
        r = pred(cap)
        if r:
            return r
        f, d = _call(cap)
        if d is None:
            return None
        return first(base_ok(cap, f, d, n, label), tr_ok(cap, f, d, stage) if stage else None)
    return full


class VerifyLayerC(Contract):
    name = 'VerifyLayerC'
    modules = (MOD,)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        x, sp, e = c.regs, c.sp, c.emu
        a0, tr, log_steps, depth, step, ca = x[10], x[11], x[12], x[13], x[14], x[15]
        if not (a0 % 8 == 0 and sp <= a0 and a0 + 88 <= STACKTOP):
            return 'slot'
        if not (tr % 8 == 0 and sp <= tr and tr + 360 <= STACKTOP):
            return 'transcript not on the caller\'s stack (C3)'
        f = heap_pre(c, tr, a0, 88)
        if f:
            return 'TranscSlotPre: ' + f
        if not (ca % 8 == 0 and read_ok(sp, ca, 88)) or (ca < a0 + 88 and a0 < ca + 88):
            return 'claim header'
        if not (depth <= 24 and step < depth and 4 <= log_steps):
            return 'shape: log_steps %d depth %d step %d' % (log_steps, depth, step)
        mu_len, pt_len, w_len = e.peek(ca + 16), e.peek(ca + 40), e.peek(ca + 64)
        w_want = 1601 if 'vl-pre-weights' in MUT else 1600
        if mu_len != 16 or w_len != w_want or not log_steps <= pt_len + 4 or pt_len >= 1 << 59:
            return 'claim lengths mu %d point %d weights %d' % (mu_len, pt_len, w_len)
        if pt_len - (log_steps - 4) >= 59:
            return 'point tail (M2)'
        if not stable_at(c.cap.live, sp, ca, 88):
            return 'claim header not StableAt'
        live = c.cap.live
        for off, n in ((0, mu_len), (24, pt_len), (48, w_len)):
            cap, ptr = e.peek(ca + off), e.peek(ca + off + 8)
            if cap < n or ptr % 8:
                return 'claim vec %d' % off
            if cap and (ptr not in live or live[ptr][0] != align_size(16 * cap)):
                return 'claim buffer %d is not a block in use of its size' % off
            if cap and not (ptr + align_size(16 * cap) <= tr or tr + 360 <= ptr):
                return 'claim buffer %d meets the transcript' % off
        return None

    def snap(self, c):
        x, e = c.regs, c.emu
        cl = claim_at(e, x[15])
        pt = cl['point'][2] or []
        states, outcome = vl_trace(e, x[11], pt)
        return dict(claim=cl, log_steps=x[12], depth=x[13], step=x[14], checked=e.rb(x[11] + 352) & 1,
                    npoint=e.peek(x[15] + 40), proof0=e.peek(x[11] + 328), fail=vl_fail(c, x[11], pt),
                    live0=dict(c.cap.live), seq0=c.cap.seq, tau=c.tau, data0=data_words(e), states=states,
                    outcome=outcome, seen=set(), hash0={})

    def P(self, c):
        return vl_p(c.regs[12], c.emu.peek(c.regs[15] + 40))

    def D(self, c):
        return self.P(c)

    def out(self, c, a):
        a0, tr = c.regs[10], c.regs[11]
        return a0 <= a < a0 + 88 or tr <= a < tr + 360

    def bufs(self, c, r):
        e, a0 = c.emu, c.regs[10]
        if e.peek(a0) == M64:
            return []
        out = []
        for off in (0, 24, 48):
            cap, ptr = e.peek(a0 + off), e.peek(a0 + off + 8)
            if cap:
                out.append((ptr, align_size(16 * cap)))
        return out

    def stop(self, c, x, mem):
        d = c.data or {}
        return stop_exact(c, x, self.P(c), bool(d.get('fail')) and 'vl-stop-nofail' not in MUT)

    def post(self, c, r):
        d, e, a0 = c.data, c.emu, c.regs[10]
        if d is None:
            return 'no snapshot'
        k = d.get('k', {})
        ok = e.peek(a0) != M64
        cl = d['claim']
        # which checks failed, from the cuts' records
        fails = []
        if 'product' in k and d['checked']:
            mu, val = cl['mu'][2], cl['value']
            want = xor(projected(mu, k['product']), emul(k['iota'], esum(mu))) if 'iota' in k else None
            if want is not None and want != val:
                fails.append('KeccakProduct')
        if k.get('callee_err'):
            fails.append(k['callee_err'])
        if 'at_local' in k and d['checked']:
            kappa = esum(k['mu'])
            t = k['t']
            lhs = emul(k['at_local'], xor(emul(kappa, t[0]), emul(xor(kappa, t[1]), t[2])))
            if lhs != k['value2']:
                fails.append('KeccakLayer')
        if ok and fails:
            return 'Ok where %s' % fails
        if not ok:
            if not fails and 'product' in k:
                return 'Err where no check failed and no callee failed (%s)' % sorted(k)
            return None
        res = claim_at(e, a0)
        if 's' not in k or 'beta' not in k or 't' not in k:
            return 'Ok without the cuts\' records %s' % sorted(k)
        if res['mu'][2] != instance_weights(k['s']):
            return 'mu is not the instance weights of s'
        t, beta = k['t'], k['beta']
        if 'vl-post-value' in MUT:
            t = [t[0], t[2], t[1]]
        if res['value'] != xor(t[0], emul(beta, xor(t[1], emul(beta, t[2])))):
            return 'value differs'
        nw = [emul(lw, ez) for lw, ez in
              ((lane_weights(k['eq_lane'], beta)[j // 64], k['eq_z'][j % 64]) for j in range(1600))]
        if res['weights'][2] != linear_transpose(nw):
            return 'weights differ'
        if res['point'][2] != k['point']:
            return 'point is not the first sumcheck\'s'
        if res['mu'][0] != 16 or len(res['point'][2]) != d['npoint']:
            return 'lengths'
        if any(p % 8 for p, _ in self.bufs(c, r)):
            return 'a result buffer is not 8-aligned'
        if e.peek(c.regs[11] + 328) != d['proof0']:
            return 'the transcript\'s proof reference moved'
        live, sp = c.cap.live, c.sp
        for a, n in ((c.regs[11], 360), (d['proof0'], 48)):
            if not (a % 8 == 0 and ((sp <= a and a + n <= STACKTOP) or
                                    any(b <= a and a + n <= b + z for b, (z, _) in live.items()))):
                return 'TrHomeH after the call'
        return None

    def site(self, c):
        return 'slot %s; transcript %s; claim %s; depth %d step %d' % (
            c.region(c.regs[10], 88), c.region(c.regs[11], 360), c.region(c.regs[15], 88), c.regs[13], c.regs[14])


# ---- the cut predicates ----

def _frame(cap):
    """The current `verify_layer` frame and its contract call's records (`k`), or None if not checked."""
    f = cap.stack[-1]

    cons = f.cons or []
    rec = None
    for cc in cons:
        if cc.con.name == 'VerifyLayerC' and cc.data is not None:
            rec = cc.data.setdefault('k', {})
    return f, rec


def common(cap, f):
    """Every cut: `sp` the entry's minus the frame, the callee-saved registers' slots."""
    x = cap.x
    if x[2] != f.sp - FRAME:
        return 'sp'
    for k, r in enumerate(SAVED):
        if cap.peek(x[2] + 0x4d8 - 8 * k) != f.regs[r]:
            return 'saved x%d' % r
    for cc in f.cons or []:
        if cc.con.name == 'VerifyLayerC' and cc.data is not None:
            if cap.peek(f.regs[11] + 328) != cc.data['proof0']:
                return 'the transcript\'s proof reference moved'
    return None


def slots(cap, want):
    sp = cap.x[2]
    for off, v in want.items():
        if cap.peek(sp + off) != v & M64:
            return 'slot %x: %x, want %x' % (off, cap.peek(sp + off), v & M64)
    return None


def regs(cap, want):
    for r, v in want.items():
        if cap.x[r] != v & M64:
            return 'x%d: %x, want %x' % (r, cap.x[r], v & M64)
    return None


def first(*rs):
    for r in rs:
        if r is not None:
            return r
    return None


def mu_of(cap, f):
    ca = f.regs[15]
    return read_es(cap, cap.peek(ca + 8), 16)


def cut_proj_head(cap):
    """Label 74, the projected loop's head at `c = x20 < 47`: the masks' slots, `mu`'s pointer and length, the
    product's cursor, and `(x8, x24)` the limbs of the first `c` terms of `projectedRust`."""
    f, k = _frame(cap)
    x = cap.x
    c = x[20]
    r = first(common(cap, f), slots(cap, {0x40: f.regs[11], 0x48: f.regs[10], 0x60: f.regs[15],
                                         0x1f8: f.regs[14], 0x200: f.regs[12], 0x208: f.regs[13]}))
    if r:
        return r
    if not c < 47:
        return 'c %d' % c
    ca = f.regs[15]
    if x[21] != cap.peek(ca + 8) or x[16] != 16 or cap.peek(x[2] + 0x258) != 16:
        return 'mu ptr or len'
    if cap.rb(f.regs[11] + 352) & 1 != 1:
        return 'not checked'
    r = masks_ok(cap)
    if r:
        return r
    prod_ptr, prod_len = cap.peek(x[2] + 0x58), cap.peek(x[2] + 0x238)
    if prod_len != 47 or x[17] != prod_ptr + 16 * c + 8:
        return 'product'
    product = read_es(cap, prod_ptr, 47)
    want = projected(mu_of(cap, f), product, c + (1 if 'vl-cut-proj' in MUT and c else 0))
    if (x[8], x[24]) != want:
        return 'projected prefix at c %d' % c
    if k is not None:
        k['product'] = product
    return None


MASK_SLOTS = [(0x210, 13), (0x218, 9), (0x220, 8), (0x228, 7), (0x230, 6), (0x240, 5), (0x248, 4), (0x250, 3)]


def masks_ok(cap):
    sp = cap.x[2]
    for off, ix in MASK_SLOTS or []:
        if cap.peek(sp + off) != RMFE_PROJECT[ix]:
            return 'mask slot %x' % off
    return None


def diamond(i):
    """Label of diamond `i`'s join (`i = 0` the first, after the `c = 0` split): `x10 = 1 << c` (or `<< 17 i`-shifted
    for the sign tests) and `(x25, x26)` the xor of `mu[i']` over the first masks with bit `c` set."""
    def pred(cap):
        f, _ = _frame(cap)
        x = cap.x
        c = x[20]
        r = common(cap, f)
        if r:
            return r
        mu = mu_of(cap, f)
        # the masks tested before this join: `mu[0]` (only at `c = 0`), `mu[1]` (every `c < 47`), `mu[2]` at the
        # first join, one more per join
        upto = i + 3
        want = esum(mu[j] for j in range(upto) if RMFE_PROJECT[j] >> c & 1)
        if (x[25], x[26]) != want:
            return 'diamond %d at c %d: partial functional' % (i, c)
        if i < 13 and x[10] != (1 << c) & M64:
            return 'x10 at join %d' % i
        return masks_ok(cap)
    return pred


JOINS = [101, 111, 121, 131, 141, 151, 161, 171, 182, 193, 204, 214, 225, 234]


def cut_proj_done(cap):
    """Label 300: the projected value `(x8, x24)` over all 47 terms."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    product = read_es(cap, cap.peek(x[2] + 0x58), 47)
    want = projected(mu_of(cap, f), product)
    if (x[8], x[24]) != want:
        return 'projected'
    if k is not None:
        k['projected'] = want
    return first(mu_ptr_ok(cap, f), None if cap.peek(x[2] + 0x258) == 16 else '0x258')


def cut_iota_head(cap):
    """Label 421, the `iota` segment loop's head after `seg = x25` segments: `(x24, x20)` the limbs of `iotaRust`'s
    fold over them, the segments' cursor `x16`, the end `0x230`, the count left `0x248`, `depth` in `x15`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    depth, step = f.regs[13], f.regs[14]
    seg = x[25]
    segp = cap.peek(x[2] + 0x210)
    if x[15] != depth or x[16] != segp + 16 * seg:
        return 'depth or cursor'
    ca = f.regs[15]
    wts = read_es(cap, cap.peek(ca + 56), 64)
    npt, pb = cap.peek(ca + 40), f.regs[12] - 4
    segs = read_es(cap, segp, min(1 << (npt - pb), 64))
    nseg = min(segments(depth), 1 << (npt - pb))
    if not (seg <= nseg and seg < segments(depth)):
        return 'seg %d past %d or the segments' % (seg, nseg)
    want = iota(segs, segments(depth), depth, step, wts, seg)
    if (x[24], x[20]) != want:
        return 'iota prefix at seg %d' % seg
    if x[14] != segments(depth) - seg or x[26] != 64 or x[23] != cap.peek(ca + 64):
        return 'x14, x26 or x23'
    r = first(io_ok(cap, f, segp, npt, pb), mu_ptr_ok(cap, f))
    if r:
        return r
    if k is not None:
        k['segs'] = segs
    return None


def io_ok(cap, f, segp, npt, pb):
    """`Io`'s slots: `!step`, the round constants' table, `weights.ptr + 8`, the segments' end, the projected value's
    limbs."""
    sp, ca = cap.x[2], f.regs[15]
    if cap.peek(sp + 0x258) != 16:
        return '0x258'
    if segp not in cap.live or cap.live[segp][0] != align_size(16 * cap.peek(sp + 0x2b0)):
        return 'the segments\' capacity at 0x2b0'
    if cap.peek(sp + 0x228) != (~f.regs[14]) & M64:
        return '!step'
    if cap.peek(sp + 0x220) != (cap.peek(ca + 56) + 8) & M64:
        return 'weights + 8'
    if cap.peek(sp + 0x230) != segp + 16 * (1 << (npt - pb)):
        return 'segments end'
    t = cap.peek(sp + 0x218)
    if t % 8 or not in_window(t, 192) or t + 184 >= STACKLIM or \
            [cap.peek(t + 8 * k) for k in range(24)] != RC[:24]:
        return 'round constants table'
    product = read_es(cap, cap.peek(sp + 0x58), 47)
    pr = projected(mu_of(cap, f), product)
    if (cap.peek(sp + 0x1f0), cap.peek(sp + 0x200)) != pr:
        return 'projected spilled'
    return None


def cut_iota_acc(cap):
    """Label 361, past the bit loop of segment `seg = x25 - 1`: `(x27, x8)` the whole selected sum, the weight in
    `(x9, x19)`."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    seg = x[25] - 1
    ca = f.regs[15]
    depth, step = f.regs[13], f.regs[14]
    wts = read_es(cap, cap.peek(ca + 56), 64)
    if (x[27], x[8]) != rc_sum(wts, RC[depth * (seg + 1) - step - 1]):
        return 'selected sum'
    segs = read_es(cap, cap.peek(x[2] + 0x210), seg + 1)
    if (x[9], x[19]) != segs[seg] or x[26] != 64:
        return 'weight'
    return mu_ptr_ok(cap, f)


def cut_iota_done(cap):
    """Label 459: `(x24, x20)` the whole `iota`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    depth, step = f.regs[13], f.regs[14]
    ca = f.regs[15]
    wts = read_es(cap, cap.peek(ca + 56), 64)
    npt, pb = cap.peek(ca + 40), f.regs[12] - 4
    segs = read_es(cap, cap.peek(x[2] + 0x210), min(1 << (npt - pb), 64))
    want = iota(segs, segments(depth), depth, step, wts)
    if (x[24], x[20]) != want:
        return 'iota'
    if k is not None:
        k['iota'] = want
    return None


def cut_bit_head(cap):
    """Label 449, the bit loop's head at `z = x10 < 64`: the round constant `x11`, the weights' cursor `x12`,
    `(x27, x8)` the xor of the first `z` weights selected by the constant's bits."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    z = x[10]
    ca = f.regs[15]
    wp = cap.peek(ca + 56)
    if not z < 64 or x[12] != wp + 8 + 16 * z or x[23] != cap.peek(ca + 64):
        return 'z or cursor'
    seg = x[25] - 1
    depth, step = f.regs[13], f.regs[14]
    const = RC[depth * (seg + 1) - step - 1]
    if x[11] != const:
        return 'round constant'
    segp = cap.peek(x[2] + 0x210)
    segs = read_es(cap, segp, seg + 1)
    if x[25] != seg + 1 or (x[9], x[19]) != segs[seg] or cap.peek(x[2] + 0x248) != segments(depth) - (seg + 1):
        return 'segment registers'
    wts = read_es(cap, wp, 64)
    npt, pb = cap.peek(ca + 40), f.regs[12] - 4
    allsegs = read_es(cap, segp, min(1 << (npt - pb), 64))
    if (cap.peek(x[2] + 0x250), cap.peek(x[2] + 0x260)) != iota(allsegs, segments(depth), depth, step, wts, seg):
        return 'iota prefix spilled'
    want = esum(wts[j] for j in range(z) if const >> j & 1)
    if (x[27], x[8]) != want:
        return 'bit loop prefix at z %d' % z
    return mu_ptr_ok(cap, f)


def cut_mu_sum_head(cap):
    """Label 465, `E::sum(mu)`'s head: the cursor `x21 = mu + 16 k + 8`, the end `x10`, `(x22, x19)` the xor of the
    first `k`."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    mup = cap.peek(f.regs[15] + 8)
    k = (x[21] - mup - 8) // 16
    if x[10] != mup + 8 + 256 or not 0 <= k < 16 or x[21] != mup + 8 + 16 * k:
        return 'cursor'
    if (x[22], x[19]) != esum(mu_of(cap, f)[:k]):
        return 'mu sum prefix at %d' % k
    return None


def cut_powers_done(cap):
    """Label 684: the 24 powers of `s` (`x25`, `x26`) at `sp + 0x2b0`."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    if read_es(cap, x[2] + 0x2b0, 24) != powers((x[25], x[26])):
        return 'powers'
    return None


def cut_fill_head(cap):
    """Label 1249, the `equalities` fill's head: `x10` the next entry's end minus 0x10 within the buffer `x15`,
    `x22` the point's cursor; the entries so far `Some(point[k])`."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    ca = f.regs[15]
    pp = cap.peek(ca + 32)
    k = (x[22] - pp - 8) // 16
    if x[22] != pp + 8 + 16 * k or x[10] != x[15] + 16 + 24 * k:
        return 'cursors'
    pt = read_es(cap, pp, k)
    for j in range(k):
        b = x[15] + 24 * j
        if cap.peek(b) != 1 or (cap.peek(b + 8), cap.peek(b + 16)) != pt[j]:
            return 'entry %d' % j
    if x[11] != 1 or x[24] != cap.peek(ca + 40) or cap.peek(x[2] + 0x238) != cap.peek(ca + 40):
        return 'x11, x24 or 0x238'
    return kappa_ok(cap, KSLOTS, KREGS1249)


def cut_fill_done(cap):
    """Label 1257: `x24` the point's length, the kappa tables."""
    f, _ = _frame(cap)
    r = common(cap, f)
    if r:
        return r
    if cap.x[24] != cap.peek(f.regs[15] + 40):
        return 'x24'
    return kappa_ok(cap, KSLOTS, KREGS1249)


def buf_ok(cap, ptr, nbytes):
    """`BufH ptr n b`: no block for `n = 0`, else the block in use at `ptr` of `alignSize n` bytes."""
    if nbytes == 0:
        return True
    b = cap.live.get(ptr)
    return b is not None and b[0] == align_size(nbytes)


def ebuf_ok(cap, ptr, cp, xs):
    """`EBuf M ptr cap xs b`: the buffer, `|xs| <= cap`, `xs`'s limbs from `ptr`."""
    return buf_ok(cap, ptr, 16 * cp) and len(xs) <= cp and read_es(cap, ptr, len(xs)) == xs


def check1_ok(d):
    """`PC`: the product's check passed, or the transcript is unchecked (`whenChecked`)."""
    k = d.get('k', {})
    if not d['checked']:
        return True
    if 'product' not in k or 'iota' not in k:
        return False
    mu, val = d['claim']['mu'][2], d['claim']['value']
    return xor(projected(mu, k['product']), emul(k['iota'], esum(mu))) == val


def cut_grind(cap):
    """Label 549, `grind_check(3)`'s call, on the checked and the unchecked path (C9: no slot written only on the
    checked path): `x9` the transcript, `x8` the result slot, the product's buffer at `(x22, x18)` with its 47
    scalars, `x20 = 47`, `depth` at `0x208`, the claim at `0x60`, the product's check passed or skipped (`PC`)."""
    f, d = _call(cap)
    x = cap.x
    r = first(common(cap, f), regs(cap, {9: f.regs[11], 8: f.regs[10], 20: 47}),
              slots(cap, {0x208: f.regs[13], 0x60: f.regs[15]}))
    if r or d is None:
        return r
    want = d['states'].get('t1')
    if want is None:
        return 'the Model fails before label 549'
    if not buf_ok(cap, x[22], 16 * x[18]) or x[18] < 47:
        return 'Prod: the product\'s buffer'
    return None if check1_ok(d) else 'PC: the product\'s check failed or was not recorded'



def cut_powers_head(cap):
    """Label 627, the powers loop's head at `b = (x23 - (sp + 0x2c0)) / 16 + 1`: `s` in `(x25, x26)`, the first `b`
    powers at `sp + 0x2b0`, the rest one, the end `x24 = sp + 0x430`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    sp = x[2]
    if x[24] != sp + 0x430 or not sp + 0x2c0 <= x[23] < sp + 0x430 or (x[23] - sp - 0x2c0) % 16:
        return 'cursor'
    b = (x[23] - sp - 0x2c0) // 16 + 1
    s = (x[25], x[26])
    p = powers(s)
    got = read_es(cap, sp + 0x2b0, 24)
    if got[:b] != p[:b] or any(v != ONE for v in got[b:]):
        return 'powers prefix at b %d' % b
    if x[21] != x[25] ^ x[26]:
        return 'x21'
    if k is not None:
        k['s'] = s
    return None


COPIES764 = [(24, 23, 1), (32, 23, 0), (376, 22, 1), (384, 22, 0), (392, 14, 1), (400, 14, 0), (408, 10, 1), (416, 10,
    0), (424, 8, 1), (432, 8, 0), (440, 3, 1), (448, 3, 0), (472, 15, 1), (480, 11, 1), (488, 15, 0), (496, 9, 1),
    (504, 11, 0), (512, 9, 0), (536, 2, 1), (544, 1, 1), (552, 2, 0), (560, 1, 0)]
COPIES857 = [(24, 23, 1), (32, 23, 0), (376, 22, 1), (384, 22, 0), (392, 14, 1), (400, 14, 0), (408, 10, 1), (416, 10,
    0), (424, 8, 1), (432, 8, 0), (440, 3, 1), (448, 3, 0), (472, 15, 1), (480, 11, 1), (488, 15, 0), (496, 9, 1),
    (504, 11, 0), (512, 9, 0), (536, 2, 1), (544, 1, 1), (552, 2, 0), (560, 1, 0), (216, 21, 1), (224, 21, 0), (232,
    20, 1), (240, 20, 0), (248, 19, 1), (256, 19, 0), (264, 18, 1), (272, 18, 0), (280, 17, 1), (288, 17, 0), (296,
    13, 1), (304, 13, 0), (312, 12, 1), (320, 12, 0), (328, 7, 1), (336, 7, 0), (344, 6, 1), (352, 6, 0), (360, 5, 1),
    (368, 5, 0), (456, 4, 1), (464, 4, 0), (520, 16, 1), (528, 16, 0)]
CONSTS = [(208, 54717), (200, 52125), (192, 49197), (184, 42677), (176, 39237), (168, 20685), (160, 15624), (152,
    12311), (144, 58498), (136, 7467), (128, 25753), (120, 32773), (112, 36448), (104, 28094)]


def copies_ok(cap, s, tbl):
    p = powers(s)
    sp = cap.x[2]
    for off, b, hi in tbl:
        if cap.peek(sp + off) != p[b][1 if hi else 0]:
            return 'copy of power %d at %x' % (b, off)
    return None


def consts_ok(cap):
    sp = cap.x[2]
    for off, v in CONSTS:
        if cap.peek(sp + off) != v:
            return 'constant at %x' % off
    return None


def cut_w2(cap):
    """Label 764: `mu`'s buffer in `x20`, the first weight in `(x11, x10)`, the powers' copies of `COPIES764`."""
    f, _ = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    sp = x[2]
    s = (cap.peek(sp + 0x30), cap.peek(sp + 0x28))
    if (x[11], x[10]) != instance_weights(s)[0]:
        return 'first weight'
    if x[20] not in cap.live or cap.live[x[20]][0] != 256:
        return 'mu buffer'
    return copies_ok(cap, s, COPIES764)


def cut_mu_head(cap):
    """Label 857, the instance weights' loop at `i = x1` (1 to 15): `mu`'s buffer (`0x38`) holds the first `i`
    instance weights of `s` (`0x30`, `0x28`), `x20 = mu + 16 i + 8`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    sp = x[2]
    i = x[1]
    mup = cap.peek(sp + 0x38)
    if not 1 <= i < 15 or x[20] != mup + 16 * i + 8:
        return 'i or cursor'
    s = (cap.peek(sp + 0x30), cap.peek(sp + 0x28))
    if read_es(cap, mup, i) != instance_weights(s)[:i]:
        return 'instance weights prefix at %d' % i
    return first(copies_ok(cap, s, COPIES857), consts_ok(cap))


KSLOTS1185 = [(408, 1, True), (416, 2, True), (424, 0, False), (432, 0, True), (440, 7, False), (448, 5, False), (456,
    6, False), (464, 7, True), (472, 5, True), (480, 6, True), (488, 9, False), (496, 9, True), (504, 4, False), (512,
    11, False), (536, 4, True), (544, 10, False), (552, 11, True), (560, 8, False), (576, 13, False), (584, 10, True),
    (592, 8, True), (600, 12, False), (608, 13, True)]
KSLOTS = [(392, 14, True), (400, 12, True), (408, 1, True), (416, 2, True), (424, 0, False), (432, 0, True), (440, 7,
    False), (448, 5, False), (456, 6, False), (464, 7, True), (472, 5, True), (480, 6, True), (488, 9, False), (496,
    9, True), (504, 4, False), (512, 11, False), (520, 14, False), (536, 4, True), (544, 10, False), (552, 11, True),
    (560, 8, False), (576, 13, False), (584, 10, True), (592, 8, True), (600, 12, False), (608, 13, True)]
KREGS1185 = [(8, 14, False), (9, 2, False), (18, 1, False), (19, 3, False), (20, 14, True), (21, 15, False), (22, 12,
    True), (26, 3, True), (27, 15, True)]
KREGS1249 = [(9, 2, False), (18, 1, False), (19, 3, False), (20, 14, True), (21, 15, False), (26, 3, True), (27, 15,
    True)]
KREGS = [(9, 2, False), (18, 1, False), (19, 3, False), (21, 15, False), (26, 3, True), (27, 15, True)]


def point_cap_ok(cap):
    """`x23` the point's capacity: its buffer (`0x170`) is a block in use of `alignSize (16 x23)` bytes."""
    pp = cap.peek(cap.x[2] + 0x170)
    if pp not in cap.live or cap.live[pp][0] != align_size(16 * cap.x[23]):
        return 'x23 is not the point\'s capacity'
    return None


def mu_ptr_ok(cap, f):
    return None if cap.x[21] == cap.peek(f.regs[15] + 8) else 'x21 is not mu\'s pointer'


def kappa_ok(cap, slots_tbl, regs_tbl):
    """`KSl`, `KRg`: the instance weights' limbs where `kappaSlots*`, `kappaRegs*` say."""
    sp = cap.x[2]
    s = (cap.peek(sp + 0x30), cap.peek(sp + 0x28))
    w = instance_weights(s)
    for off, i, hi in slots_tbl:
        if cap.peek(sp + off) != w[i][1 if hi else 0]:
            return 'kappa slot %x' % off
    for r, i, hi in regs_tbl:
        if cap.x[r] != w[i][1 if hi else 0]:
            return 'kappa register x%d' % r
    return None


def cut_mu_done(cap):
    """Label 1185, after `poly_eval`: `mu`'s 16 weights written, `(x10, x11)` the value `poly_eval(product, s)`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    sp = x[2]
    s = (cap.peek(sp + 0x30), cap.peek(sp + 0x28))
    mu = read_es(cap, cap.peek(sp + 0x38), 16)
    if mu != instance_weights(s):
        return 'mu'
    if k is not None:
        k['mu'] = mu
    return kappa_ok(cap, KSLOTS1185, KREGS1185)


def cut_sumcheck1(cap):
    """Label 1267, the first `sumcheck`'s return: the scratch slot holds its result (`Ok` the point and the value),
    `x20` the transcript."""
    f, k = _frame(cap)
    x = cap.x
    r = first(common(cap, f), regs(cap, {20: f.regs[11]}))
    if r:
        return r
    sp = x[2]
    r = kappa_ok(cap, KSLOTS, KREGS)
    if r:
        return r
    _, d = _call(cap)
    if cap.peek(sp + 0x2b0) == M64:
        if k is not None:
            k['callee_err'] = 'sumcheck 1'
        if d is not None:
            if 't3' in d['states'] or d['outcome'] == 'panic':
                return 'C1267: Err where the Model\'s first sumcheck succeeds or panics'
            return base_ok(cap, f, d, 4, 1267)
        return None
    if k is not None:
        k['point'] = read_es(cap, cap.peek(sp + 0x2b8), cap.peek(sp + 0x2c0))
    if d is None:
        return None
    if 't3' not in d['states']:
        return 'C1267: Ok where the Model\'s first sumcheck fails'
    pt, v1 = d['states']['point'], d['states']['v1']
    if not ebuf_ok(cap, cap.peek(sp + 0x2b8), cap.peek(sp + 0x2b0), pt) or cap.peek(sp + 0x2c0) != len(pt):
        return 'C1267: the point\'s buffer at 0x2b0 to 0x2c0'
    if (cap.peek(sp + 0x2c8), cap.peek(sp + 0x2d0)) != v1:
        return 'C1267: v1 at 0x2c8, 0x2d0'
    return first(base_ok(cap, f, d, 5, 1267), tr_ok(cap, f, d, 't3'))


def cut_layer(cap):
    """Label 1351, closure 3's return: `t`'s header (`0x158`, `x25`, `x24`), `eq_z` (`0x268`), `eq_lane`
    (`0x148`, `0x150`, `0x140`), `at_local` in `(x10, x11)`."""
    f, k = _frame(cap)
    x = cap.x
    r = common(cap, f)
    if r:
        return r
    sp = x[2]
    r = kappa_ok(cap, KSLOTS, KREGS)
    if r:
        return r
    r = point_cap_ok(cap)
    if r:
        return r
    if k is not None:
        k['t'] = read_es(cap, x[25], 3) if x[24] == 3 else None
        k['at_local'] = (x[10], x[11])
        k['value2'] = (cap.peek(sp + 0x160), cap.peek(sp + 0x128))
    _, d = _call(cap)
    if d is not None and (cap.peek(sp + 0x160), cap.peek(sp + 0x128)) != d['states'].get('v2'):
        return 'v2 at 0x160, 0x128'
    return None


def cut_sample(cap):
    """Label 1589, `sample`'s call: `x21` the transcript, `t` (`x25`, `x24 = 3`), `eq_z`'s and `eq_lane`'s
    headers in the frame."""
    f, k = _frame(cap)
    x = cap.x
    r = first(common(cap, f), regs(cap, {21: f.regs[11], 24: 3}), point_cap_ok(cap))
    if r:
        return r
    sp = x[2]
    _, d = _call(cap)
    if d is not None and cap.peek(sp + 0x160) != (d['states'].get('v2') or (None,))[0]:
        return "Bufs: v2's low limb at 0x160"
    if k is not None:
        k['t'] = read_es(cap, x[25], 3)
        k['eq_z'] = read_es(cap, cap.peek(sp + 0x270), cap.peek(sp + 0x278))
        k['eq_lane'] = read_es(cap, cap.peek(sp + 0x150), cap.peek(sp + 0x140))
    return None


def cut_after_sample(cap):
    """Label 1592, `sample`'s return: `beta` in `(x10, x11)`."""
    f, k = _frame(cap)
    if k is not None:
        k['beta'] = (cap.x[10], cap.x[11])
    return common(cap, f)


def cut_epilogue(cap):
    """Label 1572: the result slot holds `Ok`'s claim or `Err`'s tag; every frame-owned buffer freed except the
    result's."""
    f, _ = _frame(cap)
    return common(cap, f)


def cut_ok_drops(cap):
    """Label 1658: `x19` the result, `x13` the next weights' capacity (`0x440`), `x26` `eq_lane`'s pointer (`0x150`),
    `x23` the point's capacity, `0x238` the point's length."""
    f, _ = _frame(cap)
    x, sp = cap.x, cap.x[2]
    return first(common(cap, f), regs(cap, {19: f.regs[10], 13: cap.peek(sp + 0x440), 26: cap.peek(sp + 0x150)}),
                 point_cap_ok(cap), None if cap.peek(sp + 0x238) == cap.peek(f.regs[15] + 40) else '0x238')


def cut_layer_fail(cap):
    """Label 1444: `x20` the result, `x18` the product's capacity, `x22` its pointer, `x23` the point's capacity,
    `0x238` the point's length."""
    f, d = _call(cap)
    x, sp = cap.x, cap.x[2]
    return first(common(cap, f), regs(cap, {20: f.regs[10], 18: cap.peek(sp + 0x50), 22: cap.peek(sp + 0x58)}),
                 point_cap_ok(cap), None if cap.peek(sp + 0x238) == cap.peek(f.regs[15] + 40) else '0x238',
                 None if d is None or (cap.peek(sp + 0x160), cap.peek(sp + 0x128)) == d['states'].get('v2')
                 else 'v2 at 0x160, 0x128')


def model_none(d):
    """The Model's `none` on the call: a callee's `Err` or panic (`vl_trace`), or a failed check (the cuts' records)."""
    k = d.get('k', {})
    if d['outcome'] != 'ok' or not check1_ok(d):
        return True
    if d['checked'] and 'at_local' in k and k.get('t'):
        kappa, t = esum(k['mu']), k['t']
        if emul(k['at_local'], xor(emul(kappa, t[0]), emul(xor(kappa, t[1]), t[2]))) != k['value2']:
            return True
    return False


def err_ok(cap, f, d, n, extra=0, tag=True):
    """`ErrSt` (`tag`: the slot's niche stored) or `ErrSt0` (`0x48` the slot's address): the Model's `none` without
    a panic (`¬ vlFail`), and `Base` at `spent_of(n) + extra`."""
    if not model_none(d):
        return 'ErrSt: the Model succeeds'
    if d['fail'] or d['outcome'] == 'panic':
        return 'ErrSt: vlFail holds'
    if tag and cap.peek(f.regs[10]) != M64:
        return 'ErrSt: the slot\'s tag'
    if not tag and cap.peek(cap.x[2] + 0x48) != f.regs[10]:
        return 'ErrSt0: 0x48'
    return base_ok(cap, f, d, n, ('err', n, extra), extra)


def err_bufs(cap, f, d):
    """The forwarded `Err`s' buffers to free: the product (`0x50`, `0x58`), `mu` (`0x38`, 256 bytes),
    `equalities` (`0x210`, `24 npt`), the allocator's slots, the point's length at `0x238`."""
    sp, npt = cap.x[2], d['npoint']
    if not buf_ok(cap, cap.peek(sp + 0x58), 16 * cap.peek(sp + 0x50)):
        return 'the product\'s buffer'
    if not buf_ok(cap, cap.peek(sp + 0x38), 256):
        return 'mu\'s buffer'
    if not buf_ok(cap, cap.peek(sp + 0x210), 24 * npt):
        return 'equalities\' buffer'
    if (cap.peek(sp + 8), cap.peek(sp + 0x10)) != (0xa0002008, 0xa0002010):
        return 'allocator slots'
    return None if cap.peek(sp + 0x238) == npt else '0x238'


def cut_err_fwd(name, n, extra, more):
    """A forwarded `Err` (labels 1487, 1497, 1508, `ErrSt0`): the Model's `none` without a panic, `0x48` the slot,
    the buffers still to free (`err_bufs` and `more`), before the tag's store (C8)."""
    def pred(cap):
        f, k = _frame(cap)
        if k is not None:
            k.setdefault('callee_err', name)
        r = common(cap, f)
        if r:
            return r
        _, d = _call(cap)
        if d is None:
            return None
        return first(err_ok(cap, f, d, n, extra, tag=False), err_bufs(cap, f, d), more(cap))
    return pred


def more1487(cap):
    return None if cap.x[22] == M64 and 'vl-errcut-tag' not in MUT else 'x22 the niche'


def more1497(cap):
    return None if buf_ok(cap, cap.x[24], 16 * cap.x[23]) else 'the point\'s buffer (x24, x23)'


def more1508(cap):
    x, sp = cap.x, cap.x[2]
    if x[10] != M64:
        return 'x10 the niche'
    if not buf_ok(cap, cap.peek(sp + 0x170), 16 * x[23]):
        return 'the point\'s buffer (0x170, x23)'
    return None if buf_ok(cap, cap.peek(sp + 0x180), 16 * cap.peek(sp + 0x178)) else 'local\'s buffer'


def cut_ladder(n):
    """The ladder (labels 1519, 1529, 1539, 1561; `Ladder n`): `ErrSt`, the product's buffer at `(x22, x18)`
    from registers only (C9: label 557 enters with neither slot written), above the last step `x8`, `x9` the
    allocator's, and per step the buffers still to free."""
    def pred(cap):
        f, _ = _frame(cap)
        r = common(cap, f)
        if r:
            return r
        _, d = _call(cap)
        if d is None:
            return None
        x, sp = cap.x, cap.x[2]
        r = err_ok(cap, f, d, 7)
        if r:
            return r
        if not buf_ok(cap, x[22], 16 * x[18]):
            return 'Ladder: the product\'s buffer (x22, x18)'
        if n and (x[8], x[9]) != (0xa0002008, 0xa0002010):
            return 'Ladder: x8, x9'
        if n == 0 and x[18] == 0:
            return 'Ladder 0: the product is not empty'
        if n >= 1:
            if not buf_ok(cap, cap.peek(sp + 0x38), 256) or not buf_ok(cap, cap.peek(sp + 0x210), 24 * d['npoint']):
                return 'Ladder: mu or equalities'
            if x[19] != d['npoint']:
                return 'Ladder: x19'
        if n >= 2 and not buf_ok(cap, x[24], 16 * x[23]):
            return 'Ladder: the point (x24, x23)'
        if n >= 3 and not buf_ok(cap, cap.peek(sp + 0x180), 16 * x[20]):
            return 'Ladder: local (0x180, x20)'
        return None
    return pred


def light(label, want_regs=None):
    """A cut whose content the Lean predicate states and the proofs check; here the frame's common part and the
    registers given as functions of the entry registers (`Base`'s and `Tr`'s parts added by `checked_parts`)."""
    def pred(cap):
        f, _ = _frame(cap)
        r = common(cap, f)
        if r:
            return r
        if want_regs:
            return regs(cap, {k: v(f.regs) for k, v in want_regs.items()})
        return None
    return pred


def cut_err(name):
    """`next_scalars(47)`'s `Err` (label 333) and the first `grind_check`'s (label 555): the Model's `none` and no
    panic, recorded for the post."""
    def pred(cap):
        f, k = _frame(cap)
        if k is not None:
            k.setdefault('callee_err', name)
        r = common(cap, f)
        if r:
            return r
        _, d = _call(cap)
        if d is None:
            return None
        if d['outcome'] != 'err' or d['fail']:
            return 'a callee\'s Err where the Model does not fail by Err'
        return None
    return pred


CUTS = {
    'vl-proj-head': (MOD, pc(74), cut_proj_head),
    'vl-proj-done': (MOD, pc(300), cut_proj_done),
    'vl-iota-head': (MOD, pc(421), cut_iota_head),
    'vl-iota-done': (MOD, pc(459), cut_iota_done),
    'vl-grind': (MOD, pc(549), cut_grind),
    'vl-bit-head': (MOD, pc(449), cut_bit_head),
    'vl-musum-head': (MOD, pc(465), cut_mu_sum_head),
    'vl-powers-done': (MOD, pc(684), cut_powers_done),
    'vl-fill-head': (MOD, pc(1249), cut_fill_head),
    'vl-powers-head': (MOD, pc(627), cut_powers_head),
    'vl-mu-head': (MOD, pc(857), cut_mu_head),
    'vl-mu-done': (MOD, pc(1185), cut_mu_done),
    'vl-sumcheck1': (MOD, pc(1267), cut_sumcheck1),
    'vl-layer': (MOD, pc(1351), cut_layer),
    'vl-sample': (MOD, pc(1589), cut_sample),
    'vl-beta': (MOD, pc(1592), cut_after_sample),
    'vl-epilogue': (MOD, pc(1572), cut_epilogue),
    'vl-iota-acc': (MOD, pc(361), cut_iota_acc),
    'vl-product-fail': (MOD, pc(1193), light(1193)),
    'vl-w2': (MOD, pc(764), cut_w2),
    'vl-mu-built': (MOD, pc(1093), light(1093)),
    'vl-fill-done': (MOD, pc(1257), cut_fill_done),
    'vl-ok-drops': (MOD, pc(1658), cut_ok_drops),
    'vl-layer-fail': (MOD, pc(1444), cut_layer_fail),
    'vl-ladder-local': (MOD, pc(1519), cut_ladder(3)),
    'vl-ladder-point': (MOD, pc(1529), cut_ladder(2)),
    'vl-ladder-eqs': (MOD, pc(1539), cut_ladder(1)),
    'vl-ladder-product': (MOD, pc(1561), cut_ladder(0)),
    'vl-err-scalars': (MOD, pc(333), cut_err('next_scalars 47')),
    'vl-err-grind': (MOD, pc(555), cut_err('grind_check')),
    'vl-err-sumcheck1': (MOD, pc(1487), cut_err_fwd('sumcheck 1', 4, 0, more1487)),
    'vl-err-sumcheck2': (MOD, pc(1497), cut_err_fwd('sumcheck 2', 5, 0, more1497)),
    'vl-err-scalars3': (MOD, pc(1508), cut_err_fwd('next_scalars 3', 5, align_size(16 * 11), more1508)),
}
for _name, (_m, _pc, _p) in list(CUTS.items()):
    _l = (_pc - BASE) // 4
    if _l in SHAPE:
        CUTS[_name] = (_m, _pc, checked_parts(_l, _p))
for _i, _l in enumerate(JOINS):
    CUTS['vl-join-%d' % _i] = (MOD, pc(_l), diamond(_i))

CONTRACTS = {'k2verifylayer': [VerifyLayerC()]}
