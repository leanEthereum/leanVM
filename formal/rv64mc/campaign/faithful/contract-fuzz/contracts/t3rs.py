# Wave T5's `ring_switch` (`Shared/Contracts/RingSwitch.lean`'s `RingSwitchC`) and its cut predicates
# (`ProofF/RingSwitch2/Cuts.lean`), against a Python port of `Model.ringSwitchRust` (`grind_check(13)`, sixteen
# samples, `ring_coefficients`, `ring_psi`, `ring_target`). Each cut checks every conjunct of its Lean predicate: `Fr`
# (the frame's `sp`, the saved registers, the two static words the code reads; `FrameW` is capture's continuous frame
# check), `Inp`, `Args`, `Hp` (the call's blocks exactly the cut's, each `Fresh`, the top), the transcript at the
# Model's state (`Tr`), the masks, the cursors and the Model's partial values; a cut's indices are its visit count in
# the call, so the order of visits is checked too. `MUT`: `rs-pre-cap` (`Pre`: the point's capacity zero wanted),
# `rs-post-target` (the post's reference target), `rs-stop-nofail` (the stop: the panic not allowed), `rs-grind-err`
# (`GrindAt`'s `Err` arm: a panic wanted), `rs-cut-psi` (`PsiAt`'s reference `psi`), `rs-co-top` (`Co`'s top at
# `ringSwitchP 0 - 32`, more than `minSize` low), `rs-errword-low` (the post's `Err` arm: `ErrWordOk`'s bound `2` for
# `31`), `rs-grind-errword-low` (`GrindAt`'s `Err` arm: the bound on `x10` `2` for `31`). Standard library only.
import copy
from contracts.common import Contract, read_ok, apart, stop_exact, BOT, TOP, MUT
from contracts.field import e_mul
from contracts.t2 import Panic, grind_ref, read_transcript, sample, sponge_eq, proof_blocks, ERR_VARIANTS
from contracts.t2b import heap_pre, input_ok, off_free
from llff import align_size

M64 = (1 << 64) - 1
BASE = 0x80014fe0
FRAME = 0x290
MOD = 'Verifier.RingSwitch.RingSwitch'
ALLOC, HOLES = 0xa0002008, 0xa0002010
STATIC = {0xa0000348: 0x8888888888888888, 0xa00003e0: 0xaaaaaaaaaaaaaaaa}
SAMP = [62, 77, 93, 109, 125, 141, 157, 173, 190, 207, 223, 239, 255, 271, 287, 300]
MK = [0x1111111111111111, 0x2222222222222222, 0x4444444444444444, 0x8888888888888888]
SLOT, TR, PROOF = 64, 360, 48


def L(n):
    return BASE + 4 * n


def a_(n):
    return 0 if n == 0 else align_size(n)


def rs_p(n):
    """`ringSwitchP`."""
    return align_size(256) + align_size(1024) + align_size(128) + a_(16 * n)


RS_D = align_size(256) + align_size(1024)


# ---- the Model ----
def mul(a, b):
    return e_mul(a[0], a[1], b[0], b[1])


def add(a, b):
    return a[0] ^ b[0], a[1] ^ b[1]


def sq(a):
    return mul(a, a)


def frob(v, p):
    for _ in range(8 * p):
        v = sq(v)
    return v


def coef_acc(f, g, p):
    """`coefAcc f g p`."""
    cs, pw = [], list(g)
    for fp in f[:p]:
        cs, pw = cs + [mul(fp, b) for b in pw], [frob(b, 1) for b in pw]
    return cs, pw


def psi_acc(g, v, b):
    """`psiAcc g v b`."""
    psi, pw = (0, 0), v
    for gb in g[:b]:
        psi, pw = add(psi, mul(gb, pw)), sq(pw)
    return psi, pw


def poly_eval(cs, x):
    acc = (0, 0)
    for c_ in reversed(cs):
        acc = add(mul(acc, x), c_)
    return acc


def tgt_acc(images, f, q):
    """`tgtAcc images f q`."""
    t, z = (0, 0), (2, 0)
    for p in list(range(7, -1, -1))[:q]:
        z = frob(z, 1)
        t = add(t, mul(f[p] if p < len(f) else (0, 0), frob(poly_eval(images, z), p)))
    return t, z


def pieces(x):
    out = []
    for w in (x[0], x[1], x[0] ^ x[1]):
        r = int('{:064b}'.format(w)[::-1], 2)
        out += [w & m for m in MK] + [r & m for m in MK]
    return out


def ring_switch_ref(e, t, s):
    """`Model.ringSwitchRust point s` on the transcript `t` (mutated): `('panic' | 'err' | 'ok', model)`, with the
    transcript's state after the grind and after each sample, and every partial value the cuts name."""
    try:
        k = grind_ref(e, t, 13)
    except Panic:
        return 'panic', None
    if k != 'ok':
        return 'err', None
    states = [copy.deepcopy(t)]
    chs = []
    for _ in range(16):
        chs.append(sample(t['sponge']))
        states.append(copy.deepcopy(t))
    f, g = chs[:8], chs[8:]
    accs = [coef_acc(f, g, p) for p in range(9)]
    images = []
    psis = []
    for v in s:
        row = [psi_acc(g, v, b) for b in range(9)]
        psis.append(row)
        images.append(row[8][0])
    tg = [tgt_acc(images, f, q) for q in range(9)]
    return 'ok', dict(states=states, chs=chs, f=f, g=g, accs=accs, images=images, psis=psis, tg=tg,
                      target=tg[8][0], coefs=accs[8][0])


def elems(e, p, n):
    return [(e.peek(p + 16 * i), e.peek(p + 16 * i + 8)) for i in range(n)]


def hdr_blocks(e, h):
    cap, ptr = e.peek(h), e.peek(h + 8)
    return [(ptr, align_size(16 * cap))] if cap else []


class RingSwitchC(Contract):
    name = 'RingSwitchC'
    modules = (MOD,)
    shape = 'alloc'
    stops = True

    def pre(self, c):
        R, e, sp = c.regs, c.emu, c.sp
        slot, h, sptr, n, tr = R[10], R[11], R[12], R[13], R[14]
        r = heap_pre(c, tr, slot, SLOT)
        if r:
            return 'TranscSlotPre: ' + r
        cap, ptr, ln = e.peek(h), e.peek(h + 8), e.peek(h + 16)
        if h % 8 or not read_ok(sp, h, 24) or not off_free(c, h, 24):
            return 'the header: aligned, ReadOk, OffFree'
        if not apart(h, 24, slot, SLOT) or not apart(h, 24, tr, TR):
            return 'the header meets the slot or the transcript'
        if ln > cap or (cap and ptr % 8):
            return 'EVecAtH: the point'
        if 'rs-pre-cap' in MUT and cap:
            return 'mutated: the point capacity zero wanted'
        pbs = proof_blocks(e, e.peek(tr + 328))
        for b, z in hdr_blocks(e, h):
            if c.cap.live.get(b, (None,))[0] != z:
                return 'the point block not in use'
            if (b, z) in pbs:
                return 'the point block a proof block'
            if not apart(b, z, slot, SLOT) or not apart(b, z, tr, TR):
                return 'the point block meets the slot or the transcript'
        r = input_ok(c, sptr, 16 * n, tr)
        if r:
            return 'InputOk s: ' + r
        if n and sptr % 8:
            return 's unaligned'
        return None

    def snap(self, c):
        R, e = c.regs, c.emu
        t = copy.deepcopy(read_transcript(e, R[14]))
        point = elems(e, e.peek(R[11] + 8), e.peek(R[11] + 16))
        s = elems(e, R[12], R[13])
        kind, m = ring_switch_ref(e, t, s)
        return dict(kind=kind, m=m, point=point, s=s, hdr=e.get_bytes(R[11], 24), proof=e.peek(R[14] + 328),
                    live0=dict(c.cap.live), tau=c.tau, bp=hdr_blocks(e, R[11]), sp=c.sp)

    def post(self, c, r):
        e, R, d = c.emu, c.regs, c.data
        slot = R[10]
        tag = e.peek(slot + 16)
        if d['kind'] != 'ok':
            if tag != M64:
                return 'Ok where the Model has %s' % d['kind']
            if any(b in c.cap.live for b, _ in d['bp']):
                return 'Err: the point block not freed'
            return err_word(e.peek(slot), 'rs-errword-low')
        if tag == M64:
            return 'Err where the Model succeeds'
        m = d['m']
        want = m['target']
        if 'rs-post-target' in MUT:
            want = (want[0] ^ 1, want[1])
        if (e.peek(slot), e.peek(slot + 8)) != want:
            return 'the target is not the Model\'s'
        if e.get_bytes(slot + 16, 24) != d['hdr'] or elems(e, e.peek(slot + 24), e.peek(slot + 32)) != d['point']:
            return 'the RingWeight point is not the entry point'
        if any(c.cap.live.get(b, (None,))[0] != z for b, z in d['bp']):
            return 'the point block not kept'
        cap, ptr, ln = e.peek(slot + 40), e.peek(slot + 48), e.peek(slot + 56)
        if cap != 64 or ln != 64 or elems(e, ptr, 64) != m['coefs']:
            return 'the coefficients are not the Model\'s'
        r_ = tr_eq(e, R[14], m['states'][16])
        if r_:
            return r_
        return None if e.peek(R[14] + 328) == d['proof'] else 'the proof pointer moved'

    def stop(self, c, x, mem):
        fail = bool(c.data) and c.data['kind'] == 'panic' and 'rs-stop-nofail' not in MUT
        return stop_exact(c, x, self.P(c), fail)

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + SLOT or c.regs[14] <= a < c.regs[14] + TR

    def P(self, c):
        return rs_p(c.regs[13])

    def D(self, c):
        return RS_D

    def own(self, c):
        return hdr_blocks(c.emu, c.regs[11])

    def bufs(self, c, r):
        e, slot = c.emu, c.regs[10]
        if e.peek(slot + 16) == M64:
            return []
        return [(e.peek(slot + 48), align_size(1024))]

    def site(self, c):
        R = c.regs
        return 'slot %s; transcript %s; |point| %d; |s| %d; %s' % (
            c.region(R[10], SLOT), c.region(R[14], TR), c.emu.peek(R[11] + 16), R[13],
            c.data['kind'] if c.data else '-')


def tr_eq(e, tr, want):
    got = read_transcript(e, tr)
    for k in ('proof', 'off', 'opening', 'checked'):
        if got[k] != want[k]:
            return 'Tr: %s' % k
    return None if sponge_eq(e, tr, want['sponge']) else 'Tr: sponge'


# ---- cut predicates ----
_V = {}


def ctx(cap, name):
    """The `ring_switch` frame, its snapshot and this cut's visit count in the call (from 0)."""
    f = cap.stack[-1]
    d = None
    for cc in f.cons or []:
        if cc.con.name == 'RingSwitchC' and cc.data is not None:
            d = cc.data
    k = (id(cap), f.seq0, f.sp, name)
    v = _V.get(k, 0)
    _V[k] = v + 1
    if len(_V) > 8192:
        _V.clear()
    return f, d, v


def fr(cap, f, d):
    """`Fr`, `Inp`: `sp`, the saved registers, the static words, the header and the inputs' elements kept."""
    x, sp, R = cap.x, cap.x[2], f.regs
    if sp != f.sp - FRAME:
        return 'Fr: sp'
    saved = [(0x288, 1), (0x280, 8), (0x278, 9)] + [(0x270 - 8 * k, 18 + k) for k in range(10)]
    for o, r in saved:
        if cap.peek(sp + o) != R[r]:
            return 'Fr: saved x%d' % r
    if any(cap.peek(a) != w for a, w in STATIC.items()):
        return 'Fr: Static'
    if cap.get_bytes(R[11], 24) != d['hdr'] or elems(cap, cap.peek(R[11] + 8), cap.peek(R[11] + 16)) != d['point']:
        return 'Inp: the point'
    if elems(cap, R[12], R[13]) != d['s']:
        return 'Inp: s'
    return None


def args_ok(cap, f):
    x, R = cap.x, f.regs
    return None if (x[18], x[20], x[21], x[22], x[23]) == (R[10], R[11], R[13], R[14], R[12]) else 'Args'


def fresh(cap, f, d, b, n):
    """`Fresh X b n`."""
    R = f.regs
    if b in d['live0'] or cap.live.get(b, (None,))[0] != align_size(n):
        return 'Fresh: block %x of %d bytes' % (b, n)
    if b % 8 or not (BOT <= b and b + n <= TOP):
        return 'Fresh: in the heap'
    z = align_size(n)
    if not apart(b, z, R[10], SLOT) or not apart(b, z, R[14], TR) or not apart(b, z, d['proof'], PROOF):
        return 'Fresh: meets the slot, the transcript or the Proof'
    return None


def hp(cap, d, new, delta):
    """`Hp X M (new ++ live) delta`: the entry's blocks in use, the call's exactly `new`, the top."""
    for b, (z, _q) in d['live0'].items():
        if cap.live.get(b, (None,))[0] != z:
            return 'Hp: an entry block was freed'
    own = {b for b in cap.live if b not in d['live0']}
    if own != set(new):
        return 'Hp: the call\'s blocks'
    return None if cap.hi <= d['tau'] + delta else 'Hp: the top above tau + %d' % delta


def masks(cap, sp):
    """`Masks`."""
    x = cap.x
    want = {0x28: 0x00ff00ff00ff00ff, 0x60: 0xaaaaaaaaaaaaaaaa, 0x128: 0x5555555555555555, 0x180: 0xff000000,
            0x188: 0xff00, 0x190: MK[1], 0x198: MK[0], 0x1a0: MK[2], 0x1a8: MK[3]}
    if any(cap.peek(sp + o) != w for o, w in want.items()):
        return 'Masks: frame'
    regs = {8: MK[3], 9: 0x5555555555555555, 18: 0x3333333333333333, 19: 0x0f0f0f0f0f0f0f0f, 22: MK[1], 23: MK[0],
            24: 0x0000ffff0000ffff, 25: 0xffffffff, 27: MK[2]}
    return None if all(x[r] == w for r, w in regs.items()) else 'Masks: registers'


def fx(cap, f, sp, cb):
    R = f.regs
    want = {0x0: R[11], 0x8: R[10], 0x10: ALLOC, 0x18: HOLES, 0x20: R[12], 0x48: R[13], 0x40: cb}
    return None if all(cap.peek(sp + o) == w for o, w in want.items()) else 'Fx'


def ch(cap, f, d, k, cb):
    """`Ch X M k chs t' cb`."""
    m = d['m']
    if d['kind'] != 'ok':
        return 'Ch: the Model has %s' % d['kind']
    r = tr_eq(cap, f.regs[14], m['states'][k]) or fresh(cap, f, d, cb, 256)
    if r:
        return r
    if cap.peek(f.regs[14] + 328) != d['proof']:
        return 'Tr: the proof pointer moved'
    return None if elems(cap, cb, k) == m['chs'][:k] else 'Ch: the samples in cb'


def co(cap, f, d, sp):
    """`Co`: the sixteen samples, `Fx`, `kb` and `pw` fresh, the call's blocks, the top, `kb`'s end, the headers."""
    cb, kb, pw = cap.peek(sp + 0x40), cap.peek(sp + 0x200), cap.peek(sp + 0x38)
    r = ch(cap, f, d, 16, cb) or fx(cap, f, sp, cb) or fresh(cap, f, d, kb, 1024) or fresh(cap, f, d, pw, 128)
    if r:
        return r, None
    if len({cb, kb, pw}) != 3:
        return 'Co: blocks not distinct', None
    r = hp(cap, d, [cb, kb, pw], rs_p(0) - 32 if 'rs-co-top' in MUT else rs_p(0))
    if r:
        return r, None
    if kb + align_size(1024) > d['tau'] + RS_D:
        return 'Co: kb ends above tau + D', None
    if cap.peek(sp + 0x1f8) != 64 or cap.peek(sp + 0x30) != pw + 8:
        return 'Co: headers', None
    return None, (cb, kb, pw)


def chain(*ps):
    for p in ps:
        r = p()
        if r:
            return r
    return None


def err_word(w, mut):
    """An `Err`'s `VerifierError` discriminant `w` below `errVariants` (`ErrWordOk`; the bound `2` under `mut`)."""
    return None if w < (2 if mut in MUT else ERR_VARIANTS) else 'Err word %d: not below errVariants' % w


def cut_grind(cap):
    f, d, v = ctx(cap, 'grind')
    if d is None:
        return 'no RingSwitchC snapshot'
    r = fr(cap, f, d) or args_ok(cap, f) or hp(cap, d, [], 0)
    if r:
        return r
    if v:
        return 'GrindAt visited twice'
    x10 = cap.x[10]
    if d['kind'] == 'ok':
        return tr_eq(cap, f.regs[14], d['m']['states'][0]) if x10 == M64 else 'GrindAt: Err where the Model is Ok'
    if 'rs-grind-err' in MUT:
        return 'mutated: GrindAt wants a panic'
    if d['kind'] == 'panic':
        return 'GrindAt: reached where the reference panics'
    if x10 == M64:
        return 'GrindAt: Ok where the Model fails'
    r = err_word(x10, 'rs-grind-errword-low')
    return 'GrindAt: ' + r if r else None


def cut_samp(k):
    def pred(cap):
        f, d, v = ctx(cap, 'samp%d' % k)
        if d is None:
            return 'no RingSwitchC snapshot'
        x = cap.x
        r = fr(cap, f, d) or args_ok(cap, f)
        if r:
            return r
        if v or (x[9], x[19]) != (ALLOC, HOLES):
            return 'SampAt: visited twice, or x9, x19'
        cb = x[26]
        r = ch(cap, f, d, k, cb) or hp(cap, d, [cb], align_size(256))
        if r:
            return r
        return None if k < 9 or x[8] == cb + 0x80 else 'SampAt: x8'
    return pred


def cut_coef(cap):
    f, d, p = ctx(cap, 'coef')
    if d is None:
        return 'no RingSwitchC snapshot'
    sp, x = cap.x[2], cap.x
    r = fr(cap, f, d) or masks(cap, sp)
    if r:
        return r
    r, bl = co(cap, f, d, sp)
    if r:
        return r
    cb, kb, pw = bl
    if p >= 8 or x[26] != cb or x[12] != 16 * p or x[30] != 8 * p or x[6] != 0xff000000 or x[13] != 0xff00:
        return 'CoefAt %d: registers' % p
    if cap.peek(sp + 0x208) != 8 * p:
        return 'CoefAt: the length'
    cs, pws = d['m']['accs'][p]
    return None if elems(cap, kb, 8 * p) == cs and elems(cap, pw, 8) == pws else 'CoefAt %d: kb or pw' % p


def row(cap, d, sp, kb, pw, p, b):
    m = d['m']
    cs, pws = m['accs'][p]
    fp = m['chs'][p]
    if not (p < 8 and b < 8) or cap.peek(sp + 0x50) != 8 * p or cap.peek(sp + 0x58) != 16 * (p + 1):
        return 'Row: 0x50, 0x58'
    pc = pieces(fp)
    if any(cap.peek(sp + 0x120 - 8 * j) != pc[j] for j in range(24)):
        return 'Row: the pieces'
    if elems(cap, pw, 8) != pws:
        return 'Row: pw'
    return None if elems(cap, kb, 8 * p + b) == cs + [mul(fp, q) for q in pws[:b]] else 'Row: kb'


def cut_mul(end):
    def pred(cap):
        f, d, v = ctx(cap, 'mulend' if end else 'mul')
        if d is None:
            return 'no RingSwitchC snapshot'
        p, b = divmod(v, 8)
        sp, x = cap.x[2], cap.x
        r = fr(cap, f, d) or masks(cap, sp)
        if r:
            return r
        r, bl = co(cap, f, d, sp)
        if r:
            return r
        cb, kb, pw = bl
        r = row(cap, d, sp, kb, pw, p, b)
        if r:
            return r
        if x[30] != 0xff00:
            return 'x30'
        if not end:
            ok = x[10] == (-b) & M64 and x[11] == kb + 16 * (8 * p + b) + 8 and x[12] == pw + 16 * b + 8
            return None if ok else 'MulAt %d %d: cursor' % (p, b)
        pr = mul(d['m']['chs'][p], d['m']['accs'][p][1][b])
        if (x[11], x[10]) != pr:
            return 'MulEnd %d %d: the product' % (p, b)
        ok = cap.peek(sp + 0x168) == pw + 16 * b + 8 and cap.peek(sp + 0x170) == (-b) & M64 and \
            cap.peek(sp + 0x178) == kb + 16 * (8 * p + b) + 8 and x[7] == M64 - 7
        return None if ok else 'MulEnd %d %d: cursor' % (p, b)
    return pred


def cut_sq(cap):
    f, d, v = ctx(cap, 'sq')
    if d is None:
        return 'no RingSwitchC snapshot'
    p, j, i = v // 64, v // 8 % 8, v % 8
    sp, x = cap.x[2], cap.x
    r = fr(cap, f, d) or masks(cap, sp)
    if r:
        return r
    r, bl = co(cap, f, d, sp)
    if r:
        return r
    cb, kb, pw = bl
    if p >= 8 or cap.peek(sp + 0x58) != 16 * (p + 1) or cap.peek(sp + 0x208) != 8 * (p + 1):
        return 'SqAt: 0x58, 0x208'
    m = d['m']
    pws = m['accs'][p][1]
    if elems(cap, kb, 8 * (p + 1)) != m['accs'][p + 1][0]:
        return 'SqAt: kb'
    if elems(cap, pw, 8) != [frob(q, 1) for q in pws[:j]] + pws[j:]:
        return 'SqAt: pw'
    val = pws[j]
    for _ in range(i):
        val = sq(val)
    if (x[14], x[13]) != val:
        return 'SqAt %d %d %d: the value' % (p, j, i)
    want = {12: 8 - i, 10: pw + 16 * j, 11: pw, 29: 16 * j, 28: 0x80, 30: 8 * (p + 1), 26: cb,
            7: 0xaaaaaaaaaaaaaaaa, 20: 0x00ff00ff00ff00ff}
    return None if all(x[r_] == w for r_, w in want.items()) else 'SqAt: registers'


def cut_coefdone(cap):
    f, d, v = ctx(cap, 'coefdone')
    if d is None:
        return 'no RingSwitchC snapshot'
    sp, x = cap.x[2], cap.x
    r = fr(cap, f, d) or masks(cap, sp)
    if r:
        return r
    r, bl = co(cap, f, d, sp)
    if r:
        return r
    cb, kb, pw = bl
    m = d['m']
    if v or cap.peek(sp + 0x208) != 64 or elems(cap, kb, 64) != m['accs'][8][0] or elems(cap, pw, 8) != m['accs'][8][1]:
        return 'CoefDone: kb, pw'
    return None if (x[11], x[26], x[20]) == (pw, cb, 0x00ff00ff00ff00ff) else 'CoefDone: registers'


def im(cap, f, d, sp):
    """`Im`."""
    n = f.regs[13]
    cb, kb = cap.peek(sp + 0x40), cap.peek(sp + 0x1b8)
    r = ch(cap, f, d, 16, cb) or fx(cap, f, sp, cb) or fresh(cap, f, d, kb, 1024)
    if r:
        return r
    if cb == kb or kb + align_size(1024) > d['tau'] + RS_D:
        return 'Im: kb'
    if cap.peek(sp + 0x1b0) != 64 or cap.peek(sp + 0x1c0) != 64 or elems(cap, kb, 64) != d['m']['coefs']:
        return 'Im: the coefficients'
    if cap.peek(sp + 0xd0) != 16 * n:
        return 'Im: 0xd0'
    new = [cb, kb]
    if n:
        ib = cap.peek(sp + 0xf0)
        r = fresh(cap, f, d, ib, 16 * n)
        if r:
            return r
        if ib in (cb, kb):
            return 'Im: ib'
        new.append(ib)
    return hp(cap, d, new, rs_p(n))


def pmasks(cap, sp):
    x = cap.x
    want = {0x60: 0xaaaaaaaaaaaaaaaa, 0x128: 0x5555555555555555, 0x168: 0xff000000, 0x170: 0x3333333333333333,
            0x178: 0x5555555555555555, 0x180: 0x0f0f0f0f0f0f0f0f, 0x188: 0xff00, 0x190: MK[1], 0x198: MK[0],
            0x1a0: MK[2], 0x1a8: MK[3]}
    if any(cap.peek(sp + o) != w for o, w in want.items()):
        return 'PMasks: frame'
    regs = {1: 0x3333333333333333, 5: 0x5555555555555555, 18: 0x3333333333333333, 19: 0x0f0f0f0f0f0f0f0f,
            20: 0x00ff00ff00ff00ff, 22: MK[1], 23: MK[0], 24: 0x0000ffff0000ffff, 25: 0xffffffff, 27: MK[2],
            30: 0x0f0f0f0f0f0f0f0f}
    return None if all(x[r] == w for r, w in regs.items()) else 'PMasks: registers'


def cut_psi(end):
    def pred(cap):
        f, d, v = ctx(cap, 'psiend' if end else 'psi')
        if d is None:
            return 'no RingSwitchC snapshot'
        i, b = divmod(v, 8)
        sp, x = cap.x[2], cap.x
        r = fr(cap, f, d) or pmasks(cap, sp) or im(cap, f, d, sp)
        if r:
            return r
        cb = cap.peek(sp + 0x40)
        m = d['m']
        if not (i < f.regs[13] and b < 8):
            return 'Img: i, b'
        ok = cap.peek(sp + 0xd8) == cb + 0x88 and cap.peek(sp + 0xe0) == 16 * i and cap.peek(sp + 0xe8) == i and \
            cap.peek(sp + 0xf8) == cb + 0x108
        if not ok:
            return 'Img: cursors'
        if (i < 3 or i % 37 == 0) and elems(cap, cap.peek(sp + 0xf0), i) != m['images'][:i]:
            return 'Img: the images'
        bb = b + 1 if end else b
        psi, pw = m['psis'][i][bb]
        if 'rs-cut-psi' in MUT and not end:
            psi = (psi[0] ^ 1, psi[1])
        if x[10] != cb + 0x88 + 16 * bb or (end and x[6] != cb + 0x108):
            return 'x10, x6'
        return None if (x[21], x[17], x[11], x[12]) == psi + pw else 'Psi %d %d: (psi, power)' % (i, bb)
    return pred


def tgt(cap, f, d, sp):
    n = f.regs[13]
    ib = cap.peek(sp + 0xf0)
    if elems(cap, ib, n) != d['m']['images']:
        return 'Tgt: the images'
    return None if n or ib == 8 else 'Tgt: the dangling pointer'


def cut_tgt(done):
    def pred(cap):
        f, d, q = ctx(cap, 'tgtdone' if done else 'tgt')
        if d is None:
            return 'no RingSwitchC snapshot'
        sp, x = cap.x[2], cap.x
        r = fr(cap, f, d) or im(cap, f, d, sp) or tgt(cap, f, d, sp)
        if r:
            return r
        m = d['m']
        if done:
            return None if not q and (x[18], x[19]) == m['tg'][8][0] else 'TgtDone: the target'
        if q >= 8:
            return 'TgtAt: q'
        cb = cap.peek(sp + 0x40)
        if x[21] != 7 - q or x[23] != cb + 16 * (7 - q) + 8:
            return 'TgtAt %d: x21, x23' % q
        t, z = m['tg'][q]
        return None if (x[18], x[19], x[24], x[25]) == t + z else 'TgtAt %d: (target, z)' % q
    return pred


CUTS = {'rs-grind': (MOD, L(23), cut_grind),
        'rs-coef': (MOD, L(412), cut_coef), 'rs-mul': (MOD, L(588), cut_mul(False)),
        'rs-mulend': (MOD, L(1203), cut_mul(True)), 'rs-sq': (MOD, L(1226), cut_sq),
        'rs-coefdone': (MOD, L(1343), cut_coefdone), 'rs-psi': (MOD, L(1416), cut_psi(False)),
        'rs-psiend': (MOD, L(2321), cut_psi(True)), 'rs-tgt': (MOD, L(2339), cut_tgt(False)),
        'rs-tgtdone': (MOD, L(2420), cut_tgt(True))}
CUTS.update({'rs-samp%d' % k: (MOD, L(SAMP[k]), cut_samp(k)) for k in range(1, 16)})
