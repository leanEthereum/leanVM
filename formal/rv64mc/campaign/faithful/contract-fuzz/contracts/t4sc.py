# Track T's cut predicates of `sumcheck` (`ProofF/Transcript/Sumcheck/Defs.lean`), the Python twin of each:
# `sc-rd` (`Rd k`, label 72), `sc-gd` (`Gd k`, 333), `sc-gd0` (`Gd0 k`, 212), `sc-smp` (`Smp k`, 415), `sc-er` (`Er`,
# 497), `sc-ret` (`Ret`, 513). They read the snapshot of `SumcheckScC` (key `sumcheck-sc`: `SumcheckC` of `t2b.py`,
# whose `snap` also keeps the Model's state at every round, `trace`), so run them with `--contracts sumcheck-sc`. Each
# checks every conjunct of its Lean predicate:
#   `Fr`: the `Pre` at entry (the snapshot exists only where it held), `X.regs .x2 = X.top` (the frame's entry `sp`),
#     `r .x2 = X.sp`, the thirteen saves, `FrameW` (no write outside `HeapW` so far: the call's `bad` list, which
#     capture fills on every write and the unit driver fills before each check), `Static` (the template's data, the
#     panic messages' bytes, as at entry; capture faults on a store into code: `M.code = X.m.code`);
#   `Eqs`: every equality's tag word and a `Some`'s limbs as at entry;
#   `Fx`: the words at `0x0` .. `0x38`, `0x58`, `0x68`;  `Rg k`: `s2`, `s3`, `s4`, `s5`, `s6`, `s8`, `s10`, `s11`;
#   `k < n`; `Acc k`: the Model's first `k` rounds succeed (the snapshot's round `k` exists), with the point and the
#     claim the cut reads; `Pt`: `0x60`, `0x90`, `0x88`, the point's length `k` and its limbs, the block 8-aligned in
#     the heap and not one of the entry's;
#   `Tr`: the transcript at the round's state (proof pointer, stream and opening offsets, `checked`, sponge), its proof
#     where it was, the `Proof` and every proof block byte for byte as at entry;
#   `Hp`: the blocks in use exactly the entry's and the point's, the top at most `tau + D`;  `HpP`: exactly the entry's,
#     the point's and the polynomial's (fresh), the point's and the entry's ending at most `tau + D`;
#   `Msg` (the Model reached round `k`'s grind, its polynomial and transcript), `Poly` (`EVecAtH` at `0xa0`: length,
#     capacity at least the length, no wrap, the limbs), `a4` the numerator and the numerator at least `2` (`Gd`), the
#     numerator below `2` (`Gd0`),
#     the Model's `sumcheckRoundPoly` done (`Smp`: the grind passed, the transcript after it);
#   `Er`: the point's block with `0x88`, `0x90`, `Hp`, `0x0`, `s6`, `s8`, the Model `none` and no panic, `s7` below
#     `errVariants` (31);  `Ret`: `RetS` (`SumcheckC`'s post, its `Err` arm with `ErrWordOk`, and its heap post
#     (`PostRel`: no entry block freed, the new blocks the result's buffer, ending at most `tau + D`)) and `ErrSlot`
#     (the niche at `sret`, the word at `sret + 8` below 31).
# A cut's index is checked against the order of visits in the call (`Rd k` is the `k`-th visit; `Gd`, `Gd0`, `Smp`
# are of the current round). `MUT`: `sc-fx-end` (`Fx`: the equalities' end one short), `sc-acc-claim` (`Rd`'s claim's
# first limb flipped: the Model), `sc-hp-top` (`Hp`: the top at most `tau + D - 8`), `sc-err-code` (`Er`, `ErrSlot`:
# the word read plus 29, so the code's `2` and `3` reach the bound), `sc-rg-k` (`Rg`: `s11 = k + 1`, the loop counter
# off by one), `sc-smp-poly` (`Smp`'s polynomial's first coefficient's first limb flipped: a wrong value in a check
# cut), `gd-numer` (`Gd`'s numerator plus one), `eqs` (`Eqs`: the first equality's tag word flipped in the snapshot).
# Standard library only.
import copy
from llff import align_size
from contracts.common import MUT, BOT, TOP
from contracts import t2b
from contracts.t2 import read_transcript, sponge_eq, proof_blocks, next_scalar_ref, grind_ref, sample, Panic, M64

BASE = 0x80012b44
FRAME = 0x150
MOD = 'Verifier.Transcript.Sumcheck'
ALLOCA = 0xa0002008
STATIC_SPAN = (0xa0000f38, 0xa0000f90)   # the panic messages' bytes (`d_c34_99686aef`, `d_c24_*`)
SAVES = [(0x148, 1), (0x140, 8), (0x138, 9)] + [(0x130 - 8 * k, 18 + k) for k in range(10)]
STREAM_EXHAUSTED, GRINDING_NONCE, ERR_VARIANTS = 2, 3, 31


def L(n):
    return BASE + 4 * n


def trace(e, t, claim, count, eqs):
    """`Model.TM.sumcheck`, round by round: `(kind, rounds, code)`; each round `{t, c, pt}` at its head, then `poly`,
    `t2`, `numer` once the polynomial is built and `t3` once the grind passed, `src` the step that failed; `code` the
    error where it fails."""
    rounds, point, c = [], [], claim
    try:
        for eq in eqs:
            r = dict(t=copy.deepcopy(t), c=c, pt=list(point))
            rounds.append(r)
            try:
                if eq is None:
                    kk, c0 = next_scalar_ref(e, t)
                    if kk == 'err':
                        r['src'] = 'next_scalar'
                        return 'err', rounds, STREAM_EXHAUSTED
                    t['off'] += 1
                    tail = t2b.next_scalars(e, t, (count - 2) & M64)
                    poly = [c0, t2b.e_add(c, t2b.e_sum(tail))] + tail
                else:
                    tail = t2b.next_scalars(e, t, (count - 1) & M64)
                    s = t2b.e_sum(tail)
                    poly = [t2b.e_add(c, t2b.e_mul(eq[0], eq[1], s[0], s[1]))] + tail
            except t2b.Err:
                r['src'] = 'next_scalars'
                return 'err', rounds, STREAM_EXHAUSTED
            numer = ((count - 1 & M64) + (eq is not None)) & M64
            r.update(poly=poly, t2=copy.deepcopy(t), numer=numer)
            code = STREAM_EXHAUSTED if t['off'] >= t['len'] else GRINDING_NONCE
            if grind_ref(e, t, t2b.grinding_bits(numer)) == 'err':
                r['src'] = 'grind nonce' if code == STREAM_EXHAUSTED else 'grind pow'
                return 'err', rounds, code
            r['t3'] = copy.deepcopy(t)
            ch = sample(t['sponge'])
            point.append(ch)
            c = t2b.poly_eval(poly, ch)
    except Panic:
        return 'panic', rounds, None
    return 'ok', rounds, None


class Snap(tuple):
    """`t2b.SumcheckC`'s snapshot `(kind, point, claim, t)`, with the cuts' context in `x`."""


class SumcheckScC(t2b.SumcheckC):
    def snap(self, c):
        s = Snap(super().snap(c))
        e, R = c.emu, list(c.regs)
        a = R[11]
        t0 = read_transcript(e, a)
        eqs = self.eqs(c)
        kind, rounds, code = trace(e, copy.deepcopy(t0), (R[12], R[13]), R[14], eqs)
        q = t0['proof']
        pbytes = [(q, e.get_bytes(q, 48))] + [(b, e.get_bytes(b, z)) for b, z in proof_blocks(e, q)]
        ewords = [(R[15] + 24 * j, [e.peek(R[15] + 24 * j)] + ([] if x is None else [e.peek(R[15] + 24 * j + 8),
                                                                                    e.peek(R[15] + 24 * j + 16)]))
                  for j, x in enumerate(eqs)]
        n = len(eqs)
        s.x = dict(R=R, sp=c.sp, tau=c.tau, live0={b: v[0] for b, v in c.cap.live.items()}, q=q, eqs=eqs, n=n,
                   kind=kind, rounds=rounds, code=code, pbytes=pbytes, ewords=ewords,
                   static=e.get_bytes(STATIC_SPAN[0], STATIC_SPAN[1] - STATIC_SPAN[0]),
                   D=t2b.alloc_p(16 * n), v={})
        return s


# ---- the cuts ----

def ctx(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'SumcheckC' and isinstance(cc.data, Snap):
            return f, cc, cc.data.x
    return f, None, None


def fr(cap, f, cc, d):
    sp, R = cap.x[2], d['R']
    if f.sp != d['sp'] or f.regs[2] != d['sp']:
        return 'Fr: the entry sp'
    if sp != (d['sp'] - FRAME) & M64:
        return 'Fr: sp'
    for o, r in SAVES:
        if cap.peek(sp + o) != R[r]:
            return 'Fr: saved x%d' % r
    if cc.bad:
        return 'Fr: FrameW (a write at %x)' % cc.bad[0]
    if cap.get_bytes(STATIC_SPAN[0], STATIC_SPAN[1] - STATIC_SPAN[0]) != d['static']:
        return 'Fr: Static'
    return None


def eqs_ok(cap, d):
    for j, (a, ws) in enumerate(d['ewords']):
        if 'eqs' in MUT and j == 0:
            ws = [ws[0] ^ 1] + ws[1:]
        if [cap.peek(a + 8 * i) for i in range(len(ws))] != ws:
            return 'Eqs: equality at %x' % a
    return None


def fx(cap, d):
    sp, R = cap.x[2], d['R']
    n = d['n'] - (1 if 'sc-fx-end' in MUT else 0)
    want = {0x0: R[10], 0x8: 0x01010101, 0x10: 0x0f0f0f0f, 0x18: 0x33333333, 0x20: 0x55555555,
            0x28: (R[14] - 2) & M64, 0x30: ALLOCA + 8, 0x38: ALLOCA, 0x58: (R[15] + 24 * n) & M64,
            0x68: (R[14] - 1) & M64}
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'Fx: slot 0x%x' % o
    return None


def rg(cap, d, k):
    x, R = cap.x, d['R']
    want = {18: M64, 19: R[11], 20: 1, 21: (R[14] - 1) & M64, 22: ALLOCA, 24: ALLOCA + 8,
            26: (R[15] + 24 * k) & M64, 27: k + (1 if 'sc-rg-k' in MUT else 0)}
    for i, v in want.items():
        if x[i] != v:
            return 'Rg: x%d' % i
    return None


def pt_ok(cap, d, k, rnd):
    sp = cap.x[2]
    Q = cap.peek(sp + 0x60)
    if cap.peek(sp + 0x90) != Q or cap.peek(sp + 0x88) != d['n']:
        return 'Pt: 0x90 or 0x88', None
    pt = rnd['pt']
    if len(pt) != k:
        return 'Pt: the point\'s length', None
    if [(cap.peek(Q + 16 * i), cap.peek(Q + 16 * i + 8)) for i in range(k)] != pt:
        return 'Pt: the point\'s limbs', None
    z = align_size(16 * d['n'])
    if not (BOT <= Q and Q + z <= TOP and Q % 8 == 0):
        return 'Pt: InHeapB', None
    if d['live0'].get(Q) == z:
        return 'Pt: the point\'s block is an entry block', None
    return None, (Q, z)


def tr(cap, d, t):
    a = d['R'][11]
    got = read_transcript(cap, a)
    for k in ('proof', 'off', 'opening', 'checked'):
        if got[k] != t[k]:
            return 'Tr: %s' % k
    if not sponge_eq(cap, a, t['sponge']):
        return 'Tr: sponge'
    if any(cap.get_bytes(b, len(z)) != z for b, z in d['pbytes']):
        return 'Tr: the proof changed'
    return None


def live_now(cap):
    return {b: v[0] for b, v in cap.live.items()}


def hp(cap, d, pb):
    want = dict(d['live0'])
    want[pb[0]] = pb[1]
    if live_now(cap) != want:
        return 'Hp: the blocks in use are not the entry\'s and the point\'s'
    lim = d['tau'] + d['D'] - (8 if 'sc-hp-top' in MUT else 0)
    return None if cap.hi <= lim else 'Hp: the top above tau + D'


def poly_ok(cap, d, poly):
    """`Poly`: `EVecAtH` at `0xa0`; the buffer `bp` it owns."""
    sp = cap.x[2]
    cp, ptr, ln = cap.peek(sp + 0xa0), cap.peek(sp + 0xa8), cap.peek(sp + 0xb0)
    if ln != len(poly) or cp < ln or ptr + 16 * cp >= 1 << 64:
        return 'Poly: header', None
    if [(cap.peek(ptr + 16 * i), cap.peek(ptr + 16 * i + 8)) for i in range(ln)] != poly:
        return 'Poly: limbs', None
    return None, ([] if cp == 0 else [(ptr, align_size(16 * cp))])


def hpp(cap, d, pb, bp):
    base = dict(d['live0'])
    base[pb[0]] = pb[1]
    want = dict(base)
    for b, z in bp:
        if b in base:
            return 'HpP: the polynomial\'s block not fresh'
        want[b] = z
    if live_now(cap) != want:
        return 'HpP: the blocks in use are not the entry\'s, the point\'s and the polynomial\'s'
    if any(b + z > d['tau'] + d['D'] for b, z in base.items()):
        return 'HpP: a block ends above tau + D'
    return None


def visit(d, name):
    v = d['v'].get(name, 0)
    d['v'][name] = v + 1
    return v


def loop(cap, f, cc, d, k):
    """`Loop` and the round's Model state; returns `(failure, round, point block)`."""
    if not 0 <= k < d['n']:
        return 'k %d not below n %d' % (k, d['n']), None, None
    if k >= len(d['rounds']):
        return 'Acc: the Model fails before round %d' % k, None, None
    rnd = d['rounds'][k]
    r = fr(cap, f, cc, d) or eqs_ok(cap, d) or fx(cap, d) or rg(cap, d, k)
    if r:
        return r, None, None
    r, pb = pt_ok(cap, d, k, rnd)
    return r, rnd, pb


def cut_rd(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no SumcheckScC snapshot'
    k = visit(d, 'rd')
    d['v']['cur'] = k
    r, rnd, pb = loop(cap, f, cc, d, k)
    if r:
        return 'Rd %d: %s' % (k, r)
    r = hp(cap, d, pb) or tr(cap, d, rnd['t'])
    if r:
        return 'Rd %d: %s' % (k, r)
    c = rnd['c']
    if 'sc-acc-claim' in MUT:
        c = (c[0] ^ 1, c[1])
    sp = cap.x[2]
    return None if (cap.peek(sp + 0x78), cap.peek(sp + 0x80)) == c else 'Rd %d: the claim at 0x78' % k


def cut_poly(name):
    def pred(cap):
        f, cc, d = ctx(cap)
        if d is None:
            return 'no SumcheckScC snapshot'
        k = d['v'].get('cur', -1)
        if visit(d, name + str(k)):
            return '%s %d visited twice' % (name, k)
        r, rnd, pb = loop(cap, f, cc, d, k)
        if r:
            return '%s %d: %s' % (name, k, r)
        if 'poly' not in rnd:
            return '%s %d: Msg: the Model fails before the grind' % (name, k)
        if name == 'Smp':
            if 't3' not in rnd:
                return 'Smp %d: the Model\'s grind fails' % k
            t = rnd['t3']
        else:
            t = rnd['t2']
        poly = rnd['poly']
        if 'sc-smp-poly' in MUT and name == 'Smp':
            poly = [(poly[0][0] ^ 1, poly[0][1])] + poly[1:]
        r, bp = poly_ok(cap, d, poly)
        r = r or hpp(cap, d, pb, bp) or tr(cap, d, t)
        if r:
            return '%s %d: %s' % (name, k, r)
        if name == 'Gd' and cap.x[14] != rnd['numer'] + (1 if 'gd-numer' in MUT else 0):
            return 'Gd %d: a4 the numerator' % k
        if name == 'Gd' and not rnd['numer'] >= 2:
            return 'Gd %d: the numerator below 2' % k
        if name == 'Gd0' and not rnd['numer'] < 2:
            return 'Gd0 %d: the numerator not below 2' % k
        return None
    return pred


def err_word_ok(w):
    """`ErrWordOk`'s bound on the error word `w`."""
    return w + (29 if 'sc-err-code' in MUT else 0) < ERR_VARIANTS


def cut_er(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no SumcheckScC snapshot'
    if visit(d, 'er'):
        return 'Er visited twice'
    r = fr(cap, f, cc, d)
    if r:
        return 'Er: ' + r
    sp, x = cap.x[2], cap.x
    Q, z = cap.peek(sp + 0x90), align_size(16 * d['n'])
    if cap.peek(sp + 0x88) != d['n'] or not (BOT <= Q and Q + z <= TOP and Q % 8 == 0) or d['live0'].get(Q) == z:
        return 'Er: the point\'s block'
    r = hp(cap, d, (Q, z))
    if r:
        return 'Er: ' + r
    if cap.peek(sp) != d['R'][10] or x[22] != ALLOCA or x[24] != ALLOCA + 8:
        return 'Er: 0x0, s6 or s8'
    if d['kind'] != 'err':
        return 'Er: the Model is %s' % d['kind']
    return None if err_word_ok(x[23]) else 'Er: s7 %d not below errVariants' % x[23]


def cut_ret(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no SumcheckScC snapshot'
    if visit(d, 'ret'):
        return 'Ret visited twice'
    r = fr(cap, f, cc, d)
    if r:
        return 'Ret: ' + r
    r = cc.con.post(cc, None)
    if r:
        return 'Ret: Spec: ' + r
    now = live_now(cap)
    if any(now.get(b) != z for b, z in d['live0'].items()):
        return 'Ret: PostRel: an entry block was freed'
    new = {b: z for b, z in now.items() if b not in d['live0']}
    if sorted(new.items()) != sorted(cc.con.bufs(cc, None)):
        return 'Ret: the new blocks are not the result\'s buffer'
    if any(b + z > d['tau'] + d['D'] for b, z in new.items()):
        return 'Ret: PostRel: a new block ends above tau + D'
    if d['kind'] == 'ok':
        return None
    slot = d['R'][10]
    if cap.peek(slot) != M64 or not err_word_ok(cap.peek(slot + 8)):
        return 'Ret: ErrSlot: niche %x word %d' % (cap.peek(slot), cap.peek(slot + 8))
    return None


CUTS = {'sc-rd': (MOD, L(72), cut_rd), 'sc-gd': (MOD, L(333), cut_poly('Gd')),
        'sc-gd0': (MOD, L(212), cut_poly('Gd0')), 'sc-smp': (MOD, L(415), cut_poly('Smp')),
        'sc-er': (MOD, L(497), cut_er), 'sc-ret': (MOD, L(513), cut_ret)}
