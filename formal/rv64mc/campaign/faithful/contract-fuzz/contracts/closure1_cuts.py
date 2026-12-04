# The cut predicates of `verify_stacked_opening`'s closure 1, `evaluate_basis`
# (`Rv64mcFaithful/ProofF/Whir/Closure1/Cuts.lean`), wave W2. Each `c1-*` cut checks, at every visit of its label in a
# `Closure1C` call, every conjunct of its Lean cut in the Lean's order against `Closure1C`'s snapshot
# `(cs, pt, basis)` and the call's entry (registers, `sp`, the claims' pointer `cp`, `scales`' header `sh`, the
# claims' blocks `cb`, `scales`, the blocks in use and `tau`, recorded at `c1-c0`), and names the first that fails:
#   `Fr`    sp, the thirteen saved registers (`FrameW` and `Static` are capture's continuous frame check)
#   `Kp`    the environment's three words; the claims re-read at `cp` equal to the snapshot's, owning `cb` (with
#           `StackClaimsSliceH`'s `cp + 80 n < 2^64`), `cb` in use at the entry and in the heap; `scales`' header words
#           and elements; the point at a1
#   `Sl`    the slots 0x8 (`wp`), 0x10, 0x18, 0x20, 0x28, 0x30, 0x38
#   `Wb`    `BufH wp (16 n)` (none for `n = 0`, else one block in use of `alignSize (16 n)` at `wp`),
#           `wp + 16 n < 2^64`, the first `|ws|` elements (`EListAtH`, its end below `2^64`)
#   the Model (`wsOf`: the first `k` claims' weights, each `some`), the registers, `k < n`
#   `Hp`    entry blocks still in use with their sizes; the blocks allocated since the entry exactly the cut's own; the
#           top at most `tau + wδ n`; `--bound`'s `bound_cut`
# The cut's ghosts are read from the state where the Lean states them as a register or slot: `k = n - x18` (CL),
# `wp` from 0x8 (CL) or `x19` (CT). Mutations (`--mutate`, negative controls, one per conjunct class):
#   c1-fr-off    Fr expects x18 saved at 0xa8          c1-kp-pt     Kp reads the point one element on
#   c1-kp-cb     Kp's claims own one block fewer        c1-sl-16n    Sl expects 0x20 = 16 n + 16
#   c1-ws-k1     wsOf of one claim more                 c1-wb-size   Wb's BufH of 16 (n + 1) bytes
#   c1-x9-off    CL expects x9 = wp + 16 k              c1-x18-k     CL expects x18 = n - k - 1
#   c1-own-drop  Hp's own blocks without the buffer     c1-delta-0   Hp's bound without the buffer (wδ = 0)
#   c1-ct-x8     CT expects x8 = n + 1                  c1-c0-hi     C0 expects hi < tau
#   c1-delta-0b  only the bound-carrying check's bound without the buffer (refuted by `--bound` alone)
# Standard library only.
from contracts.common import MUT, bound_cut, BOT, TOP
from contracts.t2b import alloc_p
from llff import align_size

C1 = 'Verifier.VerifyStackedOpening.Closure1'
C1_BASE = 0x80004b00
FRAME = 0xc0
ALLOC = 0xa0002008
M64 = (1 << 64) - 1
NICHE = 1 << 63
SCALES_MAX = 1 << 12   # longer `scales` fail `Kp` loudly rather than pass unchecked


def L(n):
    return C1_BASE + 4 * n


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


def _call(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'Closure1C' and cc.data is not None:
            return f, cc.data
    return f, None


ENTRY = {}   # id(frame) -> dict, recorded at `c1-c0`


# ---- the Model (`Cuts.lean`'s `wsOf`, `wδ`) ----
def ws_of(cs, pt, k):
    from contracts import whir2
    if 'c1-ws-k1' in MUT:
        k += 1
    ws = []
    for w, _ in cs[:k]:
        v = whir2.stack_weight_eval_r(w, pt)
        if v is None:
            return None
        ws.append(v)
    return ws


def w_delta(n):
    return 0 if 'c1-delta-0' in MUT else alloc_p(16 * n)


# ---- the components ----
def at(cap, o):
    return cap.peek(cap.x[2] + o)


def fr(cap, f):
    need(cap.x[2] == (f.sp - FRAME) & M64, 'Fr: sp')
    saved = [(0xb8, 1), (0xb0, 8), (0xa8, 9)] + [(0xa0 - 8 * t, 18 + t) for t in range(10)]
    if 'c1-fr-off' in MUT:
        saved[3] = (0xa8, 18)
    for o, r in saved:
        need(at(cap, o) == f.regs[r], 'Fr: saved x%d at %x' % (r, o))


def kp(cap, f, cs, pt):
    from contracts import whir2
    E = ENTRY[id(f)]
    R = f.regs
    env, n = R[10], len(cs)
    need(cap.peek(env) == E['cp'], 'Kp: env word 0 = cp')
    need(cap.peek(env + 8) == n, 'Kp: env word 1 = n')
    need(cap.peek(env + 16) == E['sh'], 'Kp: env word 2 = sh')
    if n:
        cp = E['cp']
        need(cp + 80 * n < 1 << 64, 'Kp: StackClaimsSliceH end below 2^64')
        cs2, cb2 = whir2.read_claims(cap, cp, n)
        need(cs2 is not None and [(w, tuple(v)) for w, v in cs2] == [(w, tuple(v)) for w, v in cs],
             'Kp: StackClaimsSliceH (the claims at cp)')
        cb = E['cb'][:-1] if 'c1-kp-cb' in MUT and E['cb'] else E['cb']
        need(sorted(cb2) == sorted(cb), 'Kp: StackClaimsSliceH (its blocks cb)')
        for b, s in E['cb']:
            need(E['live0'].get(b, (None,))[0] == s and b % 8 == 0 and BOT <= b and b + s <= TOP,
                 'Kp: a claim block not in use at the entry or not in the heap')
    sh = E['sh']
    need(cap.peek(sh + 8) == E['sp_'] and cap.peek(sh + 16) == E['sn'], "Kp: scales' header words")
    need(E['scales'] is not None, "Kp: scales too long to check (above SCALES_MAX)")
    need(E['sp_'] + 16 * E['sn'] < 1 << 64, "Kp: scales' EListAtH end below 2^64")
    need(whir2.eslice(cap, E['sp_'], E['sn']) == list(E['scales']), "Kp: scales' elements")
    pa = R[11] + (16 if 'c1-kp-pt' in MUT else 0)
    need(R[11] + 16 * len(pt) < 1 << 64, "Kp: the point's EListAtH end below 2^64")
    need(whir2.eslice(cap, pa, len(pt)) == list(pt), "Kp: the point's elements")


def sl(cap, f, n, wp):
    R = f.regs
    need(at(cap, 0x8) == wp, 'Sl: 0x8 = wp')
    need(at(cap, 0x10) == ALLOC, 'Sl: 0x10 = the allocator static')
    need(at(cap, 0x18) == R[10], 'Sl: 0x18 = a0')
    need(at(cap, 0x20) == (16 * n + (16 if 'c1-sl-16n' in MUT else 0)) & M64, 'Sl: 0x20 = 16 n')
    need(at(cap, 0x28) == n, 'Sl: 0x28 = n')
    need(at(cap, 0x30) == R[11], 'Sl: 0x30 = a1')
    need(at(cap, 0x38) == NICHE, 'Sl: 0x38 = 2^63')


def wb(cap, n, wp, ws):
    """`Wb`: `BufH wp (16 n) bW`, `wp + 16 n < 2^64`, `EListAtH wp ws`; returns `bW`."""
    sz = 16 * (n + (1 if 'c1-wb-size' in MUT else 0))
    need(wp + 16 * n < 1 << 64, 'Wb: wp + 16 n < 2^64')
    if sz == 0:
        bW = []
    else:
        need(cap.live.get(wp, (None,))[0] == align_size(sz), 'Wb: BufH (the buffer not a block in use of its size)')
        bW = [wp]
    need(wp + 16 * len(ws) < 1 << 64, 'Wb: EListAtH end below 2^64')
    for t, (lo, hi) in enumerate(ws):
        need(cap.peek(wp + 16 * t) == lo and cap.peek(wp + 16 * t + 8) == hi, 'Wb: EListAtH element %d' % t)
    return bW


def hp(cap, f, own, delta):
    E = ENTRY[id(f)]
    live0, tau = E['live0'], E['tau']
    live = cap.live
    for b, (z, _q) in live0.items():
        need(b in live and live[b][0] == z, 'Hp: an entry block freed or changed')
    mine = set(b for b in live if b not in live0)
    need(len(own) == len(set(own)), 'Hp: a block listed twice')
    if 'c1-own-drop' in MUT:
        own = []
    need(mine == set(own), 'Hp: own blocks differ (extra %s, missing %s)' % (
        [hex(b) for b in sorted(mine - set(own))], [hex(b) for b in sorted(set(own) - mine)]))
    need(cap.hi <= tau + delta, 'Hp: top %d above tau + delta %d' % (cap.hi - tau, delta))
    r = bound_cut(cap, tau + (0 if 'c1-delta-0b' in MUT else delta))
    need(r is None, 'Hp: %s' % r)


# ---- the cuts ----
def cut_c0(cap, f, d):
    from contracts import whir2
    cs, pt = d
    R = f.regs
    env = R[10]
    n = cap.peek(env + 8)
    cp, sh = cap.peek(env), cap.peek(env + 16)
    cb = whir2.read_claims(cap, cp, n)[1] if n else []
    sp_, sn = cap.peek(sh + 8), cap.peek(sh + 16)
    ENTRY[id(f)] = dict(live0=dict(cap.live), tau=f.tau, cp=cp, sh=sh, cb=cb, sp_=sp_, sn=sn,
                        scales=whir2.eslice(cap, sp_, sn) if sn <= SCALES_MAX else None)
    need(list(cap.x) == list(R), 'C0At: r = regs')
    need(len(cs) == n, 'C0At: the snapshot has n claims')
    for b, s in cb:
        need(cap.live.get(b, (None,))[0] == s and whir2.in_heap_b((b, s)), 'C0At: a claim block not in use')
    need(cap.hi < f.tau if 'c1-c0-hi' in MUT else cap.hi <= f.tau, 'C0At: hi <= tau')
    r = bound_cut(cap, f.tau)
    need(r is None, 'C0At: %s' % r)


def cut_cl(cap, f, d):
    cs, pt = d
    n = len(cs)
    R = f.regs
    fr(cap, f)
    kp(cap, f, cs, pt)
    wp = at(cap, 0x8)
    sl(cap, f, n, wp)
    x18 = cap.x[18]
    need(1 <= x18 <= n, 'CLAt: x18 = n - k with k < n')
    k = n - x18
    if 'c1-x18-k' in MUT:
        k -= 1
    need(k < n, 'CLAt: k < n')
    ws = ws_of(cs, pt, k)
    need(ws is not None, 'CLAt: wsOf cs pt k = some ws')
    bW = wb(cap, n, wp, ws)
    need(cap.x[8] == 1, 'CLAt: x8 = 1')
    need(cap.x[9] == (wp + 16 * k + (0 if 'c1-x9-off' in MUT else 8)) & M64, 'CLAt: x9 = wp + 16 k + 8')
    need(cap.x[18] == n - k, 'CLAt: x18 = n - k')
    need(cap.x[20] == R[11] and cap.x[21] == R[12], 'CLAt: x20, x21 = the point')
    need(cap.x[22] == (ENTRY[id(f)]['cp'] + 80 * k) & M64, 'CLAt: x22 = cp + 80 k')
    hp(cap, f, bW, w_delta(n))


def cut_ct(cap, f, d):
    cs, pt = d
    n = len(cs)
    R = f.regs
    fr(cap, f)
    kp(cap, f, cs, pt)
    need(at(cap, 0x20) == (16 * n) & M64, 'CTAt: 0x20 = 16 n')
    ws = ws_of(cs, pt, n)
    need(ws is not None, 'CTAt: wsOf cs pt n = some ws')
    wp = cap.x[19]
    bW = wb(cap, n, wp, ws)
    need(cap.x[8] == n + (1 if 'c1-ct-x8' in MUT else 0), 'CTAt: x8 = n')
    need(cap.x[10] == R[10], 'CTAt: x10 = a0')
    need(cap.x[18] == ALLOC, 'CTAt: x18 = the allocator static')
    hp(cap, f, bW, w_delta(n))


def wrap(name, body_):
    def pred(cap):
        f, data = _call(cap)
        if data is None:
            return 'no Closure1C snapshot'
        cs, pt, _v = data
        if name != 'c1-c0' and id(f) not in ENTRY:
            return '%s: no c1-c0 visit' % name
        try:
            body_(cap, f, (cs, pt))
        except Fail as e:
            return '%s: %s' % (name, e)
        except (KeyError, IndexError, TypeError) as e:
            return '%s: the record lacks a field (%r)' % (name, e)
        return None
    return pred


TABLE = [('c1-c0', 0, cut_c0), ('c1-cl', 59, cut_cl), ('c1-ct', 149, cut_ct)]

CUTS = {name: (C1, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
LABELS = {name: lab for name, lab, _ in TABLE}
