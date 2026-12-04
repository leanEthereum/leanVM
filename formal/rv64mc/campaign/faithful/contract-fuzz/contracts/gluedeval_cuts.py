# The cut predicates of `GluedWeight::evaluate` (`Rv64mcFaithful/ProofF/Whir/GluedEval/Cuts.lean`), wave W2. Each
# `ge-*` cut checks, at every visit of its label in a `GluedEvalC` call, every conjunct of its Lean cut in the Lean's
# order against `GluedEvalC`'s snapshot `(g, x, v, fail)` and the call's entry (registers, `sp`, the blocks in use and
# `tau`, recorded at `ge-g0`), and names the first that fails:
#   `Fr`    sp, the thirteen saved registers (`FrameW` and `Static` are capture's continuous frame check)
#   `Wt`    the weight at a1 re-read equal to the snapshot's, owning the same blocks; `x` at a2 unchanged
#   `Sl`, `Mks`, `Mk`, `InvAt`, `KVecAtH`, `SubspaceAtH`, the Model terms (`tot`, `prodJ`, `qTerm`, `whatK`, the
#           inner cuts' terms of `itOf`), `Hp` (entry blocks still in use with their sizes; the blocks allocated since
#           the entry exactly the cut's own; the top at most `tau + delta`; `--bound`'s `bound_cut`), the result
# The cut's ghosts `i`, `k`, `j` are read from the state where the Lean states them as a register or slot (`x20 - x21`,
# `x13`, `0x68`, the cursors), then every conjunct naming them is checked; the inner cuts' terms are the table
# `INNER`, the same generator output (`w2parts/ge/gen.py`) as the Lean's `I1At`..`I9At`, evaluated here by a Python
# mirror of the Lean vocabulary (`cls`, `zp`, `zq`, `zm`, `sw4`, `sw2`, `shr1`, `shl1`, `hiv`, `vv`, `Model.clmulLow`,
# `Model.baseMul`). Mutations (`--mutate`, negative controls): ge-fr-off, ge-wt-len, ge-sl-8n, ge-mks-q, ge-mk-x25,
# ge-inv-next, ge-kvec-len, ge-tot-k1, ge-what-next, ge-prod-j1, ge-inner-cls, ge-own-bw, ge-delta-q, ge-gx-tag,
# ge-stop-s4 (GE1-2: the stop sites' budget inequalities), ge-cnt-j (GE1-3: the visit counters of the ghost indices).
# Standard library only.
from contracts.common import MUT, bound_cut
from contracts.t2b import alloc_p
from contracts.whir import emul, eadd, mul_ke, kmul, subspace_roots_rust, subspace_at
from llff import align_size
import f1model

GE = 'Verifier.Whir.GluedWeight.Evaluate'
GE_BASE = 0x800113e4
FRAME = 0x1c0
ALLOC = 0xa0002008
M64 = (1 << 64) - 1
ONE, ZERO = (1, 0), (0, 0)
ERR_VARIANTS = 31


def L(n):
    return GE_BASE + 4 * n


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


def _call(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'GluedEvalC' and cc.data is not None:
            return f, cc.data
    return f, None


ENTRY = {}   # id(frame) -> (live0, tau), recorded at `ge-g0`


# ---- the Lean vocabulary ----
def mask(i):
    return (0x1111111111111111 << i) & M64


def clmul_low(a, b):
    """`Model.clmulLow`: the four classes' products, as the Rust writes it."""
    x = [a & mask(i) for i in range(4)]
    y = [b & mask(i) for i in range(4)]
    m = lambda u, v: (u * v) & M64
    z0 = m(x[0], y[0]) ^ m(x[1], y[3]) ^ m(x[2], y[2]) ^ m(x[3], y[1])
    z1 = m(x[0], y[1]) ^ m(x[1], y[0]) ^ m(x[2], y[3]) ^ m(x[3], y[2])
    z2 = m(x[0], y[2]) ^ m(x[1], y[1]) ^ m(x[2], y[0]) ^ m(x[3], y[3])
    z3 = m(x[0], y[3]) ^ m(x[1], y[2]) ^ m(x[2], y[1]) ^ m(x[3], y[0])
    return (z0 & mask(0)) | (z1 & mask(1)) | (z2 & mask(2)) | (z3 & mask(3))


def rev(a):
    return int('{:064b}'.format(a)[::-1], 2)


def base_mul(a, b):
    """`Model.baseMul = reduce ∘ clmul`, `clmul`'s high word `hiv`."""
    lo, hi = clmul_low(a, b), hiv(a, b)
    v = vv(a, b)
    return lo ^ v ^ ((v << 1) & M64) ^ ((v << 3) & M64) ^ ((v << 4) & M64)


def cls(a, i):
    return a & mask(i)


def tm(a, b, k, i):
    return (cls(a, i) * cls(b, (k + 4 - i) % 4)) & M64


def zp(a, b, k, q):
    r = tm(a, b, k, 0)
    for t in range(1, q + 1):
        r ^= tm(a, b, k, t)
    return r


def zq(a, b, k, i, j):
    return tm(a, b, k, i) ^ tm(a, b, k, j)


def zm(a, b, k):
    return zp(a, b, k, 3) & mask(k)


def bswap(x):
    return int.from_bytes(x.to_bytes(8, 'little'), 'big')


def swap_bits(k, m, x):
    return ((x >> k) & m) | (((x & m) << k) & M64)


def sw4(x):
    return swap_bits(4, 0x0f0f0f0f0f0f0f0f, bswap(x))


def sw2(x):
    return swap_bits(2, 0x3333333333333333, sw4(x))


def shr1(x):
    return (sw2(x) >> 1) & 0x5555555555555555


def shl1(x):
    return ((sw2(x) & 0x5555555555555555) << 1) & M64


def hiv(a, b):
    return rev(clmul_low(rev(a), rev(b))) >> 1


def vv(a, b):
    h = hiv(a, b)
    return h ^ (h >> 63 ^ h >> 61 ^ h >> 60)


# ---- the Model terms (`Cuts.lean`'s `stepF`, `qTerm`, `tot`, `whatK`, `prodJ`, `qδ`, `itOf`) ----
def step_f(p, cv):
    c, v = cv
    return emul(p, eadd(ONE, mul_ke(c, 1 ^ v)))


_MEMO = {}


def memo(fn):
    """A pure Model function cached on its arguments (the mutations are fixed for a run)."""
    def g(*a):
        k = (fn.__name__,) + tuple(tuple(x) if isinstance(x, list) else x for x in a)
        if k not in _MEMO:
            if len(_MEMO) > 200000:
                _MEMO.clear()
            _MEMO[k] = fn(*a)
        return _MEMO[k]
    return g


@memo
def sub_new(ml):
    roots = subspace_roots_rust(ml)
    return None if roots is None else (roots, [f1model.kinv(r) for r in roots])


def what_k(s, qs, k):
    return _what_k(tuple(map(tuple, s)), tuple(qs), k)


@memo
def _what_k(s, qs, k):
    if 'ge-what-next' in MUT:
        k += 1
    return subspace_at(s[0], s[1], qs[k] if k < len(qs) else 0)


def q_term(s, x, w, q):
    return _q_term(tuple(map(tuple, s)), tuple(x), w, q)


@memo
def _q_term(s, x, w, q):
    p = w
    for cv in zip(x, subspace_at(s[0], s[1], q)):
        p = step_f(p, cv)
    return p


def tot(s, x, qw, qs, k):
    if 'ge-tot-k1' in MUT:
        k += 1
    return _tot(tuple(map(tuple, s)), tuple(x), tuple(qw), tuple(qs), k)


@memo
def _tot(s, x, qw, qs, k):
    if k == 0:
        return ZERO
    pairs = list(zip(qw, qs))
    prev = _tot(s, x, qw, qs, k - 1)
    return eadd(prev, q_term(s, x, *pairs[k - 1])) if k <= len(pairs) else prev


def prod_j(s, x, qw, qs, k, j):
    if 'ge-prod-j1' in MUT:
        j += 1
    return _prod_j(tuple(map(tuple, s)), tuple(x), qw[k] if k < len(qw) else ZERO, tuple(what_k(s, qs, k)), j)


@memo
def _prod_j(s, x, w, wk, j):
    if j == 0:
        return w
    cv = list(zip(x, wk))
    prev = _prod_j(s, x, w, wk, j - 1)
    return step_f(prev, cv[j - 1]) if j <= len(cv) else prev


def q_delta(ml, n, k):
    if 'ge-delta-q' in MUT:
        k = 0
    return (48 * ml + 128) + alloc_p(8 * n) + k * alloc_p(8 * n)


def glued_p(g, x):
    if g[0] == 'ood':
        return 0
    _, ml, qs, qw = g
    return q_delta(ml, len(subspace_roots_rust(ml)), min(len(qs), len(qw))) if ml == len(x) else 0


class It:
    def __init__(self, s, x, qw, qs, k, j):
        self.c0, self.c1 = x[j] if j < len(x) else ZERO
        wk = what_k(s, qs, k)
        self.w = wk[j] if j < len(wk) else 0
        self.p0, self.p1 = prod_j(s, x, qw, qs, k, j)
        self.k = self.w ^ 1
        self.f0 = 1 ^ base_mul(self.c0, self.k)
        self.f1 = base_mul(self.c1, self.k)


# ---- the components ----
def sp_(cap):
    return cap.x[2]


def at(cap, o):
    return cap.peek(sp_(cap) + o)


def fr(cap, f):
    need(cap.x[2] == (f.sp - FRAME) & M64, 'Fr: sp')
    saved = [(0x1b8, 1), (0x1b0, 8), (0x1a8, 9)] + [(0x1a0 - 8 * t, 18 + t) for t in range(10)]
    if 'ge-fr-off' in MUT:
        saved[3] = (0x1a8, 18)
    for o, r in saved:
        need(at(cap, o) == f.regs[r], 'Fr: saved x%d at %x' % (r, o))


def wt(cap, f, g, x, gb):
    from contracts import whir2
    g2, gb2 = whir2.read_glued_weight(cap, f.regs[11])
    want = g if 'ge-wt-len' not in MUT or g[0] == 'ood' else (g[0], g[1], list(g[2]) + [0], g[3])
    need(g2 == want, 'Wt: GluedWeightAtH (the weight at a1)')
    need(sorted(gb2) == sorted(gb), 'Wt: GluedWeightAtH (its blocks)')
    need(whir2.eslice(cap, f.regs[12], len(x)) == list(x), 'Wt: EListAtH (x at a2)')


def buf(cap, ptr, n, what):
    """`BufH ptr n bs`, the block in use with its `alignSize` (with `Hp`), and the `< 2^64` bound."""
    need(ptr + n < 1 << 64, '%s: ptr + size < 2^64' % what)
    if n == 0:
        return []
    need(cap.live.get(ptr, (None,))[0] == align_size(n), '%s: BufH (buffer not a block in use)' % what)
    return [ptr]


def kvec(cap, o, ks, what):
    """`KVecAtH` at `sp + o`: capacity at least the length, the buffer (`BufH`), the length, the words."""
    capn, ptr, ln = at(cap, o), at(cap, o + 8), at(cap, o + 16)
    off = 1 if 'ge-kvec-len' in MUT else 0
    need(ln == len(ks) + off and len(ks) <= capn, '%s: KVecAtH length or capacity' % what)
    bl = buf(cap, ptr, 8 * capn, what)
    for t, v in enumerate(ks):
        need(cap.peek(ptr + 8 * t) == v, '%s: KVecAtH word %d' % (what, t))
    return bl


def sl(cap, f, n):
    R = f.regs
    need(at(cap, 0x18) == R[10], 'Sl: 0x18 = a0')
    need(at(cap, 0x58) == cap.peek(R[11] + 8) and at(cap, 0x50) == cap.peek(R[11] + 0x20), 'Sl: 0x58, 0x50')
    need(at(cap, 0x38) == ALLOC, 'Sl: 0x38 = the allocator static')
    need(at(cap, 0x20) == n and at(cap, 0x10) == 8 * n + (8 if 'ge-sl-8n' in MUT else 0), 'Sl: 0x20 = n, 0x10 = 8 n')


MKS = [(0xe0, 0x8888888888888888), (0xf8, 0x4444444444444444), (0xf0, 0x2222222222222222),
       (0xe8, 0x1111111111111111), (0xd0, 0xff000000), (0xd8, 0x0f0f0f0f0f0f0f0f), (0x108, 0x3333333333333333),
       (0x100, 0xff00), (0x80, 0x55555555)]


def mks(cap, f, q):
    R = f.regs
    for o, v in MKS:
        need(at(cap, o) == v, 'Mks: %x' % o)
    need(at(cap, 0x28) == ALLOC + 8 and at(cap, 0x30) == (R[12] + 8) & M64 and at(cap, 0x48) == R[13],
         'Mks: 0x28, 0x30, 0x48')
    need(at(cap, 0x40) == q + (1 if 'ge-mks-q' in MUT else 0), 'Mks: 0x40 = q')


MK = [(8, 0xff0000), (18, 0x8888888888888888), (19, 0x1111111111111111), (20, 0x2222222222222222),
      (21, 0xff000000), (22, 0x4444444444444444), (25, 0x0f0f0f0f0f0f0f0f)]


def mk(cap):
    for r, v in MK:
        if r == 25 and 'ge-mk-x25' in MUT:
            v = 0xf0f0f0f0f0f0f0f0
        need(cap.x[r] == v, 'Mk: x%d' % r)


def inv_at(cap, ptr, roots, i):
    n = len(roots)
    bl = buf(cap, ptr, 8 * n, 'InvAt')
    for t in range(min(i, n)):
        r = roots[t + 1] if 'ge-inv-next' in MUT and t + 1 < n else roots[t]
        need(cap.peek(ptr + 8 * t) == f1model.kinv(r), 'InvAt: word %d' % t)
    return bl


def hp(cap, f, own, delta):
    live0, tau = ENTRY[id(f)]
    live = cap.live
    for b, (z, _q) in live0.items():
        need(b in live and live[b][0] == z, 'Hp: an entry block freed or changed')
    mine = set(b for b in live if b not in live0)
    need(len(own) == len(set(own)), 'Hp: a block listed twice')
    if 'ge-own-bw' in MUT and len(own) == 3:
        own = own[:2]
    need(mine == set(own), 'Hp: own blocks differ (extra %s, missing %s)' % (
        [hex(b) for b in sorted(mine - set(own))], [hex(b) for b in sorted(set(own) - mine)]))
    need(cap.hi <= tau + delta, 'Hp: top %d above tau + delta %d' % (cap.hi - tau, delta))
    r = bound_cut(cap, tau + delta)
    need(r is None, 'Hp: %s' % r)


def ereg(cap, lo, hi, e, what):
    need((cap.x[lo], cap.x[hi]) == tuple(e), '%s in x%d, x%d' % (what, lo, hi))


def eslot(cap, lo, hi, e, what):
    need((at(cap, lo), at(cap, hi)) == tuple(e), '%s at %x, %x' % (what, lo, hi))


def queries(g, x, what):
    need(g[0] == 'queries', '%s: g = .queries' % what)
    _, ml, qs, qw = g
    need(ml == len(x), '%s: ml = |x|' % what)
    return ml, list(qs), [tuple(w) for w in qw]


def pf(cap, f, d, what):
    g, x, gb = d
    fr(cap, f)
    wt(cap, f, g, x, gb)
    ml, qs, qw = queries(g, x, what)
    roots = subspace_roots_rust(ml)
    need(roots is not None, '%s: subspaceRootsRust ml = some roots' % what)
    sl(cap, f, len(roots))
    bR = kvec(cap, 0x140, roots, '%s: roots at 0x140' % what)
    R = f.regs
    need(cap.x[8] == len(qs) and cap.x[9] == R[12] and cap.x[26] == len(qw) and cap.x[27] == R[13],
         '%s: x8, x9, x26, x27' % what)
    return ml, qs, qw, roots, bR


def qf0(cap, f, d, what):
    g, x, gb = d
    fr(cap, f)
    wt(cap, f, g, x, gb)
    ml, qs, qw = queries(g, x, what)
    s = sub_new(ml)
    need(s is not None, '%s: SubspaceRust.new ml = some s' % what)
    n = len(s[0])
    sl(cap, f, n)
    bR = kvec(cap, 0x110, s[0], '%s: SubspaceAtH roots' % what)
    bI = kvec(cap, 0x128, s[1], '%s: SubspaceAtH inverses' % what)
    need(at(cap, 0x128) == n and at(cap, 0x8) == at(cap, 0x130), '%s: 0x128 = n, 0x8 = 0x130' % what)
    return ml, qs, qw, s, bR, bI


def qf(cap, f, d, what):
    r = qf0(cap, f, d, what)
    mks(cap, f, min(len(r[2]), len(r[1])))
    return r


def if_(cap, f, d, k, j, what):
    ml, qs, qw, s, bR, bI = qf(cap, f, d, what)
    x = d[1]
    q = min(len(qw), len(qs))
    wk = what_k(s, qs, k)
    need(k < q, '%s: k < q' % what)
    need(j < min(len(x), len(wk)), '%s: j < min |x| |whatK|' % what)
    need(at(cap, 0x68) == k, '%s: 0x68 = k' % what)
    eslot(cap, 0x70, 0x78, tot(s, x, qw, qs, k), '%s: tot k' % what)
    bW = kvec(cap, 0x140, wk, '%s: whatK at 0x140' % what)
    need(at(cap, 0x60) == at(cap, 0x148), '%s: 0x60 = 0x148' % what)
    need(at(cap, 0x88) == (at(cap, 0x148) + 8 * min(len(x), len(wk))) & M64, '%s: 0x88' % what)
    hp(cap, f, bR + bI + bW, q_delta(ml, len(s[0]), k + 1))
    return ml, qs, qw, s


# ---- the visit counters (GE1-3): the ghost indices counted, independently of the words that pin them ----
CNT = {}   # id(frame) -> {'g2': G2 visits, 'g4': G4 visits, 'in': visits of each inner cut since the last G4}
CUR = [None]


def cnt(f):
    return CNT[id(f)]


def want_i(f, i, what):
    need(i == cnt(f)['g2'] - 1, '%s: i = %d but G2 visit %d' % (what, i, cnt(f)['g2'] - 1))


def want_k(f, k, what):
    need(k == cnt(f)['g4'] - 1, '%s: k = %d but query visit %d' % (what, k, cnt(f)['g4'] - 1))


def want_j(f, j, what):
    c = cnt(f)['in'][CUR[0]] - 1 + (1 if 'ge-cnt-j' in MUT else 0)
    need(j == c, '%s: j = %d but visit %d of %s since G4' % (what, j, c, CUR[0]))


def count(f, name):
    if name == 'ge-g0':
        import collections
        CNT[id(f)] = {'g2': 0, 'g4': 0, 'in': collections.Counter()}
    elif id(f) not in CNT:
        return
    c = CNT[id(f)]
    if name == 'ge-g2':
        c['g2'] += 1
    elif name == 'ge-g4':
        c['g4'] += 1
        c['in'].clear()
    else:
        c['in'][name] += 1


# ---- the stop sites' budget inequalities (GE1-2), from the cut's stated facts ----
def roots_p(ml):
    return 48 * ml + 128


def stop_s0_s1(g, x):
    """At G0, for the path that calls `subspace_roots(ml)` (`Queries`, `ml = |x|`): s0's `rootsP ml <= gluedP` and s1's
    `rootsP ml + allocP (8 n) = qδ ml n 0 <= gluedP`, `n = rootsLen ml`."""
    if g[0] != 'queries' or g[1] != len(x):
        return
    ml, gp = g[1], glued_p(g, x)
    n = len(subspace_roots_rust(ml))
    need(roots_p(ml) <= gp, 'stop s0: rootsP ml <= gluedP')
    need(roots_p(ml) + alloc_p(8 * n) == q_delta(ml, n, 0) and q_delta(ml, n, 0) <= gp,
         'stop s1: rootsP ml + allocP (8 n) = qδ 0 <= gluedP')


def stop_s4(g, x, ml, n, k, q):
    """At G4 (`k < q`): s4's `qδ k + atP = qδ (k + 1) <= gluedP`, `atP = abuf (8 n) = allocP (8 n)`."""
    at_p = align_size(8 * n) if n else 0
    if 'ge-stop-s4' in MUT:
        at_p += 8 * n
    need(q_delta(ml, n, k) + at_p == q_delta(ml, n, k + 1) and q_delta(ml, n, k + 1) <= glued_p(g, x),
         'stop s4: qδ k + atP = qδ (k + 1) <= gluedP')


# ---- the cuts ----
def cut_g0(cap, f, d):
    ENTRY[id(f)] = (dict(cap.live), f.tau)
    g, x, gb = d
    stop_s0_s1(g, x)
    need(list(cap.x) == list(f.regs), 'G0At: r = regs')
    from contracts import whir2
    g2, gb2 = whir2.read_glued_weight(cap, f.regs[11])
    need(sorted(gb2) == sorted(gb), 'G0At: GluedWeightAtH blocks')
    for b, z in gb:
        need(cap.live.get(b, (None,))[0] == z, 'G0At: a weight block not in use')
    need(cap.hi <= f.tau, 'G0At: hi <= tau')


def cut_g2(cap, f, d):
    ml, qs, qw, roots, bR = pf(cap, f, d, 'G2At')
    need((cap.x[20] - cap.x[21]) & M64 < 1 << 40 and (cap.x[20] - cap.x[21]) % 8 == 0, 'G2At: x20 - x21')
    i = ((cap.x[20] - cap.x[21]) & M64) // 8
    n = len(roots)
    need(i < n, 'G2At: i < n')
    want_i(f, i, 'G2At')
    bI = inv_at(cap, cap.x[21], roots, i)
    need(cap.x[18] == (at(cap, 0x148) + 8 * i) & M64 and cap.x[19] == (at(cap, 0x148) + 8 * n) & M64,
         'G2At: x18, x19')
    hp(cap, f, bR + bI, q_delta(ml, n, 0))


def cut_g3(cap, f, d):
    ml, qs, qw, roots, bR = pf(cap, f, d, 'G3At')
    bI = inv_at(cap, cap.x[13], roots, len(roots))
    need(roots or cap.x[13] == 8, 'G3At: roots = [] -> x13 = 8')
    hp(cap, f, bR + bI, q_delta(ml, len(roots), 0))


def cut_g4(cap, f, d):
    ml, qs, qw, s, bR, bI = qf(cap, f, d, 'G4At')
    mk(cap)
    k = cap.x[13]
    need(k < min(len(qw), len(qs)), 'G4At: k < q')
    want_k(f, k, 'G4At')
    stop_s4(d[0], d[1], ml, len(s[0]), k, min(len(qw), len(qs)))
    ereg(cap, 15, 14, tot(s, d[1], qw, qs, k), 'G4At: tot k')
    need(cap.x[27] == f.regs[13], 'G4At: x27 = a3')
    hp(cap, f, bR + bI, q_delta(ml, len(s[0]), k))


def kj_from(cap, cur, what):
    k = at(cap, 0x68)
    off = (cur - at(cap, 0x60)) & M64
    need(off % 8 == 0 and off < 1 << 40, '%s: the what cursor' % what)
    return k, off // 8


def kj_counted(cap, f, cur, what):
    k, j = kj_from(cap, cur, what)
    want_k(f, k, what)
    want_j(f, j, what)
    return k, j


def cut_g5(cap, f, d):
    k, j = kj_counted(cap, f, cap.x[11], 'G5At')
    ml, qs, qw, s = if_(cap, f, d, k, j, 'G5At')
    mk(cap)
    need(cap.x[12] == (f.regs[12] + 8 + 16 * j) & M64, 'G5At: x12, the point cursor')
    ereg(cap, 23, 26, prod_j(s, d[1], qw, qs, k, j), 'G5At: prodJ k j')


def ic(cap, f, d, what):
    k, j = kj_counted(cap, f, at(cap, 0xc8), what)
    ml, qs, qw, s = if_(cap, f, d, k, j, what)
    need(at(cap, 0xa8) == (f.regs[12] + 8 + 16 * j) & M64, '%s: 0xa8, the point cursor' % what)
    return It(s, d[1], qw, qs, k, j)


INNER = {
    'I1': [('x1', 'cls(T.c0, 3)'), ('x5', 'T.c1'), ('x6', 'cls(T.k, 3)'), ('x7', '(cls(T.c0, 2) * cls(T.k, 1) & M64)'),
           ('x13', 'rev(T.c0)'), ('x15', '0x5555555555555555'), ('x16', 'cls(T.k, 0)'), ('x17', 'cls(T.k, 2)'),
           ('x18', '0x8888888888888888'), ('x26', 'zp(T.c0, T.k, 3, 1)'), ('x30', 'rev(T.k)'),
           ('0x90', 'zp(T.c0, T.k, 1, 3)'), ('0x98', 'zp(T.c0, T.k, 0, 3)'), ('0xa0', 'zp(T.c0, T.k, 2, 3)'),
           ('0xb0', 'T.p1'), ('0xb8', 'cls(T.k, 1)'), ('0xc0', 'T.p0')],
    'I2': [('x5', 'T.c1'), ('x6', 'cls(T.k, 3)'), ('x10', 'vv(T.c0, T.k)'), ('x11', 'clmul_low(T.c0, T.k)'),
           ('x15', '0x5555555555555555'), ('x16', 'cls(T.k, 0)'), ('x17', 'cls(T.k, 2)'), ('x28', 'cls(rev(T.k), 0)'),
           ('x29', 'cls(rev(T.k), 1)'), ('x30', 'cls(rev(T.k), 3)'), ('x31', 'cls(rev(T.k), 2)'), ('0xb0', 'T.p1'),
           ('0xb8', 'cls(T.k, 1)'), ('0xc0', 'T.p0')],
    'I3': [('x7', 'base_mul(T.c0, T.k)'), ('x10', 'zp(T.c1, T.k, 1, 3)'), ('x11', 'zp(T.c1, T.k, 3, 3)'),
           ('x12', 'zp(T.c1, T.k, 2, 3)'), ('x13', 'clmul_low(rev(T.c1), rev(T.k))'), ('x14', 'zp(T.c1, T.k, 0, 3)'),
           ('x15', '0x5555555555555555'), ('0xb0', 'T.p1'), ('0xc0', 'T.p0')],
    'I4': [('x5', 'zp(T.p0, T.f0, 3, 2)'), ('x7', 'base_mul(T.c0, T.k)'), ('x10', 'zp(T.p0, T.f0, 2, 3)'),
           ('x11', 'zp(T.p0, T.f0, 1, 3)'), ('x12', '(cls(T.p0, 3) * cls(T.f0, 0) & M64)'),
           ('x13', 'zp(T.p0, T.f0, 0, 3)'), ('x14', 'sw4(T.p0)'), ('x15', '0x5555555555555555'), ('x16', 'T.f0'),
           ('x17', 'base_mul(T.c1, T.k)'), ('0xb0', 'T.p1'), ('0xc0', 'T.p0')],
    'I5': [('x10', 'zm(T.p0, T.f0, 2)'), ('x11', 'zm(T.p0, T.f0, 1)'), ('x12', 'zp(T.p0, T.f0, 3, 3)'),
           ('x13', 'zm(T.p0, T.f0, 0)'), ('x14', 'clmul_low(rev(T.p0), rev(T.f0))'), ('x15', '0x5555555555555555'),
           ('x16', 'T.f0'), ('x17', 'base_mul(T.c1, T.k)'), ('0xb0', 'T.p1'), ('0xc0', 'T.p0')],
    'I6': [('x5', 'T.p1'), ('x6', 'zp(T.p1, T.f1, 0, 3)'), ('x7', 'zp(T.p1, T.f1, 3, 1)'),
           ('x10', 'zp(T.p1, T.f1, 2, 3)'), ('x11', 'zp(T.p1, T.f1, 1, 3)'), ('x12', 'zq(T.p1, T.f1, 3, 2, 3)'),
           ('x13', 'sw2(T.p1)'), ('x15', '0x5555555555555555'), ('x16', 'T.f0'), ('x17', 'base_mul(T.c1, T.k)'),
           ('0xa0', 'rev(clmul_low(rev(T.p0), rev(T.f0)))'), ('0xb8', 'clmul_low(T.p0, T.f0)'), ('0xc0', 'T.p0')],
    'I7': [('x5', 'T.p1'), ('x10', 'zp(T.p1, T.f1, 2, 3)'), ('x11', '(zm(T.p1, T.f1, 0) | zm(T.p1, T.f1, 1))'),
           ('x12', 'zp(T.p1, T.f1, 3, 3)'), ('x13', 'clmul_low(rev(T.p1), rev(T.f1))'), ('x15', '0x5555555555555555'),
           ('x16', 'T.f0'), ('x17', 'base_mul(T.c1, T.k)'), ('0xa0', 'rev(clmul_low(rev(T.p0), rev(T.f0)))'),
           ('0xb8', 'clmul_low(T.p0, T.f0)'), ('0xc0', 'T.p0')],
    'I8': [('x5', 'clmul_low(T.p1, T.f1)'), ('x6', 'zm(T.p1, T.f1, 3)'), ('x7', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 0, 3)'),
           ('x12', 'sw2(T.p0 ^ T.p1)'), ('x14', 'sw2(clmul_low(rev(T.p1), rev(T.f1)))'), ('x15', '0x5555555555555555'),
           ('x17', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 2, 3)'), ('x28', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 3, 3)'),
           ('x29', 'T.f0 ^ T.f1'), ('x30', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 1, 3)'),
           ('0xa0', 'rev(clmul_low(rev(T.p0), rev(T.f0)))'), ('0xb8', 'clmul_low(T.p0, T.f0)')],
    'I9': [('x5', 'clmul_low(T.p1, T.f1)'), ('x6', 'zm(T.p1, T.f1, 3)'), ('x8', '0xff0000'),
           ('x9', '0x3333333333333333'), ('x10', 'clmul_low(rev(T.p0 ^ T.p1), rev(T.f0 ^ T.f1))'),
           ('x11', 'shl1(clmul_low(rev(T.p1), rev(T.f1)))'), ('x12', 'hiv(T.p0, T.f0)'),
           ('x13', '(zm(T.p0 ^ T.p1, T.f0 ^ T.f1, 0) | zm(T.p0 ^ T.p1, T.f0 ^ T.f1, 1))'),
           ('x15', '0x5555555555555555'), ('x16', 'shr1(clmul_low(rev(T.p1), rev(T.f1)))'),
           ('x17', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 2, 3)'), ('x18', '0x8888888888888888'),
           ('x19', '0x1111111111111111'), ('x20', '0x2222222222222222'), ('x21', '0xff000000'),
           ('x22', '0x4444444444444444'), ('x24', '0xff00'), ('x25', '0xf0f0f0f0f0f0f0f'),
           ('x28', 'zp(T.p0 ^ T.p1, T.f0 ^ T.f1, 3, 3)'), ('0xb8', 'clmul_low(T.p0, T.f0)')]}

_ENV = dict(cls=cls, zp=zp, zq=zq, zm=zm, rev=rev, sw4=sw4, sw2=sw2, shr1=shr1, shl1=shl1, hiv=hiv, vv=vv,
            clmul_low=clmul_low, base_mul=base_mul, M64=M64)
_CODE = {n: [(w, compile(e, '<%s %s>' % (n, w), 'eval')) for w, e in lst] for n, lst in INNER.items()}


def inner(n):
    def cut(cap, f, d):
        T = ic(cap, f, d, n + 'At')
        for w, code in _CODE[n]:
            v = eval(code, dict(_ENV, T=T)) & M64
            if n == 'I4' and w == 'x12' and 'ge-inner-cls' in MUT:
                v = (cls(T.p0, 2) * cls(T.f0, 0)) & M64
            got = cap.x[int(w[1:])] if w[0] == 'x' else at(cap, int(w, 16))
            need(got == v, '%sAt: %s' % (n, w))
    return cut


def g78(cap, f, d, what, with_w):
    ml, qs, qw, s, bR, bI = qf(cap, f, d, what)
    x = d[1]
    mk(cap)
    k = at(cap, 0x68)
    need(k < min(len(qw), len(qs)), '%s: k < q' % what)
    want_k(f, k, what)
    eslot(cap, 0x70, 0x78, tot(s, x, qw, qs, k), '%s: tot k' % what)
    bW = []
    if with_w:
        bW = kvec(cap, 0x140, what_k(s, qs, k), '%s: whatK at 0x140' % what)
        need(at(cap, 0x60) == at(cap, 0x148), '%s: 0x60 = 0x148' % what)
        need(cap.x[13] == at(cap, 0x140) and cap.x[13] != 0, '%s: x13 = the capacity, nonzero' % what)
    ereg(cap, 23, 26, q_term(s, x, qw[k], qs[k]), '%s: qTerm k' % what)
    hp(cap, f, bR + bI + bW, q_delta(ml, len(s[0]), k + 1))


def cut_g7(cap, f, d):
    g78(cap, f, d, 'G7At', True)


def cut_g8(cap, f, d):
    g78(cap, f, d, 'G8At', False)


def cut_ge(cap, f, d):
    ml, qs, qw, s, bR, bI = qf0(cap, f, d, 'GEAt')
    q = min(len(qw), len(qs))
    ereg(cap, 15, 14, tot(s, d[1], qw, qs, q), 'GEAt: tot q')
    hp(cap, f, bR + bI, q_delta(ml, len(s[0]), q))


def cut_gx(cap, f, d, v, fail):
    g, x, gb = d
    fr(cap, f)
    a = f.regs[10]
    if v is not None:
        need(cap.peek(a) == 0 and (cap.peek(a + 8), cap.peek(a + 16)) == tuple(v), 'GXAt: ResultEAtH (some v)')
    else:
        need(cap.peek(a) == (0 if 'ge-gx-tag' in MUT else 1), 'GXAt: ResultEAtH none')
        need(cap.peek(a + 8) < ERR_VARIANTS, 'GXAt: ErrWordOk')
        need(not fail, 'GXAt: not gluedFail')
    hp(cap, f, [], glued_p(g, x))


STATED = {}


class _Rec:
    """The capture state seen through a cut: records the registers and frame slots the cut reads (the words it
    states, for the liveness check)."""

    class _X:
        def __init__(self, xs, regs):
            self.xs, self.regs = xs, regs

        def __getitem__(self, i):
            self.regs.add(i)
            return self.xs[i]

        def __iter__(self):
            self.regs.update(range(32))
            return iter(self.xs)

        def __len__(self):
            return len(self.xs)

    def __init__(self, cap, regs, slots):
        self._cap, self._slots, self._sp = cap, slots, cap.x[2]
        self.x = _Rec._X(cap.x, regs)

    def peek(self, a):
        if self._sp <= a < self._sp + FRAME:
            self._slots.add(a - self._sp)
        return self._cap.peek(a)

    def __getattr__(self, k):
        return getattr(self._cap, k)


def dump_stated(path):
    import json
    with open(path, 'w') as fh:
        json.dump({k: [sorted(r), sorted(s)] for k, (r, s) in STATED.items()}, fh)


def wrap(name, body_):
    def pred(cap0):
        regs, slots = STATED.setdefault(name, (set(), set()))
        cap = _Rec(cap0, regs, slots)
        f, data = _call(cap0)
        if data is None:
            return 'no GluedEvalC snapshot'
        g, x, v, fail = data
        from contracts import whir2
        _, gb = whir2.read_glued_weight(cap0, f.regs[11]) if name == 'ge-g0' else (None, ENTRY_GB.get(id(f)))
        count(f, name)
        CUR[0] = name
        if name == 'ge-g0':
            ENTRY_GB[id(f)] = gb
        elif id(f) not in ENTRY:
            return '%s: no ge-g0 visit' % name
        try:
            if name == 'ge-gx':
                cut_gx(cap, f, (g, x, gb), v, fail)
            else:
                body_(cap, f, (g, x, gb))
        except Fail as e:
            return '%s: %s' % (name, e)
        except (KeyError, IndexError, TypeError) as e:
            return '%s: the Model record lacks a field (%r)' % (name, e)
        return None
    return pred


ENTRY_GB = {}

TABLE = [('ge-g0', 0, cut_g0), ('ge-g2', 59, cut_g2), ('ge-g3', 83, cut_g3), ('ge-g4', 158, cut_g4),
         ('ge-g5', 190, cut_g5), ('ge-i1', 318, inner('I1')), ('ge-i2', 438, inner('I2')), ('ge-i3', 575, inner('I3')),
         ('ge-i4', 721, inner('I4')), ('ge-i5', 840, inner('I5')), ('ge-i6', 977, inner('I6')),
         ('ge-i7', 1088, inner('I7')), ('ge-i8', 1221, inner('I8')), ('ge-i9', 1340, inner('I9')),
         ('ge-g7', 1437, cut_g7), ('ge-g8', 148, cut_g8), ('ge-ge', 1450, cut_ge), ('ge-gx', 1479, None)]

CUTS = {name: (GE, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
LABELS = {name: lab for name, lab, _ in TABLE}
