# The cut predicates of `RingWeight::evaluate` (`Rv64mcFaithful/ProofF/Whir/RingWeight/Cuts.lean`), wave W2. Each
# `rw-*` cut checks, at every visit of its label in a `RingEvalC` call whose `Pre` held, every conjunct of its Lean cut
# in the Lean's order against the call's snapshot (the weight `w`, the point `x`) and names the first that fails:
#   `Fr`   sp, the thirteen saved registers (`FrameW` is capture's continuous frame check; `Static`: the allocator's
#          static is the only static the function writes, and capture's frame check covers it)
#   `Hp`   the entry's blocks (recorded at C0) all still in use, unchanged; the function's own blocks exactly `own`;
#          the top at most `tau + delta`; with `--bound`, the bound-carrying mode (`bound_cut`)
#   `Bf`, `Ks`, `Mk`, `Cur`, then each cut's registers and slots
# The visit's `(k, i)` comes from the coefficient cursor (slot 0x50, or `x18` at EL) and the point cursor (`x11` at
# I0, slot 0xa8 elsewhere); the conjuncts that state those cursors then hold by the choice, and the rest pin it.
# `MUT` names a deliberate mutation (a negative control), one per conjunct class:
#   rw-fr-save     Fr reads `x9`'s save one word off
#   rw-hp-nobuf    Hp's `own` drops `buf`
#   rw-hp-low      Bf's `delta` one coordinate short
#   rw-bf-size     Bf's size slot 0x18 expects `16 (n + 1)`
#   rw-ks-frob     Ks's buffer expects `frobAt k (i + 1)`
#   rw-ks-total    Ks's total expects `passes (k + 1)`
#   rw-ks-mask     Ks's mask slot 0xd8 expects `0x2222...`
#   rw-cur-val     Cur's value expects `frobAt k (i + 1)`'s element `i`
#   rw-i0-prod     I0's product expects `prodAt k (i + 1)`
#   rw-i1-zq       I1's `x22` expects classes 0, 1 of `p0` only
#   rw-i2-net      I2's `x10` expects the byte swap alone
#   rw-i3-rev      I3's slot 0x90 expects the low product unreversed
#   rw-i4-class    I4's `x16` expects class 1
#   rw-i5-hi       I5's `x29` expects the low half
#   rw-i6-prod     I6's product expects `prodAt k i`
#   rw-x-total     X's total expects `passes (nc - 1)`
#   rw-el-cur      EL's `x18` expects `co + 16 (k + 1)`
#   rw-r-swap      R expects the limbs swapped
# Standard library only.
import functools
from contracts.common import MUT, bound_cut
from contracts.whir2 import eadd, emul, esq, ONE, ZERO
from contracts.t2b import alloc_p
from llff import align_size

RW = 'Verifier.RingSwitch.RingWeight.Evaluate'
BASE = 0x800094fc
FRAME = 0x180
ALLOC = 0xa0002008
M64 = (1 << 64) - 1


def L(n):
    return BASE + 4 * n


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


# ---- the Model ----
_KEYS = {}


def key(w, x):
    """The call's weight and point as hashable tuples (cached by the snapshot's identity)."""
    k = _KEYS.get(id(w))
    if k is None or k[0] is not w or k[1] is not x:
        k = (w, x, (tuple(map(tuple, w[0])), tuple(map(tuple, w[1])), tuple(map(tuple, x))))
        _KEYS.clear()
        _KEYS[id(w)] = k
    return k[2]


def passes(w, x, k):
    tot, fro = _passes(key(w, x), k)
    return tot, list(fro)


@functools.lru_cache(maxsize=1 << 14)
def _passes(kk, k):
    """`passes`, one coefficient's pass from `passes (k - 1)`."""
    if k == 0:
        return ZERO, kk[0]
    tot, fro = _passes(kk, k - 1)
    p, f2 = inner(kk[1][k - 1] if k - 1 < len(kk[1]) else ZERO, list(fro), kk[2])
    return eadd(tot, p), tuple(f2)


def inner(prod, vs, cs):
    """`Model.ringWeightInner`: the product and the values squared, over the shorter of the two lists."""
    out = []
    for v, c in zip(vs, cs):
        prod = emul(prod, eadd(eadd(ONE, v), c))
        out.append(esq(v))
    return prod, out


@functools.lru_cache(maxsize=1 << 16)
def _inner_at(kk, k, i):
    """`innerAt k i`, one coordinate's step from `innerAt k (i - 1)`."""
    if i == 0:
        return (kk[1][k] if k < len(kk[1]) else ZERO), ()
    p, sq = _inner_at(kk, k, i - 1)
    fro, x = _passes(kk, k)[1], kk[2]
    if i - 1 >= min(len(fro), len(x)):
        return p, sq
    v = fro[i - 1]
    return emul(p, eadd(eadd(ONE, v), x[i - 1])), sq + (esq(v),)


def inner_at(w, x, k, i):
    p, sq = _inner_at(key(w, x), k, i)
    return p, list(sq)


def prod_at(w, x, k, i):
    return inner_at(w, x, k, i)[0]


def frob_at(w, x, k, i):
    _, fro = passes(w, x, k)
    return inner_at(w, x, k, i)[1] + fro[i:]


def val_at(w, x, k, i):
    fro = passes(w, x, k)[1]
    return fro[i] if i < len(fro) else ZERO


def ch_at(x, i):
    return x[i] if i < len(x) else ZERO


def s_at(w, x, k, i):
    return eadd(eadd(ONE, val_at(w, x, k, i)), ch_at(x, i))


# ---- the carry-less pieces ----
def cm(i):
    return (0x1111111111111111 << i) & M64


def pm(a, i, b, j):
    return ((a & cm(i)) * (b & cm(j))) & M64


def zq(a, b, k, js):
    acc = 0
    for j in js:
        acc ^= pm(a, j, b, (k + 4 - j) % 4)
    return acc


def zc(a, b, k):
    return zq(a, b, k, [0, 1, 2, 3])


def clmul_low(a, b):
    return (zc(a, b, 0) & cm(0)) | (zc(a, b, 1) & cm(1)) | (zc(a, b, 2) & cm(2)) | (zc(a, b, 3) & cm(3))


def rev(v):
    return int('{:064b}'.format(v)[::-1], 2)


def bswap(v):
    return int.from_bytes(v.to_bytes(8, 'little'), 'big')


def swap_bits(k, m, v):
    return ((v >> k) & m) | (((v & m) << k) & M64)


def net2(v):
    return swap_bits(2, 0x3333333333333333, swap_bits(4, 0x0f0f0f0f0f0f0f0f, bswap(v)))


def clmul_hi(a, b):
    return rev(clmul_low(rev(a), rev(b))) >> 1


# ---- the call ----
def _call(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'RingEvalC' and cc.data is not None:
            return f, cc.data
    return f, None


class _D:
    def __init__(self, f, data):
        self.w, self.x = data[0], data[1]
        self.n, self.nc = len(self.w[0]), len(self.w[1])
        R = f.regs
        self.xp = R[11]
        self.tau = f.tau
        self.seq0 = f.seq0
        self.regs = R
        self.fid = id(f)


def at(cap, o):
    return cap.peek((cap.x[2] + o) & M64)


def fr(cap, f, d):
    sp = cap.x[2]
    need(sp == (f.sp - FRAME) & M64, 'Fr: sp')
    saved = [(0x178, 1), (0x170, 8), (0x168, 9), (0x160, 18)] + [(0x158 - 8 * k, 19 + k) for k in range(9)]
    for o, r in saved:
        oo = o + (8 if r == 9 and 'rw-fr-save' in MUT else 0)
        need(cap.peek(sp + oo) == f.regs[r], 'Fr: saved x%d at %x' % (r, o))


def hp(cap, d, own, delta, top=True):
    live = cap.live
    if live is None:
        return
    for b, z in _ENTRY.get(d.fid, {}).items():
        need(b in live and live[b][0] == z, 'Hp: an entry block freed or changed')
    mine = set(b for b, (z, q) in live.items() if q >= d.seq0)
    if 'rw-hp-nobuf' in MUT:
        own = []
    need(mine == set(b for b, _ in own), 'Hp: own blocks differ (%s vs %s)' % (sorted(map(hex, mine)),
                                                                             [hex(b) for b, _ in own]))
    for b, z in own:
        need(live[b][0] == z, 'Hp: own block size')
    if top:
        need(cap.hi <= d.tau + delta, 'Hp: top %d above tau + delta %d' % (cap.hi - d.tau, delta))
        r = bound_cut(cap, d.tau + delta)
        need(r is None, 'Hp: %s' % r)


def ring_eval_p(n):
    return alloc_p(16 * n)


def bf(cap, d):
    n = d.n
    buf = at(cap, 0x8)
    need(n > 0 and buf + 16 * n < 1 << 64, 'Bf: BufH / bound')
    need(at(cap, 0x10) == ALLOC + 8, 'Bf: 0x10')
    need(at(cap, 0x18) == 16 * (n + (1 if 'rw-bf-size' in MUT else 0)), 'Bf: 0x18')
    need(at(cap, 0x20) == ALLOC, 'Bf: 0x20')
    delta = ring_eval_p(n - (1 if 'rw-hp-low' in MUT else 0))
    hp(cap, d, [(buf, align_size(16 * n))], delta)


MASKS = [(0x58, 0x55555555), (0x68, 0xffffffff), (0x70, 0x0000ffff0000ffff), (0x78, 0x00ff00ff00ff00ff),
         (0xc0, 0xff000000), (0xc8, 0x0f0f0f0f0f0f0f0f), (0xd0, 0x1111111111111111), (0xd8, 0x4444444444444444),
         (0xe0, 0x8888888888888888), (0xe8, 0xff00), (0xf0, 0x2222222222222222)]


def ks(cap, d, k, i):
    w, x, n = d.w, d.x, d.n
    need(len(x) == n and 0 < n and k < d.nc and i < n, 'Ks: lengths, 0 < n, k < |co|, i < n')
    bf(cap, d)
    buf = at(cap, 0x8)
    fro = frob_at(w, x, k, i + (1 if 'rw-ks-frob' in MUT else 0))
    need(buf + 16 * len(fro) < 1 << 64, 'Ks: EListAtH bound')
    for j, e in enumerate(fro):
        need((cap.peek(buf + 16 * j), cap.peek(buf + 16 * j + 8)) == tuple(e), 'Ks: buf element %d' % j)
    need(at(cap, 0x28) == (buf + 8) & M64, 'Ks: 0x28')
    need(at(cap, 0x30) == (d.xp + 8) & M64, 'Ks: 0x30')
    cp = cap.peek(d.regs[10] + 32)
    need(at(cap, 0x38) == (cp + 16 * d.nc) & M64, 'Ks: 0x38')
    need(at(cap, 0x60) == (d.xp + 8 + 16 * n) & M64, 'Ks: 0x60')
    tot = passes(w, x, k + (1 if 'rw-ks-total' in MUT else 0))[0]
    need((at(cap, 0x48), at(cap, 0x40)) == tuple(tot), 'Ks: total in 0x48, 0x40')
    need(at(cap, 0x50) == (cp + 16 * k) & M64, 'Ks: 0x50')
    for o, v in MASKS:
        if o == 0xd8 and 'rw-ks-mask' in MUT:
            v = 0x2222222222222222
        need(at(cap, o) == v, 'Ks: mask at %x' % o)


def mk(cap):
    X = cap.x
    need(X[6] == 0x0f0f0f0f0f0f0f0f and X[7] == 0xff0000 and X[25] == 0x8888888888888888 and
         X[26] == 0x4444444444444444 and X[27] == 0x1111111111111111 and X[31] == 0x3333333333333333, 'Mk')


def cur(cap, d, k, i):
    buf = at(cap, 0x8)
    need(at(cap, 0xa8) == (d.xp + 8 + 16 * i) & M64, 'Cur: 0xa8')
    need(at(cap, 0xb8) == (buf + 8 + 16 * i) & M64, 'Cur: 0xb8')
    v = frob_at(d.w, d.x, k, i + 1)[i] if 'rw-cur-val' in MUT else val_at(d.w, d.x, k, i)
    need((at(cap, 0xa0), at(cap, 0xb0)) == tuple(v), 'Cur: value in 0xa0, 0xb0')


def idx(a, base, what, lim):
    q, r = divmod((a - base) & M64, 16)
    need(r == 0 and q < lim, '%s: cursor not on an element' % what)
    return q


def k_of(cap, d):
    cp = cap.peek(d.regs[10] + 32)
    return idx(at(cap, 0x50), cp, 'k', d.nc + 1)


def i_of(cap, d, a):
    return idx(a, d.xp + 8, 'i', d.n + 1)


def reg(cap, r, v, what):
    need(cap.x[r] == v & M64, '%s: x%d' % (what, r))


def slot(cap, o, v, what):
    need(at(cap, o) == v & M64, '%s: slot %x' % (what, o))


# ---- the cuts ----
_ENTRY = {}


def cut_c0(cap, f, d):
    need(list(cap.x[1:]) == list(f.regs[1:]), 'C0: registers')
    if cap.live is not None:
        _ENTRY.clear()
        _ENTRY[d.fid] = {b: z for b, (z, q) in cap.live.items()}
        hp(cap, d, [], 0)


def cut_i0(cap, f, d):
    k, i = k_of(cap, d), i_of(cap, d, cap.x[11])
    fr(cap, f, d)
    ks(cap, d, k, i)
    p = prod_at(d.w, d.x, k, i + (1 if 'rw-i0-prod' in MUT else 0))
    reg(cap, 8, p[0], 'I0'); reg(cap, 9, p[1], 'I0')
    reg(cap, 10, at(cap, 0x8) + 8 + 16 * i, 'I0'); reg(cap, 11, d.xp + 8 + 16 * i, 'I0')
    mk(cap)


def inner_pre(cap, f, d):
    k, i = k_of(cap, d), i_of(cap, d, at(cap, 0xa8))
    fr(cap, f, d)
    ks(cap, d, k, i)
    cur(cap, d, k, i)
    return k, i, prod_at(d.w, d.x, k, i), s_at(d.w, d.x, k, i)


def cut_i1(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    reg(cap, 8, p[0], 'I1'); reg(cap, 9, p[1], 'I1')
    reg(cap, 10, rev(p[0]), 'I1'); reg(cap, 13, rev(s[0]), 'I1')
    reg(cap, 18, zc(p[0], s[0], 0), 'I1'); reg(cap, 20, zc(p[0], s[0], 1), 'I1')
    reg(cap, 22, zq(p[0], s[0], 3, [0, 1] if 'rw-i1-zq' in MUT else [0, 1, 2]), 'I1')
    reg(cap, 19, zq(p[0], s[0], 3, [3]), 'I1')
    reg(cap, 24, 0x5555555555555555, 'I1'); reg(cap, 31, 0x3333333333333333, 'I1')
    slot(cap, 0x88, s[0], 'I1'); slot(cap, 0x90, zc(p[0], s[0], 2), 'I1'); slot(cap, 0x98, ch_at(d.x, i)[1], 'I1')


def cut_i2(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    reg(cap, 8, p[0], 'I2'); reg(cap, 9, p[1], 'I2')
    lo = clmul_low(rev(p[0]), rev(s[0]))
    reg(cap, 10, bswap(lo) if 'rw-i2-net' in MUT else net2(lo), 'I2')
    for r, j in ((16, 0), (17, 1), (5, 2), (6, 3)):
        reg(cap, r, p[1] & cm(j), 'I2')
    for r, j in ((7, 0), (28, 1), (29, 2), (30, 3)):
        reg(cap, r, s[1] & cm(j), 'I2')
    for r, j in ((31, 0), (18, 1), (19, 2), (20, 3)):
        reg(cap, r, zq(p[1], s[1], 0, [j]), 'I2')
    reg(cap, 21, s[1], 'I2')
    reg(cap, 23, 0x3333333333333333, 'I2'); reg(cap, 24, 0x5555555555555555, 'I2')
    slot(cap, 0x88, s[0], 'I2'); slot(cap, 0x98, clmul_low(p[0], s[0]), 'I2')


def cut_i3(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    reg(cap, 8, p[0], 'I3'); reg(cap, 9, p[1], 'I3')
    reg(cap, 13, rev(p[1]), 'I3'); reg(cap, 14, rev(s[1]), 'I3')
    reg(cap, 31, zc(p[1], s[1], 0), 'I3'); reg(cap, 18, zc(p[1], s[1], 1), 'I3'); reg(cap, 24, zc(p[1], s[1], 2), 'I3')
    reg(cap, 29, zq(p[1], s[1], 3, [0, 1]), 'I3'); reg(cap, 19, zq(p[1], s[1], 3, [2, 3]), 'I3')
    reg(cap, 21, s[1], 'I3'); reg(cap, 20, 0x5555555555555555, 'I3'); reg(cap, 23, 0x3333333333333333, 'I3')
    slot(cap, 0x88, s[0], 'I3')
    lo = clmul_low(rev(p[0]), rev(s[0]))
    slot(cap, 0x90, lo if 'rw-i3-rev' in MUT else rev(lo), 'I3')
    slot(cap, 0x98, clmul_low(p[0], s[0]), 'I3')


def cut_i4(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    ps, ss = p[0] ^ p[1], s[0] ^ s[1]
    reg(cap, 19, ps, 'I4'); reg(cap, 29, ss, 'I4')
    reg(cap, 16, ps & cm(1 if 'rw-i4-class' in MUT else 2), 'I4'); reg(cap, 22, ps & cm(3), 'I4')
    reg(cap, 14, ss & cm(0), 'I4'); reg(cap, 17, ss & cm(1), 'I4')
    reg(cap, 21, zc(ps, ss, 0), 'I4'); reg(cap, 9, zc(ps, ss, 1), 'I4'); reg(cap, 10, zq(ps, ss, 2, [0, 1]), 'I4')
    reg(cap, 1, zq(ps, ss, 2, [2]), 'I4'); reg(cap, 6, zq(ps, ss, 2, [3]), 'I4')
    reg(cap, 27, zq(ps, ss, 3, [0]), 'I4'); reg(cap, 5, zq(ps, ss, 3, [1]), 'I4')
    reg(cap, 18, net2(clmul_low(rev(p[1]), rev(s[1]))), 'I4')
    reg(cap, 20, 0x5555555555555555, 'I4'); reg(cap, 23, 0x3333333333333333, 'I4')
    slot(cap, 0x80, zc(p[1], s[1], 3) & cm(3), 'I4'); slot(cap, 0x88, clmul_low(p[1], s[1]), 'I4')
    slot(cap, 0x90, rev(clmul_low(rev(p[0]), rev(s[0]))), 'I4'); slot(cap, 0x98, clmul_low(p[0], s[0]), 'I4')


def cut_i5(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    ps, ss = p[0] ^ p[1], s[0] ^ s[1]
    for r, j in ((21, 0), (9, 1), (8, 2), (22, 3)):
        reg(cap, r, zc(ps, ss, j), 'I5')
    for r, j in ((15, 0), (16, 1), (13, 2), (11, 3)):
        reg(cap, r, zc(rev(ps), rev(ss), j), 'I5')
    reg(cap, 29, clmul_low(p[0], s[0]) if 'rw-i5-hi' in MUT else clmul_hi(p[0], s[0]), 'I5')
    reg(cap, 18, net2(clmul_low(rev(p[1]), rev(s[1]))), 'I5')
    mk(cap)
    for r, v in ((20, 0x5555555555555555), (23, 0xffffffff), (24, 0x2222222222222222), (28, 0x00ff00ff00ff00ff),
                 (30, 0xff000000)):
        reg(cap, r, v, 'I5')
    slot(cap, 0x80, zc(p[1], s[1], 3) & cm(3), 'I5'); slot(cap, 0x88, clmul_low(p[1], s[1]), 'I5')
    slot(cap, 0x98, clmul_low(p[0], s[0]), 'I5')


def cut_i6(cap, f, d):
    k, i, p, s = inner_pre(cap, f, d)
    q = prod_at(d.w, d.x, k, i + (0 if 'rw-i6-prod' in MUT else 1))
    reg(cap, 8, q[0], 'I6'); reg(cap, 9, q[1], 'I6')
    v = val_at(d.w, d.x, k, i)
    reg(cap, 13, v[0], 'I6'); reg(cap, 12, v[0] >> 32, 'I6')
    reg(cap, 22, d.xp + 8 + 16 * d.n, 'I6')
    mk(cap)
    for r, c in ((20, 0x5555555555555555), (23, 0xffffffff), (28, 0x00ff00ff00ff00ff), (29, 0x0000ffff0000ffff)):
        reg(cap, r, c, 'I6')


def cut_x(cap, f, d):
    fr(cap, f, d)
    need(len(d.x) == d.n and 0 < d.n, 'X: lengths, 0 < n')
    bf(cap, d)
    t = passes(d.w, d.x, d.nc - (1 if 'rw-x-total' in MUT else 0))[0]
    reg(cap, 8, t[0], 'X'); reg(cap, 19, t[1], 'X')


def cut_el(cap, f, d):
    cp = cap.peek(d.regs[10] + 32)
    k = idx(cap.x[18], cp, 'k', d.nc + 1)
    fr(cap, f, d)
    need(d.n == 0 and d.x == [] and k < d.nc, 'EL: n = 0, x = [], k < |co|')
    hp(cap, d, [], 0)
    t = passes(d.w, d.x, k)[0]
    reg(cap, 8, t[0], 'EL'); reg(cap, 19, t[1], 'EL')
    reg(cap, 18, cp + 16 * (k + (1 if 'rw-el-cur' in MUT else 0)), 'EL')
    reg(cap, 10, cp + 16 * d.nc, 'EL')


def cut_r(cap, f, d):
    fr(cap, f, d)
    need(len(d.x) == d.n, 'R: lengths')
    hp(cap, d, [], 0, top=False)
    t = passes(d.w, d.x, d.nc)[0]
    if 'rw-r-swap' in MUT:
        t = (t[1], t[0])
    reg(cap, 8, t[0], 'R'); reg(cap, 19, t[1], 'R')


STATED = {}


class _Rec:
    """The capture state seen through a cut: records the registers and frame slots the cut reads (the words it
    states, for the liveness check)."""

    class _X:
        def __init__(self, xs, regs):
            self.xs, self.regs = xs, regs

        def __getitem__(self, i):
            if isinstance(i, slice):
                self.regs.update(range(32)[i])
            else:
                self.regs.add(i)
            return self.xs[i]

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


def _dump_stated():
    import json, os
    path = os.environ.get('RWSTATED')
    if path and STATED:
        with open('%s.%d' % (path, os.getpid()), 'w') as fh:
            json.dump({k: [sorted(r), sorted(s)] for k, (r, s) in STATED.items()}, fh)


_SIZE = [0]


def wrap(name, body_):
    def pred(cap0):
        regs, slots = STATED.setdefault(name, (set(), set()))
        cap = _Rec(cap0, regs, slots)
        f, data = _call(cap0)
        if data is None:
            return None
        d = _D(f, data)
        try:
            body_(cap, f, d)
            n = sum(len(r) + len(s) for r, s in STATED.values())
            if n != _SIZE[0]:
                _SIZE[0] = n
                _dump_stated()
        except Fail as e:
            return '%s: %s' % (name, e)
        return None
    return pred


TABLE = [('rw-c0', 0, cut_c0), ('rw-i0', 120, cut_i0), ('rw-i1', 251, cut_i1), ('rw-i2', 382, cut_i2),
         ('rw-i3', 498, cut_i3), ('rw-i4', 645, cut_i4), ('rw-i5', 794, cut_i5), ('rw-i6', 895, cut_i6),
         ('rw-x', 1007, cut_x), ('rw-el', 1023, cut_el), ('rw-r', 1030, cut_r)]

CUTS = {name: (RW, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
STOPS = {}
