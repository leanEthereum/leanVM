# The cut predicates of `novel_eval` (`Rv64mcFaithful/ProofF/Whir/NovelEval/Cuts.lean`), wave W2. Each `nv-*` cut
# checks, at every visit of its label in a `NovelEvalC` call, every conjunct of its Lean cut in the Lean's order against
# the call's entry (registers, `sp`, the blocks in use and `tau`, the coefficients and `what` read at `nv-n0`), and
# names the first that fails:
#   `Fr`    sp, the thirteen saved registers (`FrameW` and `Static` are capture's continuous frame check)
#   `Ar`    the coefficients at a0 and `what` at a2 re-read equal to the entry's (`EListAtH`, `KListAtH`: the end
#           below 2^64)
#   `Sl0`, `Mks`, `KBuf` (`BufH`: the block in use with its `alignSize`, nothing for no bytes; the end below 2^64;
#           the length at most the capacity; the first `t` words), `BasAt`, `LF`, `PS`, `SF`, `Passed`, `Done`, the
#           Model terms (`basK`, `dblW`, `capK`, `dotK`, the N3 terms over `b`, `v`), `Hp` (entry blocks still in use
#           with their sizes; the blocks allocated since the entry exactly the cut's own; the top at most
#           `tau + delta`; `--bound`'s `bound_cut`)
# The cut's ghosts `k`, `t`, `i` are read from the state where the Lean states them as a register or slot (`x21`,
# `0x50`, the cursors), or at N5 to N7, where none names `k`, as the one `k` that `Passed` and `Done` allow
# (`min |what| (the least k with count <= 2^k)`); then every conjunct naming them is checked. Mutations (`--mutate`,
# negative controls): nv-fr-off, nv-ar-what, nv-sl0-heap, nv-mks-mask, nv-bas-cap, nv-bas-len, nv-kbuf-word,
# nv-passed, nv-ps-v, nv-ps-dbl, nv-n2-cursor, nv-n3-tm, nv-n3-zp, nv-n5-done, nv-dot-i, nv-own-bd, nv-delta-pass,
# nv-grow-charge, nv-n1-k.
# Standard library only.
from contracts.common import MUT, bound_cut
from contracts.t2b import alloc_p
from contracts.whir import kmul, mul_ke
from llff import align_size

NV = 'Verifier.Whir.NovelEval'
NV_BASE = 0x8001dae0
FRAME = 0x1c0
ALLOC = 0xa0002008
M64 = (1 << 64) - 1


def L(n):
    return NV_BASE + 4 * n


class Fail(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Fail(msg)


def _call(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'NovelEvalC':
            return f
    return None


ENTRY = {}   # id(frame) -> dict(live0, tau, cs, what), recorded at `nv-n0`


# ---- the Model terms (`Cuts.lean`'s `basK`, `dblW`, `capK`, `passP`, `growP`, `spentP`, `dotK`) ----
_MEMO = {}


def bas_k(what, k):
    key = ('b', tuple(what), k)
    if key not in _MEMO:
        if len(_MEMO) > 100000:
            _MEMO.clear()
        if k == 0:
            _MEMO[key] = (1,)
        else:
            b = bas_k(what, k - 1)
            v = what[k - 1] if k - 1 < len(what) else 0
            _MEMO[key] = b + tuple(kmul(x, v) for x in b)
    return _MEMO[key]


def dbl_w(what, k):
    v = what[k] if k < len(what) else 0
    if 'nv-ps-dbl' in MUT and k + 1 < len(what):
        v = what[k + 1]
    return [kmul(x, v) for x in bas_k(what, k)]


def step_cap(ln, c):
    return max(2 * c, 2 * ln, 4) if c < 2 * ln else c


def cap_k(k):
    c = 1
    for j in range(k):
        c = step_cap(1 << j, c)
    if 'nv-bas-cap' in MUT:
        c = 1 << k
    return c


def pass_p(ln, c):
    grow = alloc_p(8 * step_cap(ln, c)) if c < 2 * ln and 'nv-grow-charge' not in MUT else 0
    return alloc_p(8 * ln) + grow


def spent_p(k):
    s = alloc_p(8)
    c = 1
    for j in range(k):
        s += pass_p(1 << j, c)
        c = step_cap(1 << j, c)
    return s


def dot_k(cs, what, k, i):
    if 'nv-dot-i' in MUT:
        i += 1
    r0 = r1 = 0
    for p, b in list(zip(cs, bas_k(what, k)))[:i]:
        a = mul_ke(p, b)
        r0 ^= a[0]
        r1 ^= a[1]
    return r0, r1


def passed(count, what, k):
    if 'nv-passed' in MUT:
        return k <= len(what) and all((1 << j) < count for j in range(k + 1))
    return k <= len(what) and all((1 << j) < count for j in range(k))


def done(count, what, k):
    if 'nv-n5-done' in MUT:
        return passed(count, what, k) and count <= 1 << k
    return passed(count, what, k) and (k == len(what) or count <= 1 << k)


def k_done(count, what):
    """The one `k` with `Done count what k`: `Passed` bounds it above by the least `k` with `count <= 2^k`, `Done`
    below by that or `|what|`."""
    k = 0
    while k < len(what) and (1 << k) < count:
        k += 1
    return k


# ---- the products' vocabulary ----
def mask(i):
    return (0x1111111111111111 << i) & M64


def rev(a):
    return int('{:064b}'.format(a)[::-1], 2)


def cls(a, i):
    return a & mask(i)


def tm(a, b, k, i):
    return (cls(a, i) * cls(b, (k + 4 - i) % 4)) & M64


def zp(a, b, k, q):
    r = tm(a, b, k, 0)
    for t in range(1, q + 1):
        r ^= tm(a, b, k, t)
    return r


# ---- the components ----
def sp_(cap):
    return cap.x[2]


def at(cap, o):
    return cap.peek(sp_(cap) + o)


def fr(cap, f):
    need(cap.x[2] == (f.sp - FRAME) & M64, 'Fr: sp')
    saved = [(0x1b8, 1), (0x1b0, 8), (0x1a8, 9)] + [(0x1a0 - 8 * t, 18 + t) for t in range(10)]
    if 'nv-fr-off' in MUT:
        saved[3] = (0x1a8, 18)
    for o, r in saved:
        need(at(cap, o) == f.regs[r], 'Fr: saved x%d at %x' % (r, o))


def ar(cap, f, e):
    R = f.regs
    cs, what = e['cs'], e['what']
    need(R[10] + 16 * len(cs) < 1 << 64, 'Ar: EListAtH end below 2^64')
    for k, (c0, c1) in enumerate(cs):
        need((cap.peek(R[10] + 16 * k), cap.peek(R[10] + 16 * k + 8)) == (c0, c1), 'Ar: EListAtH word %d' % k)
    need(R[12] + 8 * len(what) < 1 << 64, 'Ar: KListAtH end below 2^64')
    want = list(what) + ([0] if 'nv-ar-what' in MUT else [])
    for k, w in enumerate(want):
        need(cap.peek(R[12] + 8 * k) == w, 'Ar: KListAtH word %d' % k)


def hp(cap, f, own, delta):
    e = ENTRY[id(f)]
    live0, tau = e['live0'], e['tau']
    live = cap.live
    for b, (z, _q) in live0.items():
        need(b in live and live[b][0] == z, 'Hp: an entry block freed or changed')
    mine = set(b for b in live if b not in live0)
    need(len(own) == len(set(own)), 'Hp: a block listed twice')
    if 'nv-own-bd' in MUT and len(own) == 2:
        own = own[:1]
    need(all(b not in live0 for b in own), 'Hp: an own block in the entry live set')
    need(mine == set(own), 'Hp: own blocks differ (extra %s, missing %s)' % (
        [hex(b) for b in sorted(mine - set(own))], [hex(b) for b in sorted(set(own) - mine)]))
    need(cap.hi <= tau + delta, 'Hp: top %d above tau + delta %d' % (cap.hi - tau, delta))
    r = bound_cut(cap, tau + delta)
    need(r is None, 'Hp: %s' % r)


def sl0(cap, f):
    need(at(cap, 0x8) == f.regs[10], 'Sl0: 0x8 = a0')
    need(at(cap, 0x20) == ALLOC + (0 if 'nv-sl0-heap' in MUT else 8), 'Sl0: 0x20 = ALLOC + 8')
    need(at(cap, 0x28) == ALLOC, 'Sl0: 0x28 = ALLOC')


MKS = [(0x10, 0x55555555), (0x90, 0xff00), (0x98, 0x3333333333333333), (0xa0, 0x0f0f0f0f0f0f0f0f),
       (0xa8, 0x1111111111111111), (0xe8, 0x4444444444444444), (0xf0, 0xff000000), (0x118, 0x8888888888888888),
       (0x120, 0x2222222222222222)]


def mks(cap, f, e):
    R = f.regs
    for o, v in MKS:
        if o == 0x98 and 'nv-mks-mask' in MUT:
            v = 0x3333333333333330
        need(at(cap, o) == v, 'Mks: %x' % o)
    need(at(cap, 0x18) == R[11], 'Mks: 0x18 = a1')
    need(at(cap, 0x30) == (R[12] + 8 * len(e['what'])) & M64, 'Mks: 0x30 = a2 + 8 |what|')


def kbuf(cap, ptr, capn, ks, t, what):
    """`KBuf M ptr cap ks t bs`: `BufH ptr (8 cap) bs` (the block in use with its `alignSize`, none for no bytes),
    the end below 2^64, `|ks| <= cap`, the first `t` words; returns `bs`."""
    n = 8 * capn
    need(ptr + n < 1 << 64, '%s: KBuf end below 2^64' % what)
    need(len(ks) <= capn, '%s: KBuf |ks| <= cap' % what)
    bl = []
    if n:
        need(cap.live.get(ptr, (None,))[0] == align_size(n), '%s: KBuf BufH (not a block in use of alignSize)' % what)
        bl = [ptr]
    for j in range(min(t, len(ks))):
        w = ks[j + 1] if 'nv-kbuf-word' in MUT and j + 1 < len(ks) else ks[j]
        need(cap.peek(ptr + 8 * j) == w, '%s: KBuf word %d' % (what, j))
    return bl


def bas_at(cap, e, k, what):
    capk = cap_k(k)
    need(at(cap, 0x128) == capk, '%s: BasAt capacity capK k' % what)
    need(at(cap, 0x138) == (1 << k) + (1 if 'nv-bas-len' in MUT else 0), '%s: BasAt length 2^k' % what)
    return kbuf(cap, at(cap, 0x130), capk, bas_k(e['what'], k), 1 << k, '%s: BasAt' % what)


def lf(cap, f, e, k, what):
    fr(cap, f)
    ar(cap, f, e)
    sl0(cap, f)
    mks(cap, f, e)
    count, ws = len(e['cs']), e['what']
    need(passed(count, ws, k), '%s: Passed k' % what)
    need(k < len(ws), '%s: k < |what|' % what)
    return bas_at(cap, e, k, what)


def ps(cap, f, e, k, t, what):
    R = f.regs
    count, ws = len(e['cs']), e['what']
    need((1 << k) < count, '%s: 2^k < count' % what)
    dp = at(cap, 0x38)
    bD = kbuf(cap, dp, 1 << k, dbl_w(ws, k), t, '%s: PS products' % what)
    need(at(cap, 0x40) == 8 << k and at(cap, 0x48) == 1 << k, '%s: PS 0x40, 0x48' % what)
    need(at(cap, 0x50) == (R[12] + 8 * k) & M64, '%s: PS 0x50, what\'s cursor' % what)
    need(at(cap, 0x58) == (dp + (8 << k)) & M64, '%s: PS 0x58, the products\' end' % what)
    v = ws[k] if k < len(ws) else 0
    if 'nv-ps-v' in MUT and k + 1 < len(ws):
        v = ws[k + 1]
    rv = rev(v)
    slots = [(0x60, cls(rv, 3)), (0x68, cls(rv, 2)), (0x70, cls(rv, 1)), (0x78, cls(rv, 0)), (0x80, cls(v, 3)),
             (0x88, 0x5555555555555555), (0x100, cls(v, 2)), (0x108, cls(v, 1)), (0x110, cls(v, 0))]
    for o, w in slots:
        need(at(cap, o) == w, '%s: PS %x' % (what, o))
    return bD


def k_of(cap, f, cur, what):
    off = (cur - f.regs[12]) & M64
    need(off % 8 == 0 and off < 1 << 40, '%s: what\'s cursor' % what)
    return off // 8


def idx(cap, cur, base, size, what):
    off = (cur - base) & M64
    need(off % size == 0 and off < 1 << 40, '%s: a cursor' % what)
    return off // size


# ---- the cuts ----
def cut_n0(cap, f):
    R = f.regs
    nc, nw = R[11], R[13]
    cs = [(cap.peek(R[10] + 16 * k), cap.peek(R[10] + 16 * k + 8)) for k in range(nc)]
    what = [cap.peek(R[12] + 8 * k) for k in range(nw)]
    ENTRY[id(f)] = dict(live0=dict(cap.live), tau=f.tau, cs=cs, what=what)
    need(list(cap.x) == list(f.regs), 'N0At: r = regs')
    need(cap.hi <= f.tau, 'N0At: hi <= tau')
    r = bound_cut(cap, f.tau)
    need(r is None, 'N0At: %s' % r)


def cut_n1(cap, f):
    e = ENTRY[id(f)]
    k = k_of(cap, f, cap.x[21], 'N1At')
    if 'nv-n1-k' in MUT:
        k += 1
    bB = lf(cap, f, e, k, 'N1At')
    R, x = f.regs, cap.x
    need(x[8] == 0xff0000 and x[9] == ALLOC and x[18] == ALLOC + 8, 'N1At: x8, x9, x18')
    need(x[19] == 1 << k and x[20] == R[11], 'N1At: x19 = 2^k, x20 = a1')
    need(x[21] == (R[12] + 8 * k) & M64, 'N1At: x21')
    need(x[25] == 0xff00 and x[26] == at(cap, 0x130) and x[27] == 0x4444444444444444, 'N1At: x25, x26, x27')
    hp(cap, f, bB, spent_p(k))


def n23(cap, f, cur, what):
    e = ENTRY[id(f)]
    k = k_of(cap, f, at(cap, 0x50), what)
    bB = lf(cap, f, e, k, what)
    t = idx(cap, cur, at(cap, 0x38), 8, what)
    bD = ps(cap, f, e, k, t, what)
    need(t < 1 << k, '%s: t < 2^k' % what)
    return e, k, t, bB, bD


def cut_n2(cap, f):
    e, k, t, bB, bD = n23(cap, f, cap.x[7], 'N2At')
    x = cap.x
    need(x[7] == (at(cap, 0x38) + 8 * t) & M64, 'N2At: x7')
    tt = t + 1 if 'nv-n2-cursor' in MUT else t
    need(x[26] == (at(cap, 0x130) + 8 * tt) & M64, 'N2At: x26')
    need(x[8] == 0x8888888888888888 and x[9] == 0x1111111111111111 and x[23] == 0x0f0f0f0f0f0f0f0f and
         x[27] == 0x4444444444444444 and x[29] == 0x2222222222222222, 'N2At: the masks')
    hp(cap, f, bB + bD, spent_p(k) + (0 if 'nv-delta-pass' in MUT else alloc_p(8 << k)))


def cut_n3(cap, f):
    e, k, t, bB, bD = n23(cap, f, at(cap, 0xd0), 'N3At')
    need(at(cap, 0xd0) == (at(cap, 0x38) + 8 * t) & M64, 'N3At: 0xd0')
    need(at(cap, 0xf8) == (at(cap, 0x130) + 8 * t) & M64, 'N3At: 0xf8')
    hp(cap, f, bB + bD, spent_p(k) + alloc_p(8 << k))
    b = bas_k(e['what'], k)[t]
    v = e['what'][k]
    x = cap.x
    regs = [(1, 0xff00), (6, rev(b)), (9, 0x1111111111111111),
            (18, tm(b, v, 2, 1 if 'nv-n3-tm' in MUT else 0)), (19, tm(b, v, 2, 1)), (20, cls(v, 3)),
            (21, tm(b, v, 2, 2)), (22, tm(b, v, 2, 3)), (30, 0x3333333333333333), (31, 0x5555555555555555)]
    for r, w in regs:
        need(x[r] == w, 'N3At: x%d' % r)
    slots = [(0xb0, cls(b, 3)), (0xb8, cls(b, 2)), (0xc0, cls(b, 1)), (0xc8, cls(b, 0)),
             (0xd8, zp(b, v, 0, 2 if 'nv-n3-zp' in MUT else 3)), (0xe0, zp(b, v, 1, 3))]
    for o, w in slots:
        need(at(cap, o) == w, 'N3At: %x' % o)


def cut_n4(cap, f):
    e = ENTRY[id(f)]
    k = k_of(cap, f, at(cap, 0x50), 'N4At')
    bB = lf(cap, f, e, k, 'N4At')
    bD = ps(cap, f, e, k, 1 << k, 'N4At')
    need(cap.x[27] == 0x4444444444444444, 'N4At: x27')
    hp(cap, f, bB + bD, spent_p(k) + alloc_p(8 << k))


def cut_n5(cap, f):
    e = ENTRY[id(f)]
    count, ws = len(e['cs']), e['what']
    k = k_done(count, ws)
    fr(cap, f)
    ar(cap, f, e)
    sl0(cap, f)
    need(done(count, ws, k), 'N5At: Done k')
    bB = bas_at(cap, e, k, 'N5At')
    x = cap.x
    need(x[19] == 1 << k and x[20] == f.regs[11] and x[26] == at(cap, 0x130), 'N5At: x19, x20, x26')
    hp(cap, f, bB, spent_p(k))


def sf(cap, f, what):
    e = ENTRY[id(f)]
    count, ws = len(e['cs']), e['what']
    k = k_done(count, ws)
    fr(cap, f)
    ar(cap, f, e)
    sl0(cap, f)
    need(done(count, ws, k), '%s: Done k' % what)
    need(count <= 1 << k, '%s: count <= 2^k' % what)
    need(at(cap, 0x120) == cap_k(k), '%s: 0x120 = capK k' % what)
    bB = kbuf(cap, at(cap, 0xf8), cap_k(k), bas_k(ws, k), 1 << k, '%s: the basis at 0xf8' % what)
    hp(cap, f, bB, spent_p(k))
    return e, k


def cut_n6(cap, f):
    e, k = sf(cap, f, 'N6At')
    x, R = cap.x, f.regs
    count = len(e['cs'])
    i = idx(cap, x[25], at(cap, 0xf8), 8, 'N6At')
    need(i < count, 'N6At: i < count')
    need((x[21], x[20]) == dot_k(e['cs'], e['what'], k, i), 'N6At: dotK k i in x21, x20')
    need(x[23] == (R[10] + 16 * i + 8) & M64, 'N6At: x23')
    need(x[24] == (at(cap, 0xf8) + 8 * count) & M64, 'N6At: x24')
    need(x[25] == (at(cap, 0xf8) + 8 * i) & M64, 'N6At: x25')


def cut_n7(cap, f):
    e, k = sf(cap, f, 'N7At')
    x = cap.x
    need((x[21], x[20]) == dot_k(e['cs'], e['what'], k, len(e['cs'])), 'N7At: dotK k count in x21, x20')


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
        f = _call(cap0)
        if f is None:
            return 'no NovelEvalC call'
        if name != 'nv-n0' and id(f) not in ENTRY:
            return '%s: no nv-n0 visit' % name
        try:
            body_(cap, f)
        except Fail as e:
            return '%s: %s' % (name, e)
        except (KeyError, IndexError, TypeError) as e:
            return '%s: the Model record lacks a field (%r)' % (name, e)
        return None
    return pred


TABLE = [('nv-n0', 0, cut_n0), ('nv-n1', 91, cut_n1), ('nv-n2', 176, cut_n2), ('nv-n3', 253, cut_n3),
         ('nv-n4', 388, cut_n4), ('nv-n5', 431, cut_n5), ('nv-n6', 444, cut_n6), ('nv-n7', 482, cut_n7)]

CUTS = {name: (NV, L(lab), wrap(name, fn_)) for name, lab, fn_ in TABLE}
ALL_CUTS = [name for name, _, _ in TABLE]
LABELS = {name: lab for name, lab, _ in TABLE}
