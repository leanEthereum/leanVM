# Track F's cut predicates of `multilinear_eval::<E>` (`ProofF/Multilinear/MultilinearEvalE/Cut.lean`, wave F5), the
# Python twin of each: `mle-hd` (`HdAt k`, label 111), `mle-tl` (`TlAt k i`, 138), `mle-pl` (`PlAt k`, 161), `mle-in`
# (`InAt k i`, 333), `mle-lt` (`LtAt k`, 105), `mle-fn` (`FnAt`, 967), `mle-ret` (`RetAt`, 980). They read the snapshot
# of `MleCutC` (key `mle_e-cuts`: `field_f3.MultilinearEvalEC` whose `snap` also keeps the entry's registers, `sp`,
# `tau`, blocks in use, both slices and the static words, and the Model's copy `curAt mle pt k` for every `k`), so run
# them with `--contracts mle_e-cuts`. Each checks every conjunct of its Lean predicate:
#   `Fr`: `r .x2 = X.sp` (the entry `sp` less `0x260`), the thirteen saves, `FrameW` (no write outside `HeapW` so far:
#     the call's `bad` list, which capture fills on every write and the unit driver fills before each check), `Static`
#     (the template's data objects as at entry; capture faults on a store into code: `M.code = X.m.code`);
#   `In`: both `ESliceH` at the entry's `sp`: the length `a2` (`a4`), the elements as at entry, a nonempty slice
#     8-aligned, in a window, below the stack limit or at or above `sp` (`field_f1.eslice`), the end below `2^64`;
#   `Sz`: `n < 64`, `|mle| = 2^n`;
#   `Fix`: the seventeen words at `0x0 .. 0x38`, `0x190 .. 0x1d0`;
#   `Ob`: the block `bO` (the call's one new block of `alignSize (16 · 2^n)` bytes, the same at every cut) in use, not
#     an entry block, ending by `tau + D`, 8-aligned, `[bO, bO + 16 · 2^n)` inside the heap;
#   `Hp`: the blocks in use exactly the entry's and `bO` (`TlAt`: and `bT`), the allocator's `used` word their sum, the
#     top at most `tau + D` (`TlAt`, `FnAt`, `RetAt`: no top bound);
#   `Pass`: `Fr`, `In`, `Sz`, `Fix`, `Ob`, `k < n`, `0x40 = 2^(n-k)`, `0x48 = pt + 16 k`, `0x58 = 2^(n-k-1)`, the copy's
#     first `2^(n-k)` elements the Model's (`curAt`, or `stepAt` maintained step by step from it);
#   `HdAt`: `s4 = pt + 16 k`, `s8 = 2^(n-k)`, the copy `curAt k`;  `TlAt`: `256 <= half`, `i < half`, the `Scaler` at
#     `0x1e0` a `Table` of `scaledNew(point[k])` (`EVecAtH`: length 1408, capacity at least it, the 1408 entries; its
#     block `bT` fresh, not `bO`), `0x50 = 0x1e0`'s word, `s2 = 0x1e8`'s, `s9 = 0x1f0`'s, `s3 = 2 half`, `s4 = 2^(n-k)`,
#     `0x1d8 = 2 i`, the cursors `s8`, `s10`;
#   `PlAt`: `half < 256`, `0x50` the `Plain` tag, `r`'s limbs in `s2`, `s9`, `s3`, `s4`;  `InAt`: `half < 256`, `i <
#     half`, `0x50`, the 24 pieces, `0x120`, `0x128`, `s4`, `0x1d8`, the cursors `a1`, `a2`;
#   `LtAt`: `Fr`, `In`, `Sz`, `Fix`, `Ob`, `k < n`, `0x48`, `0x58`, the copy `curAt (k + 1)`, `Hp`;
#   `FnAt`: `Fr`, `In`, `Sz`, `Ob`, `AllocAt`, `s0 = A`, `s1` the slot, `a1 = bO`, `s2 = 16 · 2^n`, `0x30 = A + 8`, the
#     copy `curAt n` (one element);
#   `RetAt`: `Fr`, `In`, `ResultEAtH` at the slot of `multilinearEvalRust mle pt`, on `Err` the word at the slot plus
#     `8` below `errVariants` (`ErrWordOk`), the blocks in use the entry's.
# A cut's indices come from the order of visits in the call (`HdAt k` the `k`-th visit; `TlAt`, `InAt` the `i`-th of the
# current pass; `PlAt`, `LtAt` once per pass). `MUT`: `mle-hd-model` (`HdAt`'s copy `curAt (k + 1)`), `mle-tl-cur`
# (`TlAt`: `s10` one element short), `mle-tl-cap` (`TlAt`: `0x50` compared with the table's pointer word), `mle-hp-drop`
# (`TlAt`'s blocks in use without `bT`), `mle-pl-limb` (`PlAt`: `s2`, `s9` swapped), `mle-in-piece` (`InAt`: the pieces
# at `0x68` and `0x60` swapped), `mle-in-idx` (`InAt`: `0x1d8` read as `2 i + 2`), `mle-lt-half` (`LtAt`'s `0x58`
# doubled), `mle-fn-size` (`FnAt`: `s2` one element short), `mle-ret-err` (`RetAt`: the `Err` tag read as `0`),
# `mle-ret-errword` (`RetAt` and the post: `ErrWordOk`'s bound `0`), `mle-fix-end` (`Fix`: the point's end one element
# short), `mle-ob-size` (`Ob`: the block sized for `2^n - 1` elements), `mle-sz` (`Sz`: `|mle| = 2^(n+1)`). Standard
# library only.
import struct
from llff import align_size
from emu_fast import PG, PS
from contracts.common import MUT, BOT, TOP
from contracts import field_f3
from contracts.field_f1 import eslice
from contracts.field_f2c import scaled_new
import f1model as fm

BASE = 0x80002404
FRAME = 0x260
MOD = 'Verifier.Multilinear.MultilinearEvalE'
ALLOCA = 0xa0002008
TAB = align_size(16 * 1408)
M64 = (1 << 64) - 1
SAVES = [(0x258, 1), (0x250, 8), (0x248, 9)] + [(0x240 - 8 * k, 18 + k) for k in range(10)]
MASKS = {0x190: 0x3333333333333333, 0x198: 0xff00, 0x1a0: 0x1111111111111111, 0x1a8: 0x2222222222222222,
         0x1b0: 0x4444444444444444, 0x1b8: 0x5555555555555555, 0x1c0: 0x0f0f0f0f0f0f0f0f, 0x1c8: 0xff000000,
         0x1d0: 0x8888888888888888}
# the template's data objects (`d_c8_d07a1b83`, the two panic locations) and the locations' file name
DATA = [(0xa0000348, 1), (0xa00006c8, 3), (0xa00006e0, 3)]
PIECE_SLOTS = [0x118 - 8 * j for j in range(24)]


def L(n):
    return BASE + 4 * n


def pieces(x):
    """`Pieces`' 24 words, in `PIECE_SLOTS`' order."""
    out = []
    for w in (x[0], x[1], x[0] ^ x[1]):
        out += [w & fm.class_mask(i) for i in range(4)] + [fm.rev64(w) & fm.class_mask(i) for i in range(4)]
    if 'mle-in-piece' in MUT:
        out[22], out[23] = out[23], out[22]
    return out


def read(e, a, n):
    out, end = bytearray(), a + n
    while a < end:
        o = a & (PS - 1)
        k = min(PS - o, end - a)
        out += e.page(a >> PG)[o:o + k]
        a += k
    return bytes(out)


def static_words(e):
    ws = {a + 8 * k: e.peek(a + 8 * k) for a, n in DATA for k in range(n)}
    path = e.peek(0xa00006c8)
    for k in range(4):
        ws[path + 8 * k] = e.peek(path + 8 * k)
    return ws


def pack(xs):
    return struct.pack('<%dQ' % (2 * len(xs)), *[w for x in xs for w in x])


def mle_step(cur, r, i):
    """`mleStep` at `i` with `Scaler.new r _` (`Scaler.mul_new`: the product by `r`)."""
    v = fm.eadd(cur[2 * i], cur[2 * i + 1])
    cur[i] = fm.eadd(cur[2 * i], fm.emul(v, r))


def model(mle, pt):
    """`curAt mle pt k` for every `k <= n`."""
    outs, cur = [list(mle)], list(mle)
    for r in pt:
        half = len(cur) // 2
        for i in range(half):
            mle_step(cur, r, i)
        cur = cur[:half]
        outs.append(list(cur))
    return outs


class MleCutC(field_f3.MultilinearEvalEC):
    def snap(self, c):
        mle, pt = super().snap(c)
        e, R = c.emu, list(c.regs)
        n, t = len(pt), len(mle)
        ok = n < 64 and t == 1 << n
        d = dict(R=R, sp=c.sp, tau=c.tau, mle=mle, pt=pt, n=n, t=t, ok=ok,
                 live0={b: v[0] for b, v in c.cap.live.items()}, static=static_words(e),
                 D=align_size(16 * t), outs=model(mle, pt) if ok else None, v={}, cur=None, bO=None)
        return mle, pt, d

    def post(self, c, r):
        return super().post(_Data(c), r)


class _Data:
    """The call `c` with `data` the two slices, for `field_f3.MultilinearEvalEC.post`."""
    def __init__(self, c):
        self.c, self.data = c, (c.data[0], c.data[1])

    def __getattr__(self, k):
        return getattr(self.c, k)


def ctx(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'MultilinearEvalEC' and isinstance(cc.data, tuple) and len(cc.data) == 3:
            return f, cc, cc.data[2]
    return f, None, None


class _Sp:
    def __init__(self, sp):
        self.sp = sp


def fr(cap, f, cc, d):
    sp, R = cap.x[2], d['R']
    if f.sp != d['sp'] or R[2] != d['sp']:
        return 'Fr: the entry sp'
    if sp != (d['sp'] - FRAME) & M64:
        return 'Fr: sp'
    for o, r in SAVES:
        if cap.peek(sp + o) != R[r]:
            return 'Fr: saved x%d' % r
    if cc.bad:
        return 'Fr: FrameW (a write at %x)' % cc.bad[0]
    if static_words(cap) != d['static']:
        return 'Fr: Static'
    return None


def slice_ok(cap, d, p, n, want, what):
    r = eslice(_Sp(d['sp']), p, n)
    if r:
        return 'In: %s: %s' % (what, r)
    if p + 16 * n >= 1 << 64:
        return 'In: %s: the end' % what
    if read(cap, p, 16 * n) != pack(want):
        return 'In: %s changed' % what
    return None


def in_ok(cap, d):
    R = d['R']
    if R[12] != d['t'] or R[14] != d['n']:
        return 'In: a length'
    return slice_ok(cap, d, R[11], d['t'], d['mle'], 'the table') or slice_ok(cap, d, R[13], d['n'], d['pt'],
                                                                                 'the point')


def sz_ok(d):
    t = d['t'] * (2 if 'mle-sz' in MUT else 1)
    return None if d['n'] < 64 and t == 1 << d['n'] else 'Sz: the sizes'


def ob_ok(cap, d):
    """`Ob`; returns `(failure, bO)`: `bO` is the call's one new block of `D` bytes, the same at every cut."""
    z = align_size(16 * (d['t'] - (1 if 'mle-ob-size' in MUT else 0)))
    new = [b for b, v in cap.live.items() if b not in d['live0'] and v[0] == z]
    if len(new) != 1:
        return 'Ob: no single new block of %d bytes' % z, None
    P = new[0]
    if d['bO'] is None:
        d['bO'] = P
    if P != d['bO']:
        return 'Ob: the block moved', None
    if P + z > d['tau'] + d['D'] or P % 8 or not (BOT <= P and P + 16 * d['t'] <= TOP):
        return 'Ob: the block\'s place', None
    return None, (P, z)


def fix_ok(cap, d, P):
    sp, R, n, t = cap.x[2], d['R'], d['n'], d['t']
    want = dict(MASKS)
    want.update({0x0: P, 0x8: 16 * t, 0x10: R[10], 0x18: (P + 16) & M64, 0x20: (P + 8) & M64, 0x28: ALLOCA,
                 0x30: ALLOCA + 8, 0x38: (R[13] + 16 * (n - (1 if 'mle-fix-end' in MUT else 0))) & M64})
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'Fix: slot 0x%x' % o
    return None


def hp_ok(cap, d, blocks, delta):
    """`Hp` (`delta` a top bound) or, with `delta` None, `AllocAt` alone: the blocks in use exactly, and the
    allocator's `used` word their sizes' sum."""
    want = dict(d['live0'])
    for b, z in blocks:
        if 'mle-hp-drop' in MUT and len(blocks) > 1 and z == TAB:
            continue
        want[b] = z
    if {b: v[0] for b, v in cap.live.items()} != want:
        return 'Hp: the blocks in use'
    if cap.peek(ALLOCA) != sum(v[0] for v in cap.live.values()):
        return 'Hp: the used word'
    return None if delta is None or cap.hi <= d['tau'] + delta else 'Hp: the top above tau + %d' % delta


def buf_ok(cap, P, want):
    return None if read(cap, P, 16 * len(want)) == pack(want) else 'the copy differs from the Model\'s'


def visit(d, name):
    v = d['v'].get(name, 0)
    d['v'][name] = v + 1
    return v


def common(cap, f, cc, d, fix=True):
    """`Fr`, `In`, `Sz`, `Ob`, and `Fix`; returns `(failure, bO)`."""
    r = fr(cap, f, cc, d) or in_ok(cap, d) or sz_ok(d)
    if r:
        return r, None
    r, bO = ob_ok(cap, d)
    if r:
        return r, None
    return (fix_ok(cap, d, bO[0]) if fix else None), bO


def lens(d, k):
    return 1 << (d['n'] - k), 1 << max(d['n'] - k - 1, 0)


def pass_ok(cap, f, cc, d, k, want):
    """`Pass X bO k xs`; returns `(failure, bO)`."""
    r, bO = common(cap, f, cc, d)
    if r:
        return r, None
    if not k < d['n']:
        return 'k %d not below n %d' % (k, d['n']), None
    sp, R = cap.x[2], d['R']
    ln, half = lens(d, k)
    if cap.peek(sp + 0x40) != ln or cap.peek(sp + 0x48) != (R[13] + 16 * k) & M64 or cap.peek(sp + 0x58) != half:
        return 'Pass: 0x40, 0x48 or 0x58', None
    return buf_ok(cap, bO[0], want), bO


def cur(d, k, i):
    """`stepAt mle pt k i`: advanced one step from the last visit of pass `k` (or from `curAt k`)."""
    c = d['cur']
    if c is None or c[0] != k or c[1] > i:
        c = [k, 0, list(d['outs'][k])]
    while c[1] < i:
        mle_step(c[2], d['pt'][k], c[1])
        c[1] += 1
    d['cur'] = c
    return c[2]


def snap_of(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return None, None, None, 'no MleCutC snapshot'
    if not d['ok']:
        return None, None, None, 'a cut past the size check with sizes it refuses'
    return f, cc, d, None


def cut_hd(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    k = visit(d, 'hd')
    d['v']['k'] = k
    r, bO = common(cap, f, cc, d)
    if r:
        return 'Hd %d: %s' % (k, r)
    if not k < d['n']:
        return 'Hd: k %d not below n' % k
    x, R = cap.x, d['R']
    if x[20] != (R[13] + 16 * k) & M64 or x[24] != lens(d, k)[0]:
        return 'Hd %d: s4 or s8' % k
    r = buf_ok(cap, bO[0], d['outs'][k + (1 if 'mle-hd-model' in MUT else 0)]) or hp_ok(cap, d, [bO], d['D'])
    return 'Hd %d: %s' % (k, r) if r else None


def cut_tl(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    k = d['v'].get('k', -1)
    i = visit(d, 'tl%d' % k)
    ln, half = lens(d, k)
    if not (256 <= half and i < half):
        return 'Tl %d %d: half below 256 or i past it' % (k, i)
    r, bO = pass_ok(cap, f, cc, d, k, cur(d, k, i))
    if r:
        return 'Tl %d %d: %s' % (k, i, r)
    sp, x = cap.x[2], cap.x
    tab = scaled_new(d['pt'][k])
    cp, ptr, tl = cap.peek(sp + 0x1e0), cap.peek(sp + 0x1e8), cap.peek(sp + 0x1f0)
    if tl != len(tab) or cp < tl or ptr + 16 * cp >= 1 << 64 or cp == 0:
        return 'Tl %d %d: the Scaler\'s header' % (k, i)
    if read(cap, ptr, 16 * tl) != pack(tab):
        return 'Tl %d %d: the table' % (k, i)
    bT = (ptr, align_size(16 * cp))
    if ptr in d['live0'] or ptr == bO[0]:
        return 'Tl %d %d: the table\'s block not fresh' % (k, i)
    if cap.peek(sp + 0x50) != (ptr if 'mle-tl-cap' in MUT else cp):
        return 'Tl %d %d: 0x50' % (k, i)
    if cap.peek(sp + 0x1d8) != 2 * i:
        return 'Tl %d %d: 0x1d8' % (k, i)
    P = bO[0]
    want = {18: ptr, 25: tl, 19: 2 * half, 20: ln, 24: (P + 8 + 16 * i) & M64,
            26: (P + 16 + 32 * i - (16 if 'mle-tl-cur' in MUT else 0)) & M64}
    for j, v in want.items():
        if x[j] != v:
            return 'Tl %d %d: x%d' % (k, i, j)
    r = hp_ok(cap, d, [bO, bT], None)
    return 'Tl %d %d: %s' % (k, i, r) if r else None


def cut_pl(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    k = d['v'].get('k', -1)
    if visit(d, 'pl%d' % k):
        return 'Pl %d visited twice' % k
    ln, half = lens(d, k)
    if not half < 256:
        return 'Pl %d: half not below 256' % k
    r, bO = pass_ok(cap, f, cc, d, k, d['outs'][k])
    if r:
        return 'Pl %d: %s' % (k, r)
    x, rk, sp = cap.x, d['pt'][k], cap.x[2]
    lim = (rk[1], rk[0]) if 'mle-pl-limb' in MUT else rk
    if cap.peek(sp + 0x50) != M64:
        return 'Pl %d: 0x50' % k
    if (x[18], x[25]) != lim or x[19] != 2 * half or x[20] != ln:
        return 'Pl %d: s2, s9, s3 or s4' % k
    r = hp_ok(cap, d, [bO], d['D'])
    return 'Pl %d: %s' % (k, r) if r else None


def cut_in(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    k = d['v'].get('k', -1)
    i = visit(d, 'in%d' % k)
    ln, half = lens(d, k)
    if not (half < 256 and i < half):
        return 'In %d %d: half not below 256 or i past it' % (k, i)
    r, bO = pass_ok(cap, f, cc, d, k, cur(d, k, i))
    if r:
        return 'In %d %d: %s' % (k, i, r)
    sp, x, P = cap.x[2], cap.x, bO[0]
    for o, w in zip(PIECE_SLOTS, pieces(d['pt'][k])):
        if cap.peek(sp + o) != w:
            return 'In %d %d: the piece at 0x%x' % (k, i, o)
    want = {0x50: M64, 0x120: ln, 0x128: 2 * half, 0x1d8: 2 * i + (2 if 'mle-in-idx' in MUT else 0)}
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'In %d %d: slot 0x%x' % (k, i, o)
    if x[20] != ln or x[11] != (P + 16 + 32 * i) & M64 or x[12] != (P + 8 + 16 * i) & M64:
        return 'In %d %d: s4, a1 or a2' % (k, i)
    r = hp_ok(cap, d, [bO], d['D'])
    return 'In %d %d: %s' % (k, i, r) if r else None


def cut_lt(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    k = d['v'].get('k', -1)
    if visit(d, 'lt%d' % k):
        return 'Lt %d visited twice' % k
    r, bO = common(cap, f, cc, d)
    if r:
        return 'Lt %d: %s' % (k, r)
    if not 0 <= k < d['n']:
        return 'Lt %d: k not below n' % k
    sp, R = cap.x[2], d['R']
    half = lens(d, k)[1] * (2 if 'mle-lt-half' in MUT else 1)
    if cap.peek(sp + 0x48) != (R[13] + 16 * k) & M64 or cap.peek(sp + 0x58) != half:
        return 'Lt %d: 0x48 or 0x58' % k
    r = buf_ok(cap, bO[0], d['outs'][k + 1]) or hp_ok(cap, d, [bO], d['D'])
    return 'Lt %d: %s' % (k, r) if r else None


def cut_fn(cap):
    f, cc, d, e = snap_of(cap)
    if e:
        return e
    if visit(d, 'fn'):
        return 'Fn visited twice'
    r, bO = common(cap, f, cc, d, fix=False)
    if r:
        return 'Fn: ' + r
    x, sp, R = cap.x, cap.x[2], d['R']
    size = 16 * (d['t'] - (1 if 'mle-fn-size' in MUT else 0))
    if x[8] != ALLOCA or x[9] != R[10] or x[11] != bO[0] or x[18] != size or cap.peek(sp + 0x30) != ALLOCA + 8:
        return 'Fn: s0, s1, a1, s2 or 0x30'
    r = buf_ok(cap, bO[0], d['outs'][d['n']]) or hp_ok(cap, d, [bO], None)
    return 'Fn: ' + r if r else None


def cut_ret(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no MleCutC snapshot'
    if visit(d, 'ret'):
        return 'Ret visited twice'
    r = fr(cap, f, cc, d) or in_ok(cap, d)
    if r:
        return 'Ret: ' + r
    a = d['R'][10]
    v = field_f3.mle_eval(d['mle'], d['pt'])
    if v is None:
        if cap.peek(a) != (0 if 'mle-ret-err' in MUT else 1):
            return 'Ret: ResultEAtH: the Err tag'
        if not cap.peek(a + 8) < (0 if 'mle-ret-errword' in MUT else field_f3.ERR_VARIANTS):
            return 'Ret: ErrWordOk: the Err word'
    elif (cap.peek(a), cap.peek(a + 8), cap.peek(a + 16)) != (0, v[0], v[1]):
        return 'Ret: ResultEAtH: the Ok value'
    r = hp_ok(cap, d, [], None)
    return 'Ret: ' + r if r else None


CUTS = {'mle-hd': (MOD, L(111), cut_hd), 'mle-tl': (MOD, L(138), cut_tl), 'mle-pl': (MOD, L(161), cut_pl),
        'mle-in': (MOD, L(333), cut_in), 'mle-lt': (MOD, L(105), cut_lt), 'mle-fn': (MOD, L(967), cut_fn),
        'mle-ret': (MOD, L(980), cut_ret)}
CONTRACTS = {'mle_e-cuts': [MleCutC()]}
