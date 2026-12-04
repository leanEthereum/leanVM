# Track F's cut predicates of `eq_kernel` (`ProofF/Multilinear/EqKernel/Cut.lean`), the Python twin of each:
# `ek-hd` (`HdAt k`, label 116), `ek-tl` (`TlAt k j`, 150), `ek-pl` (`PlAt k`, 180), `ek-in` (`InAt k j`, 357),
# `ek-lt` (`LtAt k`, 110), `ek-ret` (`RetAt`, 982). They read the snapshot of `EqKernelCutC` (key `eq_kernel-cuts`:
# `field_f3.EqKernelC` whose `snap` also keeps the entry's registers, `sp`, `tau`, blocks in use, the point and the
# static words, and the Model's buffer `outAt pt k` for every `k`), so run them with `--contracts eq_kernel-cuts`. Each
# checks every conjunct of its Lean predicate:
#   `Fr`: `r .x2 = X.sp` (the entry `sp` less `0x220`), the thirteen saves, `FrameW` (no write outside `HeapW` so far:
#     the call's `bad` list, which capture fills on every write and the unit driver fills before each check), `Static`
#     (the template's four data objects as at entry; capture faults on a store into code: `M.code = X.m.code`);
#   `In`: `ESliceH` at the entry's `sp`: the length is `a2`, the elements as at entry, a nonempty slice 8-aligned, in a
#     window, below the stack limit or at or above `sp` (`field_f1.eslice`), and `EListAtH`'s end below `2^64`;
#   `Fix`: the fourteen words at `0x0 .. 0x38`, `0x170 .. 0x198`;  `Masks`: `s2`, `s7`, `s10`, `s11`;
#   `Ob`: the block `bO = (header ptr, alignSize (16 · 2^n))` in use, not an entry block, ending by `tau + D`,
#     8-aligned, `[ptr, ptr + 16 · 2^n)` inside the heap; the header `(2^n, ptr, 2^n)` at the slot;
#   `Hp`: the blocks in use exactly the entry's and `bO`, the allocator's `used` word their sum, the top at most
#     `tau + D`; in a table pass (`TlAt`) the blocks with `bT` and no top bound;
#   `Pass`: `k < n`, `0x40 = k`, `0x48 = pt + 16 k`, the buffer (all `2^n` elements) the Model's (`outAt`, or
#     `stepAt` maintained step by step from it);
#   `HdAt`: `s8 = pt + 16 k`, `s9 = k`, `k < n`, the buffer `outAt k`;  `TlAt`: `8 <= k`, `j < 2^k`, the `Scaler` at
#     `0x1a0` a `Table` of `scaledNew(point[k])` (`EVecAtH`: length 1408, capacity at least it, the 1408 entries; its
#     block `bT` fresh, not `bO`), `0x168 = 0x1a0`'s word, `s3 = 0x1a8`'s, `s4 = 0x1b0`'s, the cursors `s0`, `s5`, `s6`;
#   `PlAt`: `k < 8`, `r`'s limbs in `s3`, `s4`, `16 · 2^k` in `t1`, `a6`;  `InAt`: `k < 8`, `j < 2^k`, the 24 pieces,
#     `0x158`, `0x108`, `0x160`, `0x68`, the cursors `a1`, `t1`, `s1`, `s9`;  `LtAt`: `Pass` with `outAt (k + 1)`;
#   `RetAt`: `Fr`, `In`, a block `bO` not an entry block ending by `tau + D`, `Hp` with `bO`, `EVecAtH` at the slot of
#     `eqKernelRust pt` owning exactly `[bO]`.
# A cut's indices come from the order of visits in the call (`HdAt k` the `k`-th visit; `TlAt`, `InAt` the `j`-th of
# the current pass; `PlAt`, `LtAt` once per pass). `MUT`: `ek-fix-end` (`Fix`: the point's end one element short),
# `ek-hd-model` (`HdAt`'s buffer `outAt (k + 1)`), `ek-in-piece` (`InAt`:
# the piece at `0x60` and `0x58` swapped), `ek-in-cursor` (`InAt`: `t1` off by one element), `ek-lt-k` (`LtAt`'s
# `0x40` read as `k + 1`), `ek-ret-bufs` (`RetAt`: the result owns no block), `ek-pl-limb` (`PlAt`: `s3`, `s4`
# swapped), `ek-tl-cap` (`TlAt`: `0x168` compared with the table's pointer word), `ek-ob-len` (`Ob`: the header's
# length `2^n - 1`), `ek-masks` (`Masks`: `s7` off by one bit), `ek-hp-drop` (`TlAt`'s blocks in use without `bT`),
# `ek-tl-s6` (`TlAt`: the high end one element short), `ek-tl-tab` (`TlAt`: the table rotated by one entry),
# `ek-in-68` (`InAt`: `0x68` one element long), `ek-pl-a6` (`PlAt`: `a6` doubled). `Hp` also checks the allocator's
# `used` word against the blocks in use (`AllocAt`); `TlAt` asks no top bound. Standard library only.
import struct
from llff import align_size
from contracts.common import MUT, BOT, TOP, STACKLIM, STACKTOP, in_window
from contracts import field_f3
from contracts.field_f1 import eslice
from contracts.field_f2c import scaled_new
import f1model as fm

BASE = 0x80013960
FRAME = 0x220
MOD = 'Verifier.Multilinear.EqKernel'
ALLOCA = 0xa0002008
TAB = align_size(16 * 1408)
M64 = (1 << 64) - 1
SAVES = [(0x218, 1), (0x210, 8), (0x208, 9)] + [(0x200 - 8 * k, 18 + k) for k in range(10)]
FIX = {0x0: 0x55555555, 0x8: 0x33333333, 0x10: 0x0f0f0f0f, 0x20: ALLOCA, 0x28: ALLOCA + 8,
       0x170: 0xff000000, 0x178: 0x2222222222222222, 0x180: 0x4444444444444444, 0x188: 0xff00,
       0x190: 0x1111111111111111, 0x198: 0x8888888888888888}
MASKS = {18: 0x1111111111111111, 23: 0xff0000, 26: 0x4444444444444444, 27: 0x2222222222222222}
# the template's data objects (`d_c8_d07a1b83`, the two panic locations, the message) and the location's file name
DATA = [(0xa0000348, 1), (0xa00011c8, 3), (0xa00011b0, 3), (0xa0000f30, 2)]
PIECE_SLOTS = [0x118, 0x110, 0x100, 0xf8, 0xf0, 0xe8, 0xe0, 0xd8, 0xd0, 0xc8, 0xc0, 0xb8, 0xb0, 0xa8, 0xa0, 0x98,
               0x90, 0x88, 0x80, 0x78, 0x70, 0x60, 0x58, 0x50]


def L(n):
    return BASE + 4 * n


def rev(x):
    return int('{:064b}'.format(x)[::-1], 2)


def pieces(x):
    """`Pieces`' 24 words, in `PIECE_SLOTS`' order."""
    out = []
    for w in (x[0], x[1], x[0] ^ x[1]):
        out += [w & fm.class_mask(i) for i in range(4)] + [rev(w) & fm.class_mask(i) for i in range(4)]
    if 'ek-in-piece' in MUT:
        out[21], out[22] = out[22], out[21]
    return out


def static_words(e):
    ws = {a + 8 * k: e.peek(a + 8 * k) for a, n in DATA for k in range(n)}
    path = e.peek(0xa00011c8)
    for k in range(4):
        ws[path + 8 * k] = e.peek(path + 8 * k)
    return ws


def pack(xs):
    return struct.pack('<%dQ' % (2 * len(xs)), *[w for x in xs for w in x])


def step(buf, r, half, j):
    """`eqKernelStep` at `j` on the packed buffer: `h = v · r` to `j + half`, `v + h` to `j` (`Scaler.mul_new`)."""
    v = struct.unpack_from('<2Q', buf, 16 * j)
    h = fm.emul(v, r)
    struct.pack_into('<2Q', buf, 16 * (j + half), *h)
    struct.pack_into('<2Q', buf, 16 * j, v[0] ^ h[0], v[1] ^ h[1])


def model(pt):
    """`outAt pt k` for every `k <= n`, packed."""
    n = len(pt)
    buf = bytearray(16 << n)
    struct.pack_into('<2Q', buf, 0, 1, 0)
    outs = [bytes(buf)]
    for k, r in enumerate(pt):
        for j in range(1 << k):
            step(buf, r, 1 << k, j)
        outs.append(bytes(buf))
    return outs


class EqKernelCutC(field_f3.EqKernelC):
    def snap(self, c):
        pt = super().snap(c)
        e, R = c.emu, list(c.regs)
        n = len(pt)
        d = dict(R=R, sp=c.sp, tau=c.tau, pt=pt, n=n, live0={b: v[0] for b, v in c.cap.live.items()},
                 static=static_words(e), D=align_size(16 << n), outs=model(pt) if n < 20 else None, v={},
                 cur=None)
        return pt, d

    def post(self, c, r):
        pt = c.data[0]
        if field_f3.elems(c, c.regs[11], c.regs[12]) != pt:
            return 'point changed'
        return field_f3.evec(c, c.regs[10], field_f3.eq_kernel(pt))[0]

    def bufs(self, c, r):
        return field_f3.evec(c, c.regs[10], field_f3.eq_kernel(c.data[0]))[1]


def ctx(cap):
    f = cap.stack[-1]
    for cc in f.cons or []:
        if cc.con.name == 'EqKernelC' and isinstance(cc.data, tuple) and len(cc.data) == 2:
            return f, cc, cc.data[1]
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


def in_ok(cap, d):
    R, n = d['R'], d['n']
    if R[12] != n:
        return 'In: the length'
    r = eslice(_Sp(d['sp']), R[11], n)
    if r:
        return 'In: ' + r
    if R[11] + 16 * n >= 1 << 64:
        return 'In: the end'
    if [(cap.peek(R[11] + 16 * k), cap.peek(R[11] + 16 * k + 8)) for k in range(n)] != d['pt']:
        return 'In: the point changed'
    return None


def fix_ok(cap, d, P):
    sp, R, n = cap.x[2], d['R'], d['n']
    want = dict(FIX)
    want[0x18] = (P + 8) & M64
    want[0x30] = (R[11] + 16 * (n - (1 if 'ek-fix-end' in MUT else 0))) & M64
    want[0x38] = 1 << n
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'Fix: slot 0x%x' % o
    return None


def masks_ok(cap):
    for i, v in MASKS.items():
        v = v ^ (1 if 'ek-masks' in MUT and i == 23 else 0)
        if cap.x[i] != v:
            return 'Masks: x%d' % i
    return None


def ob_ok(cap, d):
    """`Ob`; returns `(failure, bO)`."""
    slot, n, N = d['R'][10], d['n'], 1 << d['n']
    P = cap.peek(slot + 8)
    z = align_size(16 * N)
    if cap.peek(slot) != N or cap.peek(slot + 16) != N - (1 if 'ek-ob-len' in MUT else 0):
        return 'Ob: the header', None
    if P in d['live0'] or cap.live.get(P, (None,))[0] != z:
        return 'Ob: the buffer\'s block', None
    if P + z > d['tau'] + d['D'] or P % 8 or not (BOT <= P and P + 16 * N <= TOP):
        return 'Ob: the block\'s place', None
    return None, (P, z)


def hp_ok(cap, d, blocks, delta):
    """`Hp` (`delta` a top bound) or, with `delta` None, `AllocAt` alone: the blocks in use exactly, and the
    allocator's `used` word their sizes' sum."""
    want = dict(d['live0'])
    for b, z in blocks:
        if 'ek-hp-drop' in MUT and len(blocks) > 1 and z == TAB:
            continue
        want[b] = z
    if {b: v[0] for b, v in cap.live.items()} != want:
        return 'Hp: the blocks in use'
    if cap.peek(ALLOCA) != sum(v[0] for v in cap.live.values()):
        return 'Hp: the used word'
    return None if delta is None or cap.hi <= d['tau'] + delta else 'Hp: the top above tau + %d' % delta


def buf_ok(cap, P, want):
    return None if cap.get_bytes(P, len(want)) == want else 'the buffer differs from the Model\'s'


def visit(d, name):
    v = d['v'].get(name, 0)
    d['v'][name] = v + 1
    return v


def common(cap, f, cc, d):
    """`Fr`, `In`, `Ob`, `Fix`, `Masks`; returns `(failure, bO)`."""
    r = fr(cap, f, cc, d) or in_ok(cap, d)
    if r:
        return r, None
    r, bO = ob_ok(cap, d)
    if r:
        return r, None
    return fix_ok(cap, d, bO[0]) or masks_ok(cap), bO


def pass_ok(cap, f, cc, d, k, want, kk=None):
    """`Pass X bO k xs`: `common`, `k < n`, `0x40`, `0x48`, the buffer; returns `(failure, bO)`."""
    r, bO = common(cap, f, cc, d)
    if r:
        return r, None
    sp, R = cap.x[2], d['R']
    if not k < d['n']:
        return 'k %d not below n %d' % (k, d['n']), None
    if cap.peek(sp + 0x40) != (k if kk is None else kk) or cap.peek(sp + 0x48) != (R[11] + 16 * k) & M64:
        return 'Pass: 0x40 or 0x48', None
    return buf_ok(cap, bO[0], want), bO


def cur(d, k, j):
    """`stepAt pt k j`, packed: advanced one step from the last visit of pass `k` (or from `outAt k`)."""
    c = d['cur']
    if c is None or c[0] != k or c[1] > j:
        c = [k, 0, bytearray(d['outs'][k])]
    while c[1] < j:
        step(c[2], d['pt'][k], 1 << k, c[1])
        c[1] += 1
    d['cur'] = c
    return bytes(c[2])


def cut_hd(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    k = visit(d, 'hd')
    d['v']['k'], d['v']['j'] = k, 0
    if not k < d['n']:
        return 'Hd: k %d not below n' % k
    r, bO = common(cap, f, cc, d)
    if r:
        return 'Hd %d: %s' % (k, r)
    x, R = cap.x, d['R']
    if x[24] != (R[11] + 16 * k) & M64 or x[25] != k:
        return 'Hd %d: s8 or s9' % k
    r = buf_ok(cap, bO[0], d['outs'][k + (1 if 'ek-hd-model' in MUT else 0)]) or hp_ok(cap, d, [bO], d['D'])
    return 'Hd %d: %s' % (k, r) if r else None


def cut_tl(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    k = d['v'].get('k', -1)
    j = visit(d, 'tl%d' % k)
    if not (8 <= k and j < 1 << k):
        return 'Tl %d %d: k below 8 or j past 2^k' % (k, j)
    r, bO = pass_ok(cap, f, cc, d, k, cur(d, k, j))
    if r:
        return 'Tl %d %d: %s' % (k, j, r)
    sp, x = cap.x[2], cap.x
    tab = scaled_new(d['pt'][k])
    cp, ptr, ln = cap.peek(sp + 0x1a0), cap.peek(sp + 0x1a8), cap.peek(sp + 0x1b0)
    if ln != len(tab) or cp < ln or ptr + 16 * cp >= 1 << 64 or cp == 0:
        return 'Tl %d %d: the Scaler\'s header' % (k, j)
    if cap.get_bytes(ptr, 16 * ln) != pack(tab[1:] + tab[:1] if 'ek-tl-tab' in MUT else tab):
        return 'Tl %d %d: the table' % (k, j)
    bT = (ptr, align_size(16 * cp))
    if ptr in d['live0'] or ptr == bO[0]:
        return 'Tl %d %d: the table\'s block not fresh' % (k, j)
    if cap.peek(sp + 0x168) != (ptr if 'ek-tl-cap' in MUT else cp):
        return 'Tl %d %d: 0x168' % (k, j)
    P, h = bO[0], 1 << k
    want = {19: ptr, 20: ln, 8: (P + 8 + 16 * j) & M64, 21: (P + 8 + 16 * (h + j)) & M64,
            22: (P + 8 + 32 * h - (16 if 'ek-tl-s6' in MUT else 0)) & M64}
    for i, v in want.items():
        if x[i] != v:
            return 'Tl %d %d: x%d' % (k, j, i)
    r = hp_ok(cap, d, [bO, bT], None)
    return 'Tl %d %d: %s' % (k, j, r) if r else None


def cut_pl(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    k = d['v'].get('k', -1)
    if visit(d, 'pl%d' % k):
        return 'Pl %d visited twice' % k
    if not 0 <= k < 8:
        return 'Pl %d: k not below 8' % k
    r, bO = pass_ok(cap, f, cc, d, k, d['outs'][k])
    if r:
        return 'Pl %d: %s' % (k, r)
    x, rk = cap.x, d['pt'][k]
    lim = (rk[1], rk[0]) if 'ek-pl-limb' in MUT else rk
    if (x[19], x[20]) != lim or x[6] != 16 << k or x[16] != 16 << (k + (1 if 'ek-pl-a6' in MUT else 0)):
        return 'Pl %d: s3, s4, t1 or a6' % k
    r = hp_ok(cap, d, [bO], d['D'])
    return 'Pl %d: %s' % (k, r) if r else None


def cut_in(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    k = d['v'].get('k', -1)
    j = visit(d, 'in%d' % k)
    if not (0 <= k < 8 and j < 1 << k):
        return 'In %d %d: k not below 8 or j past 2^k' % (k, j)
    r, bO = pass_ok(cap, f, cc, d, k, cur(d, k, j))
    if r:
        return 'In %d %d: %s' % (k, j, r)
    sp, x, P, h = cap.x[2], cap.x, bO[0], 1 << k
    for o, w in zip(PIECE_SLOTS, pieces(d['pt'][k])):
        if cap.peek(sp + o) != w:
            return 'In %d %d: the piece at 0x%x' % (k, j, o)
    want = {0x158: 0x0f0f0f0f0f0f0f0f, 0x108: 0x3333333333333333, 0x160: 0x5555555555555555,
            0x68: (P + 8 + 32 * h + (16 if 'ek-in-68' in MUT else 0)) & M64}
    for o, v in want.items():
        if cap.peek(sp + o) != v:
            return 'In %d %d: slot 0x%x' % (k, j, o)
    t1 = (P + 8 + 16 * (h + j + (1 if 'ek-in-cursor' in MUT else 0))) & M64
    if x[11] != (P + 8 + 16 * j) & M64 or x[6] != t1 or x[9] != 0xff00 or x[25] != 0xff000000:
        return 'In %d %d: a1, t1, s1 or s9' % (k, j)
    r = hp_ok(cap, d, [bO], d['D'])
    return 'In %d %d: %s' % (k, j, r) if r else None


def cut_lt(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    k = d['v'].get('k', -1)
    if visit(d, 'lt%d' % k):
        return 'Lt %d visited twice' % k
    r, bO = pass_ok(cap, f, cc, d, k, d['outs'][k + 1], kk=(k + 1 if 'ek-lt-k' in MUT else None))
    if r:
        return 'Lt %d: %s' % (k, r)
    r = hp_ok(cap, d, [bO], d['D'])
    return 'Lt %d: %s' % (k, r) if r else None


def cut_ret(cap):
    f, cc, d = ctx(cap)
    if d is None:
        return 'no EqKernelCutC snapshot'
    if visit(d, 'ret'):
        return 'Ret visited twice'
    r = fr(cap, f, cc, d) or in_ok(cap, d)
    if r:
        return 'Ret: ' + r
    want = d['outs'][d['n']]
    slot = d['R'][10]
    cp, ptr, ln = cap.peek(slot), cap.peek(slot + 8), cap.peek(slot + 16)
    if ln != 1 << d['n'] or cp < ln or ptr + 16 * cp >= 1 << 64:
        return 'Ret: EVecAtH: the header'
    if cap.get_bytes(ptr, len(want)) != want:
        return 'Ret: EVecAtH: the elements'
    bufs = [] if 'ek-ret-bufs' in MUT or cp == 0 else [(ptr, align_size(16 * cp))]
    if len(bufs) != 1:
        return 'Ret: EVecAtH: the result owns no block'
    bO = bufs[0]
    if bO[0] in d['live0'] or bO[0] + bO[1] > d['tau'] + d['D']:
        return 'Ret: the block not fresh or above tau + D'
    r = hp_ok(cap, d, [bO], d['D'])
    return 'Ret: ' + r if r else None


CUTS = {'ek-hd': (MOD, L(116), cut_hd), 'ek-tl': (MOD, L(150), cut_tl), 'ek-pl': (MOD, L(180), cut_pl),
        'ek-in': (MOD, L(357), cut_in), 'ek-lt': (MOD, L(110), cut_lt), 'ek-ret': (MOD, L(982), cut_ret)}
CONTRACTS = {'eq_kernel-cuts': [EqKernelCutC()]}
