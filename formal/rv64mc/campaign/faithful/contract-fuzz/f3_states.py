# Constructed states for track F's five F3/F4 contracts (`contracts/field_f3.py`, mirrors of
# `Shared/Contracts/Multilinear.lean` and `Field.lean`) and `StackPointC`, `StackClaimsDropC`, `ExtendClaimsC`
# (`contracts/field_f3b.py`), for the paths and placements the fixtures never reach (review of F3's statements, M1;
# rounds 2 and 3). Each state runs the image's function on `emu_fast` (windows on) and checks the contract's own
# Python `pre`, then, where `pre` holds, its `post` on a return, with the frame (no word of the caller's stack region
# or of the blocks in use it does not own changed outside the slot `Out`; a room heap's filler block, which nothing
# reads, is skipped), the allocator's `hi` at most `tau + D` for `alloc` and `tau` for `scoped`, the drop's
# `DropPost` (each owned block inside a hole, every other one outside) and `ExtendClaimsC`'s live set (`live_post`);
# or its exact stop on a halt (`stop_exact`, `Room` evaluated at the state's `tau`).
#
#   python3 -I f3_states.py HERE ELF unit [MUT...]          the reviewer's unit states and the overlap counterexamples
#   python3 -I f3_states.py HERE ELF stops [MUT...]         heaps whose only hole is the last `room` bytes
#   python3 -I f3_states.py HERE ELF random N SEED [only=F] [verbose] [MUT...]
#                                                           N random states per contract (or only `F`): slot and
#                                                           slices from the caller's stack and the blocks in use,
#                                                           overlaps included
#
# A state is unsound when `pre` holds and the post, the frame or the stop fails; a unit state is also checked against
# its expected `pre` verdict. The summary line counts both; exit status 1 if any. A mutation (`field_f3.py`'s header)
# is caught when its run reports an unsound state.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]
sys.path.insert(0, HERE)
import emu, emu_fast
from contracts import common
from contracts.common import BOT, TOP, ALLOC
from llff import align_size
args = sys.argv[4:]
N = SEED = 0
if MODE == 'random':
    N, SEED, args = int(args[0]), int(args[1]), args[2:]
VERB = 'verbose' in args
ONLY = [a[5:] for a in args if a.startswith('only=')]
args = [a for a in args if not a.startswith('only=') and a != 'verbose']
common.MUT.update(args)
from contracts import field_f3, field_f3b

SELF = ALLOC + 8
SP = 0xbfff0000; RET = 0x80000000
STK = 0x2000                 # the caller's stack region checked by the frame
ADDR = dict(mle=0x80002404, eqa=0x8001124c, so=0x800133bc, eqk=0x80013960, pow=0x800204a4, sp=0x800110d0,
            scd=0x80001ae8, ext=0x800011b0)
CON = dict(mle=field_f3.MultilinearEvalEC(), eqa=field_f3.EqAboveC(), so=field_f3.StackOffsetsC(),
           eqk=field_f3.EqKernelC(), pow=field_f3.PowersC(), sp=field_f3b.StackPointC(),
           scd=field_f3b.StackClaimsDropC(), ext=field_f3b.ExtendClaimsC())
OUT = dict(mle=24, eqa=0, so=32, eqk=24, pow=24, sp=24, scd=0, ext=24)
E = emu_fast.FastEmu(ELF)
E.windows = True
E.code_lo, E.code_hi = 0x80000000, 0x80040000


class Blocks:
    def __init__(self, bs):
        self.bs = bs
        self.live = {b: (s, 0) for b, s in bs}

    def block_at(self, a):
        for b, s in self.bs:
            if b <= a < b + s:
                return b, s, 0
        return None


class Unit:
    def __init__(self, regs, blocks, tau):
        self.regs, self.sp, self.emu, self.cap, self.data, self.tau = regs, regs[2], E, Blocks(blocks), None, tau

    def region(self, p, n):
        return 'caller stack' if self.sp <= p else 'other'


def heap(blocks=(), lo=None):
    """A heap whose blocks in use are `blocks` from `BOT`, one hole `[lo, TOP)` after them; `tau` is `lo`."""
    E.reset()
    lo = lo if lo is not None else BOT + sum(s for _, s in blocks)
    E.poke(ALLOC, lo - BOT); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, lo); E.poke(lo, TOP - lo); E.poke(lo + 8, 0)
    return list(blocks), lo


def hi_now():
    hs, p = [], E.peek(SELF + 8)
    while p and len(hs) < 100000:
        hs.append((p, E.peek(p)))
        p = E.peek(p + 8)
    return hs[-1][0] if hs and hs[-1][0] + hs[-1][1] == TOP else TOP


def holes():
    hs, p = [], E.peek(SELF + 8)
    while p and len(hs) < 100000:
        hs.append((p, E.peek(p)))
        p = E.peek(p + 8)
    return hs


def drop_post(blocks, own):
    """`DropPost`: every block of `own` inside a hole, every other block in use outside all holes."""
    hs = holes()
    for b, sz in blocks:
        inside = any(h <= b and b + sz <= h + n for h, n in hs)
        meet = any(b < h + n and h < b + sz for h, n in hs)
        if (b, sz) in own and not inside:
            return 'owned block %x+%d not freed' % (b, sz)
        if (b, sz) not in own and meet:
            return 'block %x+%d freed but not owned' % (b, sz)
    return None


def claims_heap(ws, cap=None, extra=(0x100,), hdr=None):
    """A `Vec<(StackWeight, E)>` of the weights `ws` (each `('eq', n)`, `('ring', np, nc)` or
    `('placed', np, nc, variables, index)`, a `Vec<E>`'s capacity `n` with length `n`), its outer buffer of capacity
    `cap` (default `len(ws)`), laid out from `BOT` in allocation order, then the blocks of sizes `extra` the drop does
    not own. Returns the blocks, `tau` and the header's address: `hdr` (default the caller's stack at `SP + 64`) or
    `('in', k, off)`, offset `off` inside block `k`."""
    cap = len(ws) if cap is None else cap
    lay, nxt = [], [BOT]
    def blk(n):
        if n == 0:
            return 8
        b = nxt[0]; lay.append((b, align_size(n))); nxt[0] += align_size(n)
        return b
    buf = blk(80 * cap)
    vecs = []
    for w in ws:
        caps = [w[1]] if w[0] == 'eq' else [w[1], w[2]]
        vecs.append([(c_, blk(16 * c_)) for c_ in caps])
    for n in extra:
        blk(n)
    bl, tau = heap(lay)
    def put_vec(a, c_, p):
        E.poke(a, c_); E.poke(a + 8, p); E.poke(a + 16, c_)
        put_e(p, [(k, k + 1) for k in range(c_)] if c_ else [])
    for k, (w, vs) in enumerate(zip(ws, vecs)):
        e = buf + 80 * k
        if w[0] == 'eq':
            E.poke(e, 1 << 63); put_vec(e + 8, *vs[0])
        elif w[0] == 'ring':
            E.poke(e, (1 << 63) + 1); put_vec(e + 8, *vs[0]); put_vec(e + 32, *vs[1])
        else:
            put_vec(e, *vs[0]); put_vec(e + 24, *vs[1]); E.poke(e + 48, w[3]); E.poke(e + 56, w[4])
        E.poke(e + 64, 0x1111 * (k + 1)); E.poke(e + 72, 0x2222 * (k + 1))
    a = SP + 64 if hdr is None else lay[hdr[1] if hdr[1] >= 0 else len(lay) + hdr[1]][0] + hdr[2]
    E.poke(a, cap); E.poke(a + 8, buf if cap else 8); E.poke(a + 16, len(ws))
    return bl, tau, a


def ext_heap(old, claims, pls, slog, extra_cap=0, room=None, arr=None, hdr=None, lay=None):
    """`extend_desugared`'s arguments: `self` holding the weights `old` (each an `Eq` point length, or `claims_heap`'s
    `('eq', n)`, `('ring', np, nc)`, `('placed', np, nc, variables, index)`), capacity `len(old) + extra_cap`; the
    iterator at `SP + 128`; the layout (placements `pls`, each `None` or `(variables, index)`, `stack_log` `slog`); the
    column claims `claims` (each `(column, point length)`). Blocks from `BOT`: `self`'s buffer and buffers (owned), the
    claims' points, the placements' buffer and a spare block of `0x800` bytes (not owned), then, with `room`, a filler
    block leaving the heap's last `room` bytes as its only hole. `hdr` (default `SP + 64`), `arr` (default `SP + 512`)
    and `lay` (default `SP + 256`) are addresses, or `(name, off)` inside the block `name`: `spare`, `pbuf`, `pt0`
    (the first claim's point), `buf` (`self`'s buffer)."""
    old = [('eq', w) if isinstance(w, int) else w for w in old]
    seq, nxt = [], [BOT]
    def blk(n):
        if n == 0:
            return 8
        b = nxt[0]; seq.append((b, align_size(n))); nxt[0] += align_size(n)
        return b
    cap = len(old) + extra_cap
    buf = blk(80 * cap)
    ovecs = [[(c_, blk(16 * c_)) for c_ in ([w[1]] if w[0] == 'eq' else [w[1], w[2]])] for w in old]
    cpts = [blk(16 * n) for _, n in claims]
    pbuf = blk(24 * len(pls))
    spare = blk(0x800)
    if room is not None:
        blk(TOP - room - nxt[0])
    bl, tau = heap(seq)
    named = dict(spare=spare, pbuf=pbuf, pt0=cpts[0] if cpts else 8, buf=buf)
    def at(x, d):
        return d if x is None else named[x[0]] + x[1] if isinstance(x, tuple) else x
    a, it, lp, arr = at(hdr, SP + 64), SP + 128, at(lay, SP + 256), at(arr, SP + 512)
    def put_vec(v, c_, p):
        E.poke(v, c_); E.poke(v + 8, p); E.poke(v + 16, c_)
        put_e(p, [(k, k + 7) for k in range(c_)])
    for k in range(192 // 8):
        E.poke(lp + 8 * k, 0)
    E.poke(lp + 0x60, len(pls)); E.poke(lp + 0x68, pbuf if pls else 8); E.poke(lp + 0x70, len(pls))
    E.poke(lp + 0xa8, slog)
    for k, pl in enumerate(pls):
        E.poke(pbuf + 24 * k, 0 if pl is None else 1)
        E.poke(pbuf + 24 * k + 8, 0 if pl is None else pl[0]); E.poke(pbuf + 24 * k + 16, 0 if pl is None else pl[1])
    for k, ((col, n), p) in enumerate(zip(claims, cpts)):
        put_e(p, [(3 * j + k, j) for j in range(n)])
    for k, ((col, n), p) in enumerate(zip(claims, cpts)):
        e = arr + 48 * k
        E.poke(e, n); E.poke(e + 8, p); E.poke(e + 16, n); E.poke(e + 24, col); E.poke(e + 32, 0x1000 + k)
        E.poke(e + 40, 0x2000 + k)
    for k, (w, vs) in enumerate(zip(old, ovecs)):
        e = buf + 80 * k
        if w[0] == 'eq':
            E.poke(e, 1 << 63); put_vec(e + 8, *vs[0])
        elif w[0] == 'ring':
            E.poke(e, (1 << 63) + 1); put_vec(e + 8, *vs[0]); put_vec(e + 32, *vs[1])
        else:
            put_vec(e, *vs[0]); put_vec(e + 24, *vs[1]); E.poke(e + 48, w[3]); E.poke(e + 56, w[4])
        E.poke(e + 64, 0x99 + k); E.poke(e + 72, k)
    E.poke(it, arr); E.poke(it + 8, arr + 48 * len(claims)); E.poke(it + 16, lp)
    E.poke(a, cap); E.poke(a + 8, buf if cap else 8); E.poke(a + 16, len(old))
    return bl, tau, {10: a, 11: it}


def live_post(blocks, own, bufs):
    """`live'.Perm (bufs ++ live.diff own)` against the allocator: the blocks in use after the call (`bufs` and the
    entry's not owned) and the hole list tile `[BOT, TOP)` exactly; each of `bufs` fresh or owned at entry."""
    want = sorted(set(bufs) | {b for b in blocks if b not in own})
    if len(want) != len(bufs) + len([b for b in blocks if b not in own]):
        return 'bufs repeat a block or meet one in use not owned'
    for b in bufs:
        if b in blocks and b not in own:
            return 'buf %x+%d was in use and not owned' % b
    segs = sorted(want + holes())
    p = BOT
    for b, n in segs:
        if b != p:
            return 'live set and holes do not tile the heap at %x (next %x+%d)' % (p, b, n)
        p = b + n
    return None if p == TOP else 'tiling ends at %x' % p


def put_e(p, es):
    for k, (a, b) in enumerate(es):
        E.poke(p + 16 * k, a); E.poke(p + 16 * k + 8, b)


stats = {'states': 0, 'pre held': 0, 'returns': 0, 'stops': 0, 'unsound': 0, 'pre verdict wrong': 0}


def go(label, f, regs, blocks, tau, want_pre=None, quiet=False):
    C = CON[f]
    E.x = [0] * 32; E.x[2] = SP
    for k, v in regs.items():
        E.x[k] = v
    c = Unit(list(E.x), blocks, tau)
    pre = C.pre(c)
    stats['states'] += 1
    msg = []
    if want_pre is not None and (pre is None) != want_pre:
        stats['pre verdict wrong'] += 1
        msg.append('PRE VERDICT WRONG (want %s)' % ('holds' if want_pre else 'fails'))
    if pre is not None:
        if not quiet or msg:
            print('%s: Pre fails (%s) %s' % (label, pre, ' '.join(msg)))
        return
    stats['pre held'] += 1
    c.data = C.snap(c) if hasattr(C, 'snap') else None
    own = C.own(c)
    lo_w = [(a, E.peek(a)) for a in range(SP, SP + STK, 8)] + \
        [(a, E.peek(a)) for b, s in blocks if (b, s) not in own and s <= 0x100000 for a in range(b, b + s, 8)]
    E.steps = 0
    try:
        E.run(ADDR[f], RET, 50000000)
        stats['returns'] += 1
        bad = C.post(c, E.x)
        if bad is None:
            n0 = OUT[f]
            for a, w in lo_w:
                if E.peek(a) != w and not (regs[10] <= a < regs[10] + n0):
                    bad = 'frame: word %x changed' % a
                    break
        if bad is None and C.shape == 'consume':
            bad = drop_post(blocks, own)
        if bad is None and hasattr(C, 'lean_bufs'):
            bad = live_post(blocks, own, C.lean_bufs(c))
        if bad is None:
            lim = tau + (C.D(c) if C.shape == 'alloc' else 0)
            if hi_now() > lim:
                bad = 'heap hi %x above tau + D %x' % (hi_now(), lim)
        how = 'ret'
    except emu.Halt:
        stats['stops'] += 1
        bad = C.stop(c, E.x, None)
        how = 'halt a0=%d' % E.x[10]
    if bad is not None:
        stats['unsound'] += 1
        msg.append('UNSOUND: %s' % bad)
    if not quiet or msg:
        print('%s: Pre holds; %s; %s' % (label, how, ' '.join(msg) or 'post holds'))


def unit():
    slot = SP + 64
    pt = lambda n: [(3 * k + 1, k ^ 5) for k in range(n)]
    # multilinear_eval::<E>: the review's counterexamples A to C (C1), the Err exits, empty slices
    bl, tau = heap(); put_e(slot, [(5, 7)])
    go('mle A slot = table, Ok', 'mle', {10: slot, 11: slot, 12: 1, 13: 8, 14: 0}, bl, tau, False)
    bl, tau = heap(); put_e(slot, [(5, 7), (1, 2), (3, 4)])
    go('mle B slot = table, Err', 'mle', {10: slot, 11: slot, 12: 3, 13: 8, 14: 0}, bl, tau, False)
    bl, tau = heap(); put_e(slot + 256, [(3, 0), (9, 1)]); put_e(slot, [(11, 13)])
    go('mle C slot = point', 'mle', {10: slot, 11: slot + 256, 12: 2, 13: slot, 14: 1}, bl, tau, False)
    bl, tau = heap([(BOT, 0x100)]); put_e(BOT + 8, [(5, 7)])
    go('mle slot and table in one block in use', 'mle', {10: BOT, 11: BOT + 8, 12: 1, 13: 8, 14: 0}, bl, tau, False)
    bl, tau = heap(); put_e(slot + 256, [(3, 0), (9, 1)]); put_e(slot + 512, [(11, 13)])
    go('mle apart', 'mle', {10: slot, 11: slot + 256, 12: 2, 13: slot + 512, 14: 1}, bl, tau, True)
    bl, tau = heap(); put_e(slot + 256, [(3, 0)]); put_e(slot + 512, pt(64))
    go('mle n = 64, t = 1 (Err)', 'mle', {10: slot, 11: slot + 256, 12: 1, 13: slot + 512, 14: 64}, bl, tau, True)
    bl, tau = heap(); put_e(slot + 256, pt(3)); put_e(slot + 512, pt(2))
    go('mle t = 3, n = 2 (Err)', 'mle', {10: slot, 11: slot + 256, 12: 3, 13: slot + 512, 14: 2}, bl, tau, True)
    bl, tau = heap()
    go('mle t = 0, n = 0 (Err), dangling', 'mle', {10: slot, 11: 8, 12: 0, 13: 8, 14: 0}, bl, tau, True)
    bl, tau = heap(); put_e(slot + 256, pt(1))
    go('mle t = 1, n = 0', 'mle', {10: slot, 11: slot + 256, 12: 1, 13: 3, 14: 0}, bl, tau, True)
    # stack_offsets: the overlap counterexamples, sizes at and above 64, empty
    for label, p, ns, want in (('so overlap, same address', slot, [5], False),
                               ('so overlap, slice at the log2 word', slot + 24, [5, 0], False)):
        bl, tau = heap()
        for k, v in enumerate(ns):
            E.poke(p + 8 * k, v)
        go(label, 'so', {10: slot, 11: p, 12: len(ns)}, bl, tau, want)
    for ns in ([65, 3, 64], [64], [63, 63, 1], [0, 0, 0], [130, 2, 66, 2], [5]):
        bl, tau = heap()
        for k, v in enumerate(ns):
            E.poke(slot + 64 + 8 * k, v)
        go('so %s' % ns, 'so', {10: slot, 11: slot + 64, 12: len(ns)}, bl, tau, True)
    bl, tau = heap(); go('so [] dangling', 'so', {10: slot, 11: 8, 12: 0}, bl, tau, True)
    bl, tau = heap(); go('so [] pointer 3', 'so', {10: slot, 11: 3, 12: 0}, bl, tau, True)
    # eq_above: d = 0, empty, coordinates at and above 64, the excluded panic
    for label, v, n, want, ptp in (('eqa v = 70, n = 72', 70, 72, True, slot + 64),
                                   ('eqa v = 0, n = 70', 0, 70, True, slot + 64),
                                   ('eqa d = 0', 3, 3, True, slot + 64), ('eqa v = 0, n = 0', 0, 0, True, 8),
                                   ('eqa v = 2, n = 5', 2, 5, True, slot + 64),
                                   ('eqa v = 4, n = 3 (panic, excluded)', 4, 3, False, slot + 64)):
        bl, tau = heap(); E.poke(slot, v); E.poke(slot + 8, 0xdeadbeefcafef00d); put_e(ptp, pt(n))
        go(label, 'eqa', {10: slot, 11: ptp, 12: n}, bl, tau, want)
    # eq_kernel: small, the Scaler table, the excluded n = 64 and the overlap
    for n in (0, 1, 3, 9):
        bl, tau = heap(); put_e(slot + 64, pt(n))
        go('eqk n = %d' % n, 'eqk', {10: slot, 11: slot + 64 if n else 8, 12: n}, bl, tau, True)
    bl, tau = heap(); put_e(slot + 64, pt(64))
    go('eqk n = 64 (excluded)', 'eqk', {10: slot, 11: slot + 64, 12: 64}, bl, tau, False)
    bl, tau = heap(); put_e(slot, [(3, 1), (4, 1)])
    go('eqk slot = point (excluded)', 'eqk', {10: slot, 11: slot, 12: 2}, bl, tau, False)
    # powers: empty, small, the slot in a heap hole (excluded), sizes past isize::MAX
    for n in (0, 1, 5):
        bl, tau = heap(); go('pow n = %d' % n, 'pow', {10: slot, 11: 0x1234, 12: 0x77, 13: n}, bl, tau, True)
    bl, tau = heap(); go('pow slot in a heap hole (excluded)', 'pow', {10: BOT + 0x40, 11: 3, 12: 5, 13: 8}, bl, tau,
                         False)
    for n in (1 << 60, 1 << 59, (1 << 63) // 16):
        bl, tau = heap(); go('pow n = 2^%d' % (n.bit_length() - 1), 'pow', {10: slot, 11: 3, 12: 5, 13: n}, bl, tau,
                             True)
    # stack_point (drafted `StackPointC`): small, d = 0, empty point, the excluded panic and overlaps
    for label, v, n, s_, want, q, p in (('sp v = 2, n = 3, stack_log 6', 2, 3, 6, True, slot + 64, slot + 128),
                                        ('sp d = 0', 3, 3, 3, True, slot + 64, slot + 128),
                                        ('sp empty point', 0, 0, 5, True, slot + 64, 8),
                                        ('sp v = 7 > stack_log 6 (panic, excluded)', 7, 3, 6, False, slot + 64,
                                         slot + 128),
                                        ('sp slot = point (excluded)', 1, 2, 4, False, slot + 64, slot),
                                        ('sp slot = placement (excluded)', 1, 2, 4, False, slot, slot + 128)):
        bl, tau = heap(); put_e(p, pt(n)); E.poke(q, v); E.poke(q + 8, 0xdeadbeefcafef00d)
        go(label, 'sp', {10: slot, 11: q, 12: p, 13: n, 14: s_}, bl, tau, want)
    # the review's StackPointPre gap (round 5): a point spanning two adjacent blocks in use, or straddling the heap's
    # bottom from the input window, is KeptH but not OffFree (excluded); one inside one block is OffFree
    for label, blocks_, p, want in (('sp point across two adjacent blocks (excluded)', [(BOT, 16), (BOT + 16, 16)], BOT,
                                     False),
                                    ('sp point across the heap bottom (excluded)', [(BOT, 32)], BOT - 16, False),
                                    ('sp point in one block', [(BOT, 32)], BOT, True)):
        bl, tau = heap(blocks_); put_e(p, pt(2)); E.poke(slot + 64, 1); E.poke(slot + 72, 5)
        go(label, 'sp', {10: slot, 11: slot + 64, 12: p, 13: 2, 14: 3}, bl, tau, want)
    # drop<Vec<(StackWeight, E)>> (drafted `StackClaimsDropC`): every weight, empty vectors, spare capacity, the header
    # on the stack or inside a block it does not own, and the excluded headers
    for label, ws, cap, hdr, want in (
            ('scd empty, cap 0', [], 0, None, True), ('scd empty, cap 3', [], 3, None, True),
            ('scd one Eq', [('eq', 3)], None, None, True), ('scd Eq with an empty point', [('eq', 0)], None, None, True),
            ('scd Ring', [('ring', 2, 4)], None, None, True), ('scd Ring, both empty', [('ring', 0, 0)], None, None, True),
            ('scd PlacedRing', [('placed', 3, 1, 5, 9)], None, None, True),
            ('scd PlacedRing, empty point', [('placed', 0, 2, 1, 1)], None, None, True),
            ('scd all three, spare capacity', [('eq', 1), ('ring', 1, 2), ('placed', 2, 2, 0, 0), ('eq', 5)], 7, None,
             True),
            ('scd header inside a block not owned', [('eq', 2), ('ring', 1, 1)], None, ('in', -1, 16), True),
            ('scd header inside its own buffer (excluded)', [('eq', 2)], 4, ('in', 0, 80 * 2), False),
            ('scd header inside a point buffer (excluded)', [('eq', 4)], None, ('in', 1, 8), False)):
        bl, tau, a = claims_heap(ws, cap, hdr=hdr)
        go(label, 'scd', {10: a}, bl, tau, want)
    bl, tau, a = claims_heap([('eq', 2)]); E.poke(a + 16, 2)
    go('scd len > cap (excluded)', 'scd', {10: a}, bl, tau, False)
    bl, tau, a = claims_heap([('eq', 2)]); E.poke(a, 4)
    go('scd outer block of another size (excluded)', 'scd', {10: a}, bl, tau, False)


    # extend_desugared (drafted `ExtendClaimsC`): skipped `None` placements, regrowth from 0 and from full, d = 0, the
    # `Fail` stops (a column past the placements, first or after pushes) and the excluded states
    P3 = [(2, 5), None, (4, 1)]
    for label, old, claims, pls, slog, extra, want in (
            ('ext nothing', [], [], [], 6, 0, True),
            ('ext two pushes from capacity 0', [], [(0, 3), (2, 1)], P3, 6, 0, True),
            ('ext None skipped', [], [(1, 2), (1, 0)], P3, 6, 0, True),
            ('ext full, regrows', [1, 2, 0, 1], [(0, 2), (2, 2), (0, 0)], P3, 6, 0, True),
            ('ext room left', [1], [(0, 2)], P3, 6, 3, True),
            ('ext d = 0', [], [(2, 4)], P3, 4, 0, True),
            ('ext column past placements (Fail)', [], [(3, 1)], P3, 6, 0, True),
            ('ext Fail after a push', [2], [(0, 1), (2, 1), (7, 2)], P3, 6, 0, True),
            ('ext empty placements, Fail', [], [(0, 1)], [], 6, 0, True),
            ('ext variables above stack_log (excluded)', [], [(2, 1)], P3, 3, 0, False)):
        bl, tau, regs = ext_heap(old, claims, pls, slog, extra)
        go(label, 'ext', regs, bl, tau, want)
    bl, tau, regs = ext_heap([], [(0, 1), (0, 1)], P3, 6, 0, arr=SP + 64 - 48)
    go('ext self header inside the claims (excluded)', 'ext', regs, bl, tau, False)
    bl, tau, regs = ext_heap([], [(0, 1), (0, 2)], P3, 6, 0, hdr=SP + 512 + 48 + 24)
    go('ext self header on the second claim (excluded)', 'ext', regs, bl, tau, False)
    bl, tau, regs = ext_heap([], [(0, 1)], P3, 6, 0, hdr=SP + 256 + 24)
    go('ext self header inside the layout (excluded)', 'ext', regs, bl, tau, False)


def stops():
    slot = SP + 64
    pt = lambda n: [(3 * k + 1, k ^ 5) for k in range(n)]
    def room_heap(room):
        return heap([(BOT, TOP - room - BOT)])
    for room, n in ((32, 0), (32, 3), (64, 3), (144, 3), (16 * 512, 9), (16 * 512 + 16, 9), (16 * 512 + 22528 + 16, 9),
                    (16 * 512 + 22528 + 32, 9)):
        bl, tau = room_heap(room); put_e(slot + 64, pt(n))
        go('eqk room %d n %d' % (room, n), 'eqk', {10: slot, 11: slot + 64, 12: n}, [], tau)
    for room, t, n in ((32, 8, 3), (144, 8, 3), (16 * 1024, 1024, 10), (16 * 1024 + 22528 + 16, 1024, 10),
                       (32, 3, 2)):
        bl, tau = room_heap(room); put_e(slot + 64, pt(n)); put_e(slot + 4096, pt(t))
        go('mle room %d t %d n %d' % (room, t, n), 'mle', {10: slot, 11: slot + 4096, 12: t, 13: slot + 64, 14: n}, [],
           tau)
    for room, n in ((32, 8), (64, 8), (80, 8), (32, 2), (16, 1)):
        bl, tau = room_heap(room)
        for k in range(n):
            E.poke(slot + 64 + 8 * k, k)
        go('so room %d n %d' % (room, n), 'so', {10: slot, 11: slot + 64, 12: n}, [], tau)
    for room, n in ((32, 8), (64, 8), (128, 8), (144, 8), (512, 64), (32, 0)):
        bl, tau = room_heap(room); go('pow room %d n %d' % (room, n), 'pow', {10: slot, 11: 3, 12: 5, 13: n}, [], tau)
    for room, v, n in ((32, 0, 8), (64, 0, 8), (128, 0, 8), (144, 0, 8), (512, 0, 64), (16, 4, 4)):
        bl, tau = room_heap(room); E.poke(slot, v); E.poke(slot + 8, 0x55); put_e(slot + 64, pt(n))
        go('eqa room %d d %d' % (room, n - v), 'eqa', {10: slot, 11: slot + 64, 12: n}, [], tau)
    # stack_point: P = alignSize(16 d) + alignSize(16 (n + d)); rooms below, between and at its two allocations
    for v, n, s_, rooms in ((2, 3, 6, (16, 48, 64, 80, 112, 160, 176, 192, 208)), (3, 3, 3, (16, 32, 48, 64, 80)),
                            (0, 0, 0, (16,)), (0, 0, 40, (64, 640, 1280, 1296)), (1, 8, 33, (256, 768, 1152, 1296))):
        for room in rooms:
            bl, tau = room_heap(room); put_e(slot + 128, pt(n)); E.poke(slot + 64, v); E.poke(slot + 72, 0x5a5a5a5a5)
            go('sp room %d v %d n %d stack_log %d' % (room, v, n, s_), 'sp',
               {10: slot, 11: slot + 64, 12: slot + 128 if n else 8, 13: n, 14: s_}, [], tau)


FUNS = tuple(ONLY) if ONLY else ('so', 'pow', 'eqa', 'eqk', 'mle', 'sp', 'scd', 'ext')


def go_ext_random(rng, k):
    """One random `extend_desugared` state (review round 3's six points): `self` empty, full, with spare capacity, of
    every weight variant; placements `None`, `Some`, at and above 64 variables, rarely above `stack_log`; columns in
    range and at or past the placements' length anywhere; the header, the claims and the layout in the caller's stack
    or in blocks, rarely overlapping each other or a buffer, the callee's stack, a hole or unaligned; heaps with no
    room limit or a hole of a random size."""
    slog = rng.randrange(0, 9) if rng.random() < 0.9 else rng.choice([63, 64, 65, 70])
    pls = []
    for _ in range(rng.choice([0, 1, 2, 3, 3, 4, 5])):
        if rng.random() < 0.3:
            pls.append(None)
        else:
            v = rng.randrange(0, slog + 1) if rng.random() < 0.95 else slog + rng.randrange(1, 3)
            pls.append((v, rng.getrandbits(64) if rng.random() < 0.5 else rng.getrandbits(8)))
    n = rng.choice([0, 1, 2, 3, 4, 5, 8, 13])
    ok = len(pls) + (0 if rng.random() < 0.7 else 2)
    claims = [(rng.randrange(0, max(ok, 1)) if rng.random() < 0.93 else len(pls) + rng.randrange(0, 2),
               rng.choice([0, 0, 1, 2, 3])) for _ in range(n)]
    old = [rng.choice([('eq', rng.randrange(0, 3)), ('ring', rng.randrange(0, 3), rng.randrange(0, 3)),
                       ('placed', rng.randrange(0, 3), rng.randrange(0, 3), rng.getrandbits(6), rng.getrandbits(64))])
           for _ in range(rng.choice([0, 0, 1, 2, 4, 5]))]
    extra = rng.choice([0, 0, 1, 3]) if old else rng.choice([0, 0, 2])
    def where(default, size):
        r = rng.random()
        if r < 0.5:
            return None
        if r < 0.9:
            return ('spare', 8 * rng.randrange(0, (0x800 - size) // 8))
        return rng.choice([SP - 0x100, BOT + 0x40000, default + 4])
    hdr, arr, lay = where(SP + 64, 24), where(SP + 512, 48 * n), where(SP + 256, 192)
    r = rng.random()
    if r < 0.08 and n:
        hdr = 'arr'
    elif r < 0.11:
        hdr = 'lay'
    elif r < 0.13 and n and claims[0][1]:
        hdr = ('pt0', 0)
    elif r < 0.15 and pls:
        hdr = ('pbuf', 0)
    room = None if rng.random() < 0.5 else 16 * rng.randrange(1, 300)
    if hdr in ('arr', 'lay'):
        tgt = hdr
        bl, tau, regs = ext_heap(old, claims, pls, slog, extra, room, arr, None, lay)
        base = E.peek(regs[11]) if tgt == 'arr' else E.peek(regs[11] + 16)
        bl, tau, regs = ext_heap(old, claims, pls, slog, extra, room, arr, base + 8 * rng.randrange(0, 4), lay)
    else:
        bl, tau, regs = ext_heap(old, claims, pls, slog, extra, room, arr, hdr, lay)
    go('ext random %d old %s claims %s pls %s slog %d extra %d room %s hdr %s arr %s lay %s' % (
        k, old, claims, pls, slog, extra, room, hdr, arr, lay), 'ext', regs, bl, tau, quiet=not VERB)


def ext_stops():
    P3 = [(2, 5), None, (4, 1)]
    for room in (16, 64, 128, 256, 320, 400, 480, 560, 640, 800):
        bl, tau, regs = ext_heap([], [(0, 3), (2, 1), (1, 1)], P3, 6, room=room)
        go('ext room %d' % room, 'ext', regs, bl, tau)
    for room in (16, 64, 320):
        bl, tau, regs = ext_heap([], [(0, 3), (5, 1)], P3, 6, room=room)
        go('ext room %d, then Fail' % room, 'ext', regs, bl, tau)


def rand_mode():
    rng = random.Random(SEED)
    blocks = [(BOT, 0x4000), (BOT + 0x4000, 0x4000), (BOT + 0x8000, 0x8000)]
    def place(size):
        """An 8-aligned address for `size` bytes: in the caller's stack or a block in use, in a small window so that
        objects often overlap; rarely the callee's stack, the heap's hole or unaligned."""
        r = rng.random()
        if r < 0.45:
            return SP + 0x100 + 8 * rng.randrange(64)
        if r < 0.9:
            b, s = blocks[rng.randrange(len(blocks))]
            return b + 8 * rng.randrange(64)
        if r < 0.94:
            return SP - 0x100 + 8 * rng.randrange(16)
        if r < 0.97:
            return BOT + 0x10000 + 8 * rng.randrange(64)
        return SP + 0x100 + 8 * rng.randrange(64) + 4
    def es(n):
        return [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    for f in FUNS:
        held0 = stats['pre held']
        for k in range(N):
            if f == 'ext':
                go_ext_random(rng, k)
                continue
            if f == 'scd':
                kinds = [rng.choice(['eq', 'ring', 'placed']) for _ in range(rng.randrange(0, 5))]
                ws = [('eq', rng.randrange(0, 4)) if t == 'eq' else ('ring', rng.randrange(0, 3), rng.randrange(0, 3))
                      if t == 'ring' else ('placed', rng.randrange(0, 3), rng.randrange(0, 3), rng.getrandbits(6),
                                           rng.getrandbits(64)) for t in kinds]
                cap = len(ws) + rng.choice([0, 0, 1, 3])
                r = rng.random()
                hdr = None if r < 0.5 else ('in', -1, 8 * rng.randrange(0, 30)) if r < 0.8 else \
                    ('in', rng.randrange(0, 2), 8 * rng.randrange(0, 4)) if r < 0.95 else ('in', -1, 4)
                bl, tau, a = claims_heap(ws, cap, hdr=hdr if not (hdr and hdr[1] >= 0 and cap == 0) else None)
                if rng.random() < 0.05:
                    E.poke(a + 16, cap + 1)
                go('scd random %d %s cap %d hdr %s' % (k, ws, cap, hdr), f, {10: a}, bl, tau, quiet=True)
                continue
            bl, tau = heap(blocks)
            if f == 'so':
                n = rng.choice([0, 1, 1, 2, 3, 4, 6])
                ns = [rng.choice([0, 1, 2, 3, 5, 8] if rng.random() < 0.95 else [63, 64, 65, 66]) for _ in range(n)]
                p = place(8 * n) if n else rng.choice([8, 3, place(8)])
                a = place(32)
                for j, v in enumerate(ns):
                    E.poke(p + 8 * j, v)
                regs = {10: a, 11: p, 12: n}
            elif f == 'pow':
                regs = {10: place(24), 11: rng.getrandbits(64), 12: rng.getrandbits(64), 13: rng.randrange(0, 24)}
            elif f == 'eqa':
                n = rng.randrange(0, 11)
                v = rng.randrange(0, n + 2)
                q, p = place(16), (place(16 * n) if n else 8)
                E.poke(q, v); E.poke(q + 8, rng.getrandbits(64)); put_e(p, es(n))
                regs = {10: q, 11: p, 12: n}
            elif f == 'eqk':
                n = rng.choice([0, 1, 2, 3, 4, 5, 9]) if rng.random() < 0.97 else 64
                p = place(16 * n) if n else 8
                put_e(p, es(min(n, 64)))
                regs = {10: place(24), 11: p, 12: n}
            elif f == 'sp':
                n = rng.randrange(0, 6)
                s_ = rng.randrange(0, 12) if rng.random() < 0.95 else rng.choice([63, 64, 70])
                v = rng.randrange(0, s_ + 2)
                q, p = place(16), (place(16 * n) if n else rng.choice([8, 3]))
                if n and rng.random() < 0.08:
                    p = rng.choice([BOT + 0x4000, BOT + 0x8000, BOT]) - 16 * rng.randrange(1, n + 1)
                put_e(p, es(n)) if n else None
                E.poke(q, v); E.poke(q + 8, rng.getrandbits(64))
                regs = {10: place(24), 11: q, 12: p, 13: n, 14: s_}
            else:
                n = rng.randrange(0, 6)
                t = 1 << n if rng.random() < 0.85 else rng.randrange(0, 9)
                tp, p = (place(16 * t) if t else 8), (place(16 * n) if n else 8)
                put_e(tp, es(t)); put_e(p, es(n))
                regs = {10: place(24), 11: tp, 12: t, 13: p, 14: n}
            go('%s random %d %s' % (f, k, {r: hex(v) for r, v in regs.items()}), f, regs, bl, tau, quiet=True)
        print('%s: %d states, Pre held at %d' % (f, N, stats['pre held'] - held0))


{'unit': unit, 'stops': lambda: (stops(), ext_stops()), 'random': rand_mode}[MODE]()
print('summary: %s %s, mutations %s: %s' % (MODE, '' if MODE != 'random' else 'N %d seed %d' % (N, SEED),
                                             ','.join(args) or '-', ', '.join('%s %d' % kv for kv in stats.items())))
sys.exit(1 if stats['unsound'] or stats['pre verdict wrong'] else 0)
