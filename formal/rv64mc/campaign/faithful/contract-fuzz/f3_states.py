# Constructed states for track F's five F3/F4 contracts (`contracts/field_f3.py`, mirrors of
# `Shared/Contracts/Multilinear.lean` and `Field.lean`), for the paths and placements the fixtures never reach (review
# of F3's statements, M1). Each state runs the image's function on `emu_fast` (windows on) and checks the contract's
# own Python `pre`, then, where `pre` holds, its `post` on a return (with the frame: no word of the caller's stack
# region or of the blocks in use changed outside the slot `Out`, and the allocator's `hi` at most `tau + D` for `alloc`,
# `tau` for `scoped`) or its exact stop on a halt (`stop_exact`, `Room` evaluated at the state's `tau`).
#
#   python3 -I f3_states.py HERE ELF unit [MUT...]          the reviewer's unit states and the overlap counterexamples
#   python3 -I f3_states.py HERE ELF stops [MUT...]         heaps whose only hole is the last `room` bytes
#   python3 -I f3_states.py HERE ELF random N SEED [MUT...] N random states per contract: slot and slices drawn from
#                                                           the caller's stack and the blocks in use, overlaps included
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
args = sys.argv[4:]
N = SEED = 0
if MODE == 'random':
    N, SEED, args = int(args[0]), int(args[1]), args[2:]
common.MUT.update(args)
from contracts import field_f3, field_f3b

SELF = ALLOC + 8
SP = 0xbfff0000; RET = 0x80000000
STK = 0x2000                 # the caller's stack region checked by the frame
ADDR = dict(mle=0x80002404, eqa=0x8001124c, so=0x800133bc, eqk=0x80013960, pow=0x800204a4, sp=0x800110d0)
CON = dict(mle=field_f3.MultilinearEvalEC(), eqa=field_f3.EqAboveC(), so=field_f3.StackOffsetsC(),
           eqk=field_f3.EqKernelC(), pow=field_f3.PowersC(), sp=field_f3b.StackPointC())
OUT = dict(mle=24, eqa=0, so=32, eqk=24, pow=24, sp=24)
E = emu_fast.FastEmu(ELF)
E.windows = True
E.code_lo, E.code_hi = 0x80000000, 0x80040000


class Blocks:
    def __init__(self, bs):
        self.bs = bs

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
    lo_w = [(a, E.peek(a)) for a in range(SP, SP + STK, 8)] + \
        [(a, E.peek(a)) for b, s in blocks for a in range(b, b + s, 8)]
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
    for room, n in ((32, 8), (128, 8), (144, 8), (32, 0)):
        bl, tau = room_heap(room); go('pow room %d n %d' % (room, n), 'pow', {10: slot, 11: 3, 12: 5, 13: n}, [], tau)
    for room, v, n in ((32, 0, 8), (128, 0, 8), (144, 0, 8), (16, 4, 4)):
        bl, tau = room_heap(room); E.poke(slot, v); E.poke(slot + 8, 0x55); put_e(slot + 64, pt(n))
        go('eqa room %d d %d' % (room, n - v), 'eqa', {10: slot, 11: slot + 64, 12: n}, [], tau)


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
    for f in ('so', 'pow', 'eqa', 'eqk', 'mle'):
        held0 = stats['pre held']
        for k in range(N):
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
            else:
                n = rng.randrange(0, 6)
                t = 1 << n if rng.random() < 0.85 else rng.randrange(0, 9)
                tp, p = (place(16 * t) if t else 8), (place(16 * n) if n else 8)
                put_e(tp, es(t)); put_e(p, es(n))
                regs = {10: place(24), 11: tp, 12: t, 13: p, 14: n}
            go('%s random %d %s' % (f, k, {r: hex(v) for r, v in regs.items()}), f, regs, bl, tau, quiet=True)
        print('%s: %d states, Pre held at %d' % (f, N, stats['pre held'] - held0))


{'unit': unit, 'stops': stops, 'random': rand_mode}[MODE]()
print('summary: %s %s, mutations %s: %s' % (MODE, '' if MODE != 'random' else 'N %d seed %d' % (N, SEED),
                                             ','.join(args) or '-', ', '.join('%s %d' % kv for kv in stats.items())))
sys.exit(1 if stats['unsound'] or stats['pre verdict wrong'] else 0)
