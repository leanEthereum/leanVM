# Wave L1b's unit-state fuzzer for the corrected `SpecExtendFormC` (`ProofF/Layout/Defs.lean`; `WFcommon.md` 5 and
# the rule that every path needs a state that reaches it). It runs `Vec<Form>::spec_extend` of the faithful image
# from constructed states that meet the Lean `SpecExtendPre`, checked conjunct by conjunct (`pre`), and checks every
# conjunct of `SpecExtendPost`: the value `fs ++ src`, the old elements' blocks kept (`bs' ~ bufs ++ ebs`), the
# returned blocks fresh or owned, the live set `bufs ++ live.diff own` (no block in use at entry freed but `own`),
# the capacity `specExtendCap`, the frame (`HeapW`: the callee's stack, `Out` the header, the allocator's static, the free heap, `own`), drift at most `D`, and the exact stop
# (`a0 = 2` only without `Room` at `P`). Standard library only.
#
#   python3 -I fuzz_l1b.py ELF MODE N SEED [MUTATION]
#
# MODE: `empty` (an empty source slice whose dangling pointer lies inside the header's range: the case the frozen
# `Pre` excluded), `reserve` (`cap - len < n`: `do_reserve_and_handle` runs), `noreserve` (`n <= cap - len`), `full`
# (`reserve` on a nearly full heap: the stops). MUTATION: `pre-apart` restores the frozen `Pre`'s unconditional
# apartness of the slice from the header (every `empty` state then fails `pre`), `cap-off` expects one more than
# `specExtendCap` (every return fails), `stop-loose` accepts no stop (every stop fails), `as-cap-off` expects one more than `capTo` (every
# `as-*` return fails).
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu
from llff import align_size
from bcmodel import hi as top_of
from contracts.layout import read_forms, read_form, read_slice, clone_cost, add_scaled, cap_to, Bad

ELF, MODE, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
MUT = sys.argv[5] if len(sys.argv) > 5 else ''
BOT, TOP, ALLOC, SELF = 0x20000000, 0x78000000, 0xa0002008, 0xa0002010
SP, STACKLIM, RET = 0xbfff0000, 0xb0000000, 0x80000000
HDR, SRC = SP + 64, SP + 256
rng = random.Random(SEED)
E = emu.Emu(ELF)
F = {}
for line in open(os.path.join(HERE, '../../../Rv64mc/GenF/index.tsv')).read().splitlines()[1:]:
    mod, _, addr = line.split('\t')[:3]
    F[mod] = int(addr, 16)
ENTRY = F['Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend']
stats = {}


def bump(k):
    stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a)
    bump('FAIL')


def spec_extend_cap(cap, ln, k):
    return cap if k <= cap - ln else max(2 * cap, ln + k, 4)


class Heap:
    """Blocks laid out from `BOT`, a hole after some of them, then a final hole to `TOP` (small when `full`)."""
    def __init__(self):
        self.a, self.live, self.holes = BOT, [], []

    def block(self, n):
        s = align_size(n)
        if rng.random() < 0.3 and (not self.holes or self.holes[-1][0] + self.holes[-1][1] != self.a):
            h = 8 * rng.randrange(2, 12)
            self.holes.append((self.a, h)); self.a += h
        b = self.a
        self.live.append((b, s)); self.a += s
        return b

    def close(self, full):
        if self.holes and self.holes[-1][0] + self.holes[-1][1] == self.a:
            self.live.append((self.a, 16)); self.a += 16
        gap = rng.choice([16, 48, 96, 200, 400]) if full else TOP - self.a
        if gap < TOP - self.a:
            self.live.append((self.a, TOP - gap - self.a))
        self.holes.append((TOP - gap, gap))
        E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
        nxt = SELF + 8
        for a, s in self.holes:
            E.poke(nxt, a); E.poke(a, s); nxt = a + 8
        E.poke(nxt, 0)
        E.poke(ALLOC, sum(s for _, s in self.live))


def rand_form():
    return tuple((tuple(rng.getrandbits(20) for _ in range(rng.choice([0, 0, 1, 2, 3]))),
                  (rng.getrandbits(64), rng.getrandbits(64))) for _ in range(rng.choice([0, 1, 1, 2, 3])))


def put_form(H, at, f):
    """`f` at `at` (24 bytes), its terms' buffer and monomials in fresh blocks of `H` (capacity = length)."""
    if not f:
        E.poke(at, 0); E.poke(at + 8, 8); E.poke(at + 16, 0)
        return
    tp = H.block(40 * len(f))
    E.poke(at, len(f)); E.poke(at + 8, tp); E.poke(at + 16, len(f))
    for j, (m, (c0, c1)) in enumerate(f):
        t = tp + 40 * j
        if m:
            mp = H.block(8 * len(m))
            for i, v in enumerate(m):
                E.poke(mp + 8 * i, v)
            E.poke(t, len(m)); E.poke(t + 8, mp); E.poke(t + 16, len(m))
        else:
            E.poke(t, 0); E.poke(t + 8, 8); E.poke(t + 16, 0)
        E.poke(t + 24, c0); E.poke(t + 32, c1)


def in_block(live, a, n):
    return any(b <= a and a + n <= b + s for b, s in live)


def apart(a, n, b):
    return a + n <= b[0] or b[0] + b[1] <= a


def pre(live, own, ebs, sbs, src, lo, hi):
    """`SpecExtendPre`'s conjuncts, in order; the `HdrH` and `SrcH` stack cases (`HDR`, `SRC` above `SP`)."""
    if HDR % 8 or not SP <= HDR:
        return 'HdrH'
    if E.peek(HDR) and own != [(E.peek(HDR + 8), align_size(24 * E.peek(HDR)))]:
        return 'own = oldBlocks'
    try:
        fs, bs = read_forms(E, HDR)
    except Bad as b:
        return 'FormsAtH: %s' % b
    if bs != own + ebs:
        return 'FormsAtH blocks'
    if any(b not in live or b in own or not apart(HDR, 24, b) for b in ebs):
        return 'element blocks'
    if hi != lo + 24 * len(src):
        return 'end'
    if src and (lo % 8 or not SP <= lo):
        return 'SrcH'
    if (MUT == 'pre-apart' or src) and not (HDR + 24 <= lo or hi <= HDR):
        return 'slice meets header'
    try:
        s2, sb2 = read_slice(E, lo, len(src))
    except Bad as b:
        return 'FormSliceAtH: %s' % b
    if s2 != list(src) or sb2 != sbs or any(b not in live or b in own or not apart(HDR, 24, b) for b in sbs):
        return 'source blocks'
    return None


def case():
    H = Heap()
    fs = [rand_form() for _ in range(rng.randrange(0, 4))]
    src = [] if MODE == 'empty' else [rand_form() for _ in range(rng.randrange(1, 4))]
    n, ln = len(src), len(fs)
    if MODE in ('reserve', 'full'):
        cap = rng.randrange(ln, ln + n)
    else:
        cap = ln + rng.randrange(n, n + 3) if MODE == 'noreserve' else ln + rng.randrange(0, 3)
    ptr = H.block(24 * cap) if cap else 8
    own = [(ptr, align_size(24 * cap))] if cap else []
    E.poke(HDR, cap); E.poke(HDR + 8, ptr); E.poke(HDR + 16, ln)
    k0 = len(H.live)
    for k, f in enumerate(fs):
        put_form(H, ptr + 24 * k, f)
    ebs = H.live[k0:]
    k1 = len(H.live)
    for k, f in enumerate(src):
        put_form(H, SRC + 24 * k, f)
    sbs = H.live[k1:]
    H.close(MODE == 'full')
    live, holes = list(H.live), list(H.holes)
    lo = HDR + 8 if MODE == 'empty' else SRC
    hi = lo + 24 * n
    p = pre(live, own, ebs, sbs, src, lo, hi)
    if p:
        fail('pre', p)
        return
    P = (0 if n <= cap - ln else align_size(24 * max(2 * cap, ln + n, 4))) + sum(clone_cost(f) for f in src)
    tau = top_of(holes, TOP)
    room = tau + P + 16 <= TOP
    E.x = [rng.getrandbits(64) for _ in range(32)]
    E.x[0], E.x[2], E.x[10], E.x[11], E.x[12] = 0, SP, HDR, lo, hi
    saved = list(E.x)
    E.written, E.steps = set(), 0
    try:
        E.run(ENTRY, RET)
        r = 'ret'
    except emu.Halt:
        r = 'halt%d' % E.x[10]
    except emu.Fault as e:
        r = 'fault:%s' % e
    if r.startswith('halt'):
        if MUT == 'stop-loose' or r != 'halt2' or room:
            fail('stop', r, 'room' if room else 'no room')
        else:
            bump('stop ok')
        return
    if r != 'ret':
        fail('run', r)
        return
    if any(E.x[k] != saved[k] for k in [2, 8, 9] + list(range(18, 28))):
        fail('abi')
        return
    for a in E.written:
        if not (STACKLIM <= a < SP or HDR <= a < HDR + 24 or ALLOC <= a < ALLOC + 48 or
                in_block(own, a, 1) or (BOT <= a < TOP and not in_block(live, a, 1))):
            fail('frame', hex(a))
            return
    try:
        hs, bs = read_forms(E, HDR)
    except Bad as b:
        fail('post FormsAtH', b)
        return
    if hs != fs + src:
        fail('post value')
        return
    if E.peek(HDR) != spec_extend_cap(cap, ln, n) + (1 if MUT == 'cap-off' else 0):
        fail('post capacity', E.peek(HDR), spec_extend_cap(cap, ln, n))
        return
    rest = list(bs)
    for b in ebs:
        if b not in rest:
            fail('post old element block lost')
            return
        rest.remove(b)
    if any(b in live and b not in own for b in rest):
        fail('post bufs not fresh or recycled')
        return
    holes2, q = [], E.peek(SELF + 8)
    while q and len(holes2) < 1000:
        holes2.append((q, E.peek(q))); q = E.peek(q + 8)
    for b in live:
        if b not in own and any(h <= b[0] < h + z for h, z in holes2):
            fail('post a block in use at entry freed')
            return
    kept = [b for b in own if b in rest]
    want_used = sum(s for _, s in live) - sum(s for b in own if b not in kept for s in [b[1]]) + \
        sum(s for b in rest if b not in kept for s in [b[1]])
    if E.peek(ALLOC) != want_used:
        fail('post live set (used)', E.peek(ALLOC), want_used)
        return
    if any(b + s > tau + P for b, s in rest if (b, s) not in kept):
        fail('drift above D')
        return
    bump('ok ' + ('reserve' if n > cap - ln else 'no reserve'))


def as_case():
    """`add_scaled(self, other, w)`: `self` (sorted distinct monomials) at `HDR`, `other` at `SRC`, weight `w`."""
    H = Heap()
    pool = sorted({tuple(rng.randrange(0, 6) for _ in range(rng.randrange(0, 3))) for _ in range(12)})
    fm = sorted(rng.sample(pool, rng.randrange(0, min(4, len(pool)) + 1)))
    f = tuple((m, (rng.getrandbits(64), rng.getrandbits(64))) for m in fm)
    if MODE == 'as-grow':
        gm = [m for m in pool if m not in fm][:rng.randrange(1, 4)] or [(99,)]
    else:
        gm = rng.sample(pool, rng.randrange(1, 4))
    g = tuple((m, (rng.getrandbits(64), rng.getrandbits(64))) for m in gm)
    cap = len(f) if MODE == 'as-grow' else len(f) + len(g) + rng.randrange(0, 3)
    for at, t, cp in ((HDR, f, cap), (SRC, g, len(g))):
        tp = H.block(40 * cp) if cp else 8
        E.poke(at, cp); E.poke(at + 8, tp); E.poke(at + 16, len(t))
        for j, (m, (c0, c1)) in enumerate(t):
            q = tp + 40 * j
            mp = H.block(8 * len(m)) if m else 8
            for i, v in enumerate(m):
                E.poke(mp + 8 * i, v)
            for o, v in ((0, len(m)), (8, mp), (16, len(m)), (24, c0), (32, c1)):
                E.poke(q + o, v)
    H.close(False)
    live = list(H.live)
    _, own = read_form(E, HDR)
    w = (rng.getrandbits(64), rng.getrandbits(64))
    E.x = [rng.getrandbits(64) for _ in range(32)]
    E.x[0], E.x[2], E.x[10], E.x[11], E.x[12], E.x[13] = 0, SP, HDR, SRC, w[0], w[1]
    E.written, E.steps = set(), 0
    try:
        E.run(F['Verifier.Layout.Form.AddScaled'], RET)
    except (emu.Halt, emu.Fault) as e:
        fail('run', e)
        return
    h, bs = read_form(E, HDR)
    if h != add_scaled(f, g, w):
        fail('post value')
        return
    if any(b in live and b not in own for b in bs):
        fail('post bufs not fresh or recycled')
        return
    if E.peek(HDR) != cap_to(cap, len(h)) + (1 if MUT == 'as-cap-off' else 0):
        fail('post capacity', E.peek(HDR), cap_to(cap, len(h)))
        return
    bump('ok ' + ('grow' if E.peek(HDR) > cap else 'no grow'))


for _ in range(N):
    as_case() if MODE.startswith('as-') else case()
print('fuzz_l1b %s n=%d seed=%d mutation=%s: %s' % (MODE, N, SEED, MUT or '-', ' '.join(
    '%s=%d' % kv for kv in sorted(stats.items()))))
