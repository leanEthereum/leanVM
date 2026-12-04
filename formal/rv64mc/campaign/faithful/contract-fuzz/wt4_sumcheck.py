# Unit fuzz of `sumcheck`'s cut predicates (`ProofF/Transcript/Sumcheck/Defs.lean`, the twins `contracts/t4sc.py`)
# from constructed states, reaching the paths the fixtures never do: every `Err` source (the stream exhausted at a
# `None` round's `next_scalar`, at either round's `next_scalars`, at the grind's nonce; a proof of work short, checked),
# zero rounds, `count = 2` without an equality (no grind, label 212), grinds of one and two bits (counts 10 and 17),
# `absorb`'s panic (a ground challenge waiting at entry), and a heap with a small top hole (the point's, the head's, a
# tail's or the polynomial's allocation fails: the `halt` stop). `grow_one` (456 to 466) and `panic_bounds_check`
# (537 to 541) are never reached: the point's capacity is the rounds' and `n_pending <= 4`. Adversarial placements
# (`Pre` allows each): the slot on the equalities (at their start or inside), the equalities at the stack window's end,
# inside the proof's stream buffer, the transcript and the slot in a heap block, an empty slice's pointer dangling;
# the equalities touching the slot on either side, the equalities or the slot at the caller's `sp`, the transcript
# touching the equalities and the slot, the transcript, the slot and the equalities in one block in use (three orders,
# and the slot on the equalities there), the equalities on the `Proof` itself (at most one stream scalar, two rounds:
# its header read as `Option<E>`s).
#
#   python3 -I wt4_sumcheck.py HERE ELF N SEED [MUT,...]
#
# The proof's stream (0 to `rounds * count + 2` random scalars) and the equalities (in a heap block, on the caller's
# stack, or under the slot itself, which `Pre` allows) are allocated through the image's `allocate_first_fit` from an
# empty heap (the blocks in use exact), in half the cases among pad blocks most of which are freed before the call (a
# hole list with interior holes, as every fixture's); the slot and the transcript on the caller's stack. Where `SumcheckC`'s `Pre`
# holds (`t4sc.SumcheckScC.pre`), each cut of `t4sc.CUTS` is checked at its label through a shim of capture's state
# (`Shim`: the registers, memory, the blocks in use tracked at each allocator entry and return, the heap's top, the
# frame with the entry registers and the snapshot; `FrameW` from the words written so far, against `HeapW`). Per case
# also: the stop only without `Room` for `sumcheckP` or at the Model's panic, else a return through `Ret` exactly once,
# through `Er` exactly once where the Model fails, `Rd k` once per round reached. Visits are tabulated per cut and
# shape.
#
# `ONP=1` forces the `Proof`-struct placement (the mixed draw rarely meets its shape): every case takes `on_proof`, one
# or two rounds, at most one stream scalar, and `count = 2` half the time.
import sys, random, time, os
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
sys.path.insert(0, HERE)
import emu, emu_fast
from llff import align_size
from contracts import common
if len(sys.argv) > 5:
    common.MUT.update(sys.argv[5].split(','))
from contracts import t2b, t4sc

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbfff0000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
SC = 0x80012b44; AFF = 0x80000c3c; DEALLOC = 0x800009a4
TR, ARR = SP + 0x80, SP + 0x300
ONP = os.environ.get('ONP') == '1'
PLACES = ['heap', 'heap', 'stack', 'slot', 'slot_mid', 'edge', 'heap_tr', 'proof', 'eq_after_slot', 'eq_before_slot',
          'low', 'slot_low', 'tr_touch', 'one_block', 'one_block_on', 'on_proof']
EDGE = 0xc0000000  # the stack window's end
M64 = (1 << 64) - 1
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats, cutstats = {}, {}


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', *a, flush=True); bump('FAIL')


def go(pc, args, limit=200_000_000, entry=None):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    if entry is not None:
        saved[1] = RET
        entry(list(saved))
    E.written = set(); E.steps = 0
    try:
        r = E.run(pc, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)


def empty_heap():
    E.poke(ALLOC, 0); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, BOT); E.poke(BOT, TOP - BOT); E.poke(BOT + 8, 0)


def holes():
    hs = []; pnt = E.peek(SELF + 8)
    while pnt: hs.append((pnt, E.peek(pnt))); pnt = E.peek(pnt + 8)
    return hs


def hi():
    return next((a for a, z in holes() if a + z == TOP), TOP)


live = {}


def alloc(n):
    sret = SP + 0x2000
    r = go(AFF, [sret, SELF, 8, n])
    if r != 'ret' or not E.peek(sret + 8): return None
    p, z = E.peek(sret), E.peek(sret + 16)
    E.poke(ALLOC, E.peek(ALLOC) + z)
    live[p] = align_size(n)
    return p


def put_vec(h, cap, ptr, ln):
    E.poke(h, cap); E.poke(h + 8, ptr); E.poke(h + 16, ln)


class Cap:
    def __init__(self): self.live = {b: (z, 0) for b, z in live.items()}

    def block_at(self, a):
        for b, (z, q) in self.live.items():
            if b <= a < b + z: return b, z, q
        return None


class Call:
    def __init__(self, regs):
        self.regs, self.sp, self.emu, self.cap, self.bad = regs, SP, E, Cap(), []
        self.con = t4sc.SumcheckScC()
        self.region = lambda p, n: '-'


class Frame:
    def __init__(self, call):
        self.seq0, self.sp, self.regs, self.cons = 1, SP, call.regs, [call]


class Shim:
    """What `t4sc`'s cut predicates read of `capture.py`'s state."""
    def __init__(self, frame, live0, slot):
        self.stack, self.errs, self.pend, self.live0, self.slot = [frame], [], {}, live0, slot
        self.live = {b: (z, 0) for b, z in live.items()}

    x = property(lambda self: E.x)
    hi = property(lambda self: hi())

    def __getattr__(self, k): return getattr(E, k)

    def frame_bad(self):
        """`FrameW (HeapW ...)`: the words written outside the callee's stack, the slot, the transcript, the
        allocator's static and the heap outside the entry's blocks in use."""
        bad = []
        for w in E.written:
            if STACKLIM <= w < SP or self.slot <= w < self.slot + 40 or TR <= w < TR + 360:
                continue
            if ALLOC <= w < ALLOC + STAT:
                continue
            if BOT <= w < TOP and not any(b <= w < b + z for b, z in self.live0.items()):
                continue
            bad.append(w)
        return bad

    def on_aff(self, em):
        self.pend[em.x[1]] = (em.x[10], em.x[2])

    def on_ret(self, em, ra):
        res, sp = self.pend.get(ra, (None, None))
        if res is None or em.x[2] != sp: return
        del self.pend[ra]
        if E.peek(res + 8): self.live[E.peek(res)] = (E.peek(res + 16), 1)

    def on_dealloc(self, em):
        b, z = em.x[11], align_size(em.x[13])
        if self.live.get(b, (None,))[0] != z: self.errs.append('deallocate %x+%d: not in use' % (b, z))
        self.live.pop(b, None)


def put_sponge(a, ground):
    for k in range(25): E.poke(a + 24 + 8 * k, rng.getrandbits(64))
    for k in range(4):
        for o in (0, 8, 16): E.poke(a + 224 + 24 * k + o, rng.getrandbits(64))
    E.poke(a + 320, rng.randrange(0, 5))
    E.poke(a, 1 if ground else 0); E.poke(a + 8, rng.getrandbits(64)); E.poke(a + 16, rng.getrandbits(64))


KINDS = ['ok', 'ok', 'ok', 'short', 'short', 'zero', 'panic', 'noroom', 'two']


def case():
    global TR
    E.reset(); live.clear(); empty_heap()
    TR = SP + 0x80
    kind = rng.choice(KINDS)
    count = 2 if kind == 'two' else rng.choice([2, 3, 4, 5, 10, 17])
    rounds = 0 if kind == 'zero' else rng.randrange(1, 5)
    eqs = [None if (kind == 'two' or rng.random() < 0.5) else (rng.getrandbits(64), rng.getrandbits(64))
           for _ in range(rounds)]
    need = rounds * count + 2
    ns = rng.randrange(0, need) if kind == 'short' else need
    if ONP:
        rounds = rng.randrange(1, 3); ns = rng.randrange(0, 2); eqs = eqs[:rounds] + [None] * (rounds - len(eqs))
        if rng.random() < 0.5: count = 2
    holes_ = rng.random() < 0.5
    pads = [alloc(rng.choice([16, 32, 64, 96, 160, 320])) for _ in range(rng.randrange(1, 4) if holes_ else 0)]
    q = alloc(48)
    if holes_ and rng.random() < 0.7: pads.append(alloc(rng.choice([16, 48, 96, 400])))
    sb = alloc(16 * ns) if ns else 8
    for k in range(ns):
        E.poke(sb + 16 * k, rng.getrandbits(64)); E.poke(sb + 16 * k + 8, rng.getrandbits(64))
    put_vec(q, ns, sb, ns)
    put_vec(q + 24, 0, 8, 0)
    place = 'on_proof' if ONP else rng.choice(PLACES)
    poke = True
    slot = SP + 0x40
    if place == 'heap' and rounds:
        eb = alloc(24 * rounds)
    elif place == 'slot':
        eb = slot = ARR
    elif place == 'slot_mid':
        eb = ARR
        slot = ARR + 8 * rng.randrange(0, 3 * max(rounds, 1))
    elif place == 'edge':
        eb = EDGE - 24 * rounds
    elif place == 'heap_tr':
        blk = alloc(360 + 40)
        TR, slot = (blk, blk + 360) if rng.random() < 0.5 else (blk + 40, blk)
        eb = alloc(24 * rounds) if rounds else 8
    elif place == 'eq_after_slot':
        eb = slot + 40; TR = eb + 24 * rounds
    elif place == 'eq_before_slot':
        slot = ARR + 24 * rounds; eb = ARR
    elif place == 'low':          # the equalities at the caller's sp, the slot right after, then the transcript
        eb = SP; slot = SP + 24 * rounds; TR = slot + 40
    elif place == 'slot_low':     # the slot at the caller's sp, the transcript touching it
        slot = SP; TR = SP + 40; eb = TR + 360
    elif place == 'tr_touch':     # the transcript touching the equalities on both sides
        eb = ARR; TR = ARR + 24 * rounds; slot = TR + 360
    elif place == 'one_block':    # the transcript, the slot and the equalities in one block in use
        blk = alloc(360 + 40 + 24 * rounds + 16)
        o = rng.randrange(3)
        if o == 0: TR, slot, eb = blk, blk + 360, blk + 400
        elif o == 1: eb, TR, slot = blk, blk + 24 * rounds, blk + 24 * rounds + 360
        else: slot, eb, TR = blk, blk + 40, blk + 40 + 24 * rounds
    elif place == 'one_block_on':  # in one block, the slot on the equalities
        blk = alloc(360 + 40 + 24 * rounds + 16)
        TR, eb = blk, blk + 360
        slot = eb + 8 * rng.randrange(0, 3 * max(rounds, 1))
    elif place == 'on_proof' and rounds <= 2 and ns <= 1:   # the equalities on the `Proof`'s stream header
        eb = q
        eqs = ([None] if ns == 0 else [(sb, 1)]) + [None] * (rounds - 1)
        poke = False
        bump('placed on the Proof')
    elif place == 'proof' and ns >= 2 * rounds and rounds:
        eb = sb + 16 * rng.randrange(0, ns - 2 * rounds + 1)
    else:
        eb = ARR if rounds else 8
    if not rounds and rng.random() < 0.5:
        eb = rng.choice([1, 8, 0xdead0, 0xfffffffffffffff8, EDGE])   # an empty slice's pointer, dangling
    for k, e_ in (enumerate(eqs) if poke else []):
        E.poke(eb + 24 * k, 0 if e_ is None else 1)
        E.poke(eb + 24 * k + 8, rng.getrandbits(64) if e_ is None else e_[0])
        E.poke(eb + 24 * k + 16, rng.getrandbits(64) if e_ is None else e_[1])
    for p_ in pads:
        if rng.random() < 0.7:
            z = live.pop(p_)
            if go(DEALLOC, [SELF, p_, 8, z]) != 'ret': sys.exit('pad free')
            E.poke(ALLOC, E.peek(ALLOC) - z)
    if kind == 'noroom':
        alloc(TOP - hi() - rng.choice([16, 32, 48, 64, 96, 128, 256]))
    put_sponge(TR, kind == 'panic')
    E.poke(TR + 328, q); E.poke(TR + 336, 0); E.poke(TR + 344, 0)
    E.poke(TR + 352, rng.choice([0, 1, 1, 1]) | (rng.getrandbits(56) << 8))
    claim = (rng.getrandbits(64), rng.getrandbits(64))
    args = [slot, TR, claim[0], claim[1], count, eb, rounds]
    regs = [0] * 32
    regs[2], regs[10:17] = SP, args
    call = Call(regs); call.tau = hi()
    pre = call.con.pre(call)
    if pre is not None:
        bump('excluded (%s) %s' % (pre, place)); return
    live0 = dict(live)
    shim = Shim(Frame(call), live0, slot)
    hk = {}
    seen = {}
    sh = [None]

    def add(pc, fn): hk.setdefault(pc, []).append(fn)
    for name, (_m, pc, pred) in t4sc.CUTS.items():
        def chk(em, name=name, pred=pred):
            call.bad = shim.frame_bad()
            res = pred(shim)
            cutstats[(name, sh[0])] = cutstats.get((name, sh[0]), 0) + 1
            seen[name] = seen.get(name, 0) + 1
            if res is not None: shim.errs.append('cut %s: %s' % (name, res))
        add(pc, chk)
    add(DEALLOC, shim.on_dealloc)

    def on_aff(em):
        shim.on_aff(em)
        ra = em.x[1]
        if ra in hk: sys.exit('allocator return on a hooked pc %x' % ra)
        E.hooks[ra] = lambda em2, ra=ra: shim.on_ret(em2, ra)
    hk[AFF] = [on_aff]
    E.hooks = {pc: (fs[0] if len(fs) == 1 else (lambda em, fs=fs: [f(em) for f in fs])) for pc, fs in hk.items()}

    def entry(rs):
        call.regs[:] = rs; call.regs[2] = SP
        call.data = call.con.snap(call)
        d = call.data.x
        sh[0] = '%s c%d n%d %s%s %s' % (kind, min(count, 10), min(rounds, 1), place, ' holes' if holes_ else '',
                                         d['kind'])
    r = go(SC, args, entry=entry)
    E.hooks = {}
    d = call.data.x
    want = d['kind']
    for e_ in shim.errs[:3]: fail(e_, sh[0])
    P = call.con.P(call)
    if r == 'halt2':
        if common.room(call.tau, P) and want != 'panic': fail('stop with Room', sh[0]); return
        bump('%s: stop, %s' % (kind, 'panic' if want == 'panic' else 'no Room')); return
    if r != 'ret':
        fail('run', r, sh[0]); return
    if want == 'panic':
        fail('returns where the Model panics', sh[0]); return
    if seen.get('sc-ret') != 1:
        fail('Ret visits %s' % seen.get('sc-ret'), sh[0]); return
    if (seen.get('sc-er') == 1) != (want == 'err'):
        fail('Er visits %s, Model %s' % (seen.get('sc-er'), want), sh[0]); return
    if seen.get('sc-rd', 0) != len(d['rounds']):
        fail('Rd visits %s, rounds reached %d' % (seen.get('sc-rd'), len(d['rounds'])), sh[0]); return
    bump('%s: %s%s' % (kind, want, '' if want == 'ok' else ' code %d (%s)' % (d['code'], d['rounds'][-1]['src'])))


t0 = time.time()
for _ in range(N): case()
print('N', N, 'seed', SEED, 'mut ' + ','.join(sorted(common.MUT)) if common.MUT else '', sorted(stats.items()),
      '%.0fs' % (time.time() - t0))
for s in sorted({k[1] for k in cutstats}):
    print('cut visits, %s:' % s, ', '.join('%s %d' % (n, cutstats[(n, s)]) for n in t4sc.CUTS if (n, s) in cutstats))
print('rc=%d' % (1 if stats.get('FAIL') else 0))
sys.exit(1 if stats.get('FAIL') else 0)
