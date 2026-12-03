# Unit fuzz of `merkle`'s cut predicates (`ProofF/Transcript/Merkle/Defs.lean`, the twins `contracts/t3mk.py`) from
# constructed states, reaching the paths the fixtures never do: every `Err` (`1` block length not a power of two, `4`
# the phase missing, `5` a leaf length or a sibling count, `6` the query count or a position, `7` a sibling or the
# root flipped, checked), the transcript unchecked, an empty phase, empty leaves (`leaf_words = 0`), no sibling
# (height 0), and a heap with a small top hole (the leaf's or the result's allocation fails: the `halt` stop).
#
#   [PL=placement] [CORRUPT=cut,...] python3 -I wt3_merkle.py HERE ELF N SEED [MUT,...]
#
# The proof is a real Merkle tree's openings (height 0 to 4, 0 to 5 paths), every block allocated through the image's
# `allocate_first_fit` from an empty heap (the blocks in use exact). The slot, the transcript, the root and the queries
# are placed per case (WFcommon rule 16; `PL` fixes one, default a mix of all): `base` (the slot, the transcript and
# the root on the caller's stack, the queries in a heap block), the root over (`root_on_slot`), just after
# (`root_after`) or just before (`root_before`) the slot, the queries on the stack over (`qs_on_slot`), just after
# (`qs_after`) or just before (`qs_before`) the slot, the slot in a live heap block (`slot_heap`), the slot, the root
# and the transcript in one live heap block in three orders (`heap_all`), the root inside a proof block
# (`root_proof`). `CORRUPT=mk-chk1,mk-chk2` (the cuts whose twins keep no visit count; the root over the slot): at
# each, after its twin passed, one root byte inside the slot is flipped, the twin rerun on that state (it must reject
# it: `Loop`'s root conjunct) and the byte restored. Where `MerkleC`'s `Pre` holds (`t3mk.MerkleMkC.pre`), each cut of
# `t3mk.CUTS` is checked at its label through a shim of capture's state (`Shim`: the registers, memory, the blocks in
# use tracked at each allocator entry and return, the heap's top, the frame with the entry registers and the
# snapshot; `FrameW` from the words written so far, against `HeapW`). Per case also: the stop only without `Room` for
# `merkleP` (no Model panic), else a return through `Ret` exactly once, through `Coll` exactly once where the Model
# succeeds but for a checked empty phase (labels 342, 370). Visits are tabulated per cut and shape.
import sys, random, time, os
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
sys.path.insert(0, HERE)
import emu, emu_fast, bcmodel
from llff import align_size
from contracts import common
if len(sys.argv) > 5:
    common.MUT.update(sys.argv[5].split(','))
from contracts import t2b, t3mk
PL = os.environ.get('PL', 'mix')
CORRUPT = [c for c in os.environ.get('CORRUPT', '').split(',') if c]
PLACEMENTS = ['base', 'root_on_slot', 'root_after', 'root_before', 'qs_on_slot', 'qs_after', 'qs_before', 'heap_all',
              'slot_heap', 'root_proof']

BOT = 0x20000000; TOP = 0x78000000; SP = 0xbfff0000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8; STAT = 48
MK = 0x80010aa4; AFF = 0x80000c3c; DEALLOC = 0x800009a4
SLOT, TR, ROOT = SP + 0x40, SP + 0x80, SP + 0x200
M64 = (1 << 64) - 1
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats, cutstats = {}, {}


def bump(k): stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', *a, flush=True); bump('FAIL')


def go(pc, args, limit=50_000_000, entry=None):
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
    sret = SP + 0x10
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
        self.con = t3mk.MerkleMkC()
        self.region = lambda p, n: '-'


class Frame:
    def __init__(self, call):
        self.seq0, self.sp, self.regs, self.cons = 1, SP, call.regs, [call]


class Shim:
    """What `t3mk`'s cut predicates read of `capture.py`'s state."""
    def __init__(self, frame, live0):
        self.stack, self.errs, self.pend, self.live0 = [frame], [], {}, live0
        self.live = {b: (z, 0) for b, z in live.items()}

    x = property(lambda self: E.x)
    hi = property(lambda self: hi())

    def __getattr__(self, k): return getattr(E, k)

    def frame_bad(self):
        """`FrameW (HeapW ...)`: the words written outside the callee's stack, the slot, the transcript, the
        allocator's static and the heap outside the entry's blocks in use."""
        bad = []
        for w in E.written:
            if STACKLIM <= w < SP or SLOT <= w < SLOT + 24 or TR <= w < TR + 360 or ALLOC <= w < ALLOC + STAT:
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


def leaf_hash(words):
    return bcmodel.keccak256(bytes(b for w in words for b in t2b.le_bytes(w)))


def tree(h, w):
    leaves = [[rng.getrandbits(64) for _ in range(w)] for _ in range(2 ** h)]
    levels = [[leaf_hash(l) for l in leaves]]
    for _ in range(h):
        cur = levels[-1]
        levels.append([bcmodel.keccak256(cur[2 * i] + cur[2 * i + 1]) for i in range(len(cur) // 2)])
    return leaves, levels


KINDS = ['ok', 'ok', 'ok', 'unchecked', 'err1', 'err4', 'err5', 'err6', 'err7', 'noroom']


def case():
    global SLOT, TR, ROOT
    E.reset(); live.clear(); empty_heap()
    SLOT, TR, ROOT = SP + 0x40, SP + 0x80, SP + 0x200
    kind = rng.choice(KINDS)
    h = rng.choice([0, 0, 1, 2, 3, 4])
    w = rng.choice([0, 0, 1, 2, 3, 8, 17])
    leaves, levels = tree(h, w)
    root = levels[-1][0]
    n = rng.choice([0, 1, 1, 2, 3, 5]) if kind not in ('err5', 'err7') else rng.randrange(1, 6)
    idx = [rng.randrange(0, 2 ** h) + (rng.getrandbits(64) << h & M64 if rng.random() < 0.2 else 0)
           for _ in range(n)]
    paths = []
    for i in idx:
        j = i & (2 ** h - 1)
        paths.append([i, list(leaves[j]), [levels[l][(j >> l) ^ 1] for l in range(h)]])
    qs = [p[0] for p in paths]
    bl = 2 ** h
    checked = kind != 'unchecked' and rng.random() < 0.9
    if kind == 'err1':
        bl = rng.choice([3, 5, 6, 12, 2 ** h + 1, 2 ** 63 + 2 ** h])
    elif kind == 'err5':
        p = rng.choice(paths)
        if rng.random() < 0.5: p[1].append(rng.getrandbits(64))
        else: p[2].append(bytes(32))
    elif kind == 'err6':
        if qs and rng.random() < 0.5:
            k = rng.randrange(len(qs)); qs[k] ^= 1 << rng.randrange(0, 64)
        else:
            qs = qs + [rng.getrandbits(64)] if rng.random() < 0.5 or not qs else qs[:-1]
    elif kind == 'err7':
        checked = True
        if h and rng.random() < 0.6:
            p = rng.choice(paths); l = rng.randrange(h)
            p[2][l] = bytes([p[2][l][0] ^ 1]) + p[2][l][1:]
        else:
            root = bytes([root[0] ^ 0x80]) + root[1:]
    phases = [[], paths] + ([[]] if rng.random() < 0.3 else [])
    off = len(phases) if kind == 'err4' else 1
    q = alloc(48)
    put_vec(q, 0, 8, 0)
    ob = alloc(24 * len(phases))
    put_vec(q + 24, len(phases), ob, len(phases))
    for i, ph in enumerate(phases):
        pb = alloc(56 * len(ph)) if ph else 8
        put_vec(ob + 24 * i, len(ph), pb, len(ph))
        for j, (li, lw, sb) in enumerate(ph):
            a = pb + 56 * j
            lb = alloc(8 * len(lw)) if lw else 8
            for k, x in enumerate(lw): E.poke(lb + 8 * k, x)
            put_vec(a, len(lw), lb, len(lw))
            sbb = alloc(32 * len(sb)) if sb else 1
            for k, s_ in enumerate(sb): E.put_bytes(sbb + 32 * k, s_)
            put_vec(a + 24, len(sb), sbb, len(sb))
            E.poke(a + 48, li)
    qb = alloc(8 * len(qs)) if qs else 8
    pl = PL if PL != 'mix' else rng.choice(PLACEMENTS)
    if pl == 'root_on_slot':
        ROOT = SLOT - rng.choice([0, 8, 16, 24]) + rng.choice([0, 0, 8, 16])
    elif pl == 'root_after':
        ROOT = SLOT + 24
    elif pl == 'root_before':
        ROOT = SLOT - 32
    elif pl == 'qs_on_slot' and qs:
        qb = SP + 0x400
        SLOT = max(qb + 8 * rng.randrange(len(qs)) - rng.choice([0, 8, 16]), SP + 0x3f0)
    elif pl == 'qs_after' and qs:
        qb = SLOT + 24
    elif pl == 'qs_before' and qs:
        SLOT = SP + 0x800; qb = SLOT - 8 * len(qs)
    elif pl in ('heap_all', 'slot_heap'):
        blk = alloc(24 + 32 + 360 + 64)
        SLOT = blk + rng.choice([0, 32, 392])
        if pl == 'heap_all':
            if SLOT == blk: ROOT, TR = blk + 24, blk + 56
            elif SLOT == blk + 32: ROOT, TR = blk, blk + 56
            else: ROOT, TR = blk + 360, blk
    elif pl == 'root_proof' and paths and h:
        ROOT = None
    for k, x in enumerate(qs): E.poke(qb + 8 * k, x)
    if kind == 'noroom':
        alloc(TOP - hi() - rng.choice([16, 32, 64, 128, 256, 512]))
    for k in range(25): E.poke(TR + 24 + 8 * k, rng.getrandbits(64))
    E.poke(TR + 320, rng.randrange(0, 5)); E.poke(TR, 0)
    E.poke(TR + 328, q); E.poke(TR + 336, 0); E.poke(TR + 344, off); E.poke(TR + 352, 1 if checked else 0)
    if ROOT is None:
        ROOT = E.peek(E.peek(ob + 24 + 8) + 32)
        root = bytes(E.get_bytes(ROOT, 32))
    else:
        E.put_bytes(ROOT, root)
    regs = [0] * 32
    regs[2], regs[10:17] = SP, [SLOT, TR, ROOT, bl, qb, len(qs), w]
    call = Call(regs); call.tau = hi()
    pre = call.con.pre(call)
    if pre is not None:
        bump('excluded (%s)' % pre); return
    live0 = dict(live)
    shim = Shim(Frame(call), live0)
    sh = '%s %s %s h%d w%d n%d' % (pl, kind, 'checked' if checked else 'unchecked', min(h, 1), min(w, 1), min(n, 1))
    hk = {}

    def add(pc, fn): hk.setdefault(pc, []).append(fn)
    seen = {}
    for name, (_m, pc, pred) in t3mk.CUTS.items():
        def chk(em, name=name, pred=pred):
            call.bad = shim.frame_bad()
            res = pred(shim)
            cutstats[(name, sh)] = cutstats.get((name, sh), 0) + 1
            seen[name] = seen.get(name, 0) + 1
            if res is not None: shim.errs.append('cut %s: %s' % (name, res))
            elif name in CORRUPT and SLOT <= ROOT + 31 and ROOT < SLOT + 24:
                a = max(ROOT, SLOT); b = E.get_bytes(a, 1)[0]
                E.put_bytes(a, bytes([b ^ 1]))
                call.bad = shim.frame_bad(); res2 = pred(shim)
                E.put_bytes(a, bytes([b]))
                bump('corrupted root in slot at %s: twin %s' % (name, 'holds' if res2 is None else 'rejects'))
                if res2 is None: fail('corrupted root in slot at %s: the twin holds' % name, sh)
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
    r = go(MK, [SLOT, TR, ROOT, bl, qb, len(qs), w], entry=entry)
    E.hooks = {}
    want, code = call.data[0], call.data.x['code']
    for e_ in shim.errs[:3]: fail(e_, sh, want)
    P = call.con.P(call)
    if r == 'halt2':
        if common.room(call.tau, P): fail('stop with Room', sh); return
        bump('%s: stop, no Room' % kind); return
    if r != 'ret':
        fail('run', r, sh); return
    if seen.get('mk-ret') != 1:
        fail('Ret visits %s' % seen.get('mk-ret'), sh); return
    if (seen.get('mk-coll') == 1) != (want == 'ok' and not (checked and not paths)):
        fail('Coll visits %s, Model %s' % (seen.get('mk-coll'), want), sh); return
    bump('%s: %s%s' % (kind, want, '' if want == 'ok' else ' code %d' % code))


t0 = time.time()
for _ in range(N): case()
print('N', N, 'seed', SEED, 'mut ' + ','.join(sorted(common.MUT)) if common.MUT else '', sorted(stats.items()),
      '%.0fs' % (time.time() - t0))
for sh in sorted({k[1] for k in cutstats}):
    print('cut visits, %s:' % sh, ', '.join('%s %d' % (n, cutstats[(n, sh)]) for n in t3mk.CUTS if (n, sh) in cutstats))
print('rc=%d' % (1 if stats.get('FAIL') else 0))
sys.exit(1 if stats.get('FAIL') else 0)
