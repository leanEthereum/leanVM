# Unit fuzz of `MerkleC` and `SumcheckC` (`Shared/Contracts/Merkle.lean`, `Sumcheck.lean`) from constructed states,
# reaching the branches the fixtures never do. References are `contracts/t2b.py`'s (a port of the Rust).
#
#   python3 -I wt2b.py HERE ELF MODE N SEED [MUT]
#
# Mode `merkle`: a proof whose openings are paths of a real Merkle tree (height 0 to 4, 0 to 5 paths), the opening
# offset at or past the last phase (missing), a leaf length, a sibling count or a position the call rejects, a root
# byte or a sibling flipped, `block_length` not a power of two, `checked` on or off.
# Mode `sumcheck`: a stream of 0 to `rounds * count + 4` scalars (exhausted mid-round), counts 2 to 17 (grinds of
# 0 to 2 bits, checked on or off, failing proofs of work), equalities none or some, a ground challenge waiting at
# entry (`absorb`'s panic).
# Both: the heap either one hole above the proof's data (room) or one small hole at the heap's top (often no `Room`
# for the peak). Checked per case: the stop exactly as the contract's (`a0 = 2 ∧ (¬ Room τ P ∨ Fail)`, `Fail` the
# reference's panic for `sumcheck`, `False` for `merkle`), else the return, the post against the reference, the heap
# post (on `Ok` the free holes the complement of the result's buffer alone, which ends by `τ + D`; on `Err` every byte
# freed), and the frame (the stack below `sp`, `Out`, the allocator's static, the free heap at entry). An `Err`'s slot:
# the niche and `ErrWordOk` (`t2b.err_slot`).
# On `Ok` the point's capacity is its length (`SumcheckC`'s capacity pin).
# MUT names one of `contracts/t2b.py`'s mutations.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
sys.path.insert(0, HERE)
import emu, emu_fast, bcmodel
from llff import align_size
from contracts import common
if len(sys.argv) > 6:
    common.MUT.add(sys.argv[6])
from contracts import t2, t2b

BOT, TOP = 0x20000000, 0x78000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
F = dict(merkle=0x80010aa4, sumcheck=0x80012b44)
SLOT, TR, ROOT, ARR = SP + 0x40, SP + 0x80, SP + 0x200, SP + 0x300
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}
M64 = (1 << 64) - 1


ODD = 0  # `oddq`, `oddeq`: the queries' or equalities' pointer moved off 8-alignment


def bump(k):
    stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a)
    bump('FAIL')


def go(pc, args):
    E.x = [rng.getrandbits(64) for _ in range(32)]
    E.x[0] = 0
    E.x[2] = SP
    for i, v in enumerate(args):
        E.x[10 + i] = v
    saved = list(E.x)
    E.written = set()
    E.steps = 0
    try:
        r = E.run(pc, RET, 50_000_000)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]:
                return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)


class Bump:
    """The proof's data, laid out from the heap's bottom: the blocks in use at entry."""

    def __init__(self):
        self.p = BOT

    def alloc(self, n):
        a = self.p
        self.p += max(16, (n + 7) // 8 * 8)
        return a


def put_holes(hs):
    E.poke(ALLOC, 0)
    E.poke(SELF, 0)
    E.poke(SELF + 16, BOT)
    E.poke(SELF + 24, TOP)
    E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in hs:
        E.poke(nxt, a)
        E.poke(a, s)
        nxt = a + 8
    E.poke(nxt, 0)


def get_holes():
    hs, p = [], E.peek(SELF + 8)
    while p:
        hs.append((p, E.peek(p)))
        p = E.peek(p + 8)
        if len(hs) > 100:
            return None
    return hs


def setup_heap(used_end):
    """One hole from the data's end (room), or one small hole at the top (often no room). Returns `(lo, tau)`: the
    free heap's start and `τ` (`HoleList.hi`)."""
    if rng.random() < 0.25:
        s = rng.choice([16, 32, 48, 64, 128, 256, 512, 1024, 2048])
        put_holes([(TOP - s, s)])
        return TOP - s, TOP - s
    put_holes([(used_end, TOP - used_end)])
    return used_end, used_end


def put_sponge(a, ground):
    for k in range(25):
        E.poke(a + 24 + 8 * k, rng.getrandbits(64))
    for k in range(4):
        for o in (0, 8, 16):
            E.poke(a + 224 + 24 * k + o, rng.getrandbits(64))
    E.poke(a + 320, rng.randrange(0, 5))
    E.poke(a, 1 if ground else 0)
    E.poke(a + 8, rng.getrandbits(64))
    E.poke(a + 16, rng.getrandbits(64))


def put_vec(h, cap, ptr, ln):
    E.poke(h, cap)
    E.poke(h + 8, ptr)
    E.poke(h + 16, ln)


def check_common(res_n, lo, tau, ok_buf, D, used_end):
    """The heap post and the frame. `ok_buf` the result's `(ptr, bytes)` on `Ok` with capacity, else None."""
    hs = get_holes()
    if hs is None:
        return 'hole list'
    free = sum(s for _, s in hs)
    total = TOP - lo
    if ok_buf is None:
        if free != total:
            return 'not every byte freed (%d of %d)' % (free, total)
    else:
        p, n = ok_buf
        if free != total - align_size(n):
            return 'free %d, want %d' % (free, total - align_size(n))
        if not (lo <= p and p + align_size(n) <= TOP) or any(a < p + align_size(n) and p < a + s for a, s in hs):
            return 'result buffer not a block'
        if p + align_size(n) > tau + D:
            return 'drift above D'
    for w in E.written:
        if STACKLIM <= w < SP or SLOT <= w < SLOT + res_n or TR <= w < TR + 360:
            continue
        if ALLOC <= w < ALLOC + 48 or lo <= w < TOP:
            continue
        return 'writes %x' % w
    return None


# ---- merkle ----

def leaf_hash(words):
    return bcmodel.keccak256(bytes(b for w in words for b in t2b.le_bytes(w)))


def tree(h, w):
    leaves = [[rng.getrandbits(64) for _ in range(w)] for _ in range(2 ** h)]
    levels = [[leaf_hash(l) for l in leaves]]
    for _ in range(h):
        cur = levels[-1]
        levels.append([bcmodel.keccak256(cur[2 * i] + cur[2 * i + 1]) for i in range(len(cur) // 2)])
    return leaves, levels


def t_merkle():
    E.reset()
    bm = Bump()
    h = rng.randrange(0, 5)
    w = rng.choice([0, 1, 2, 3, 4, 8, 17])
    leaves, levels = tree(h, w)
    root = levels[-1][0]
    n = rng.randrange(0, 6)
    idx = [rng.randrange(0, 2 ** h) + (rng.getrandbits(64) << h & M64 if rng.random() < 0.2 else 0)
           for _ in range(n)]
    paths = []
    for i in idx:
        j = i & (2 ** h - 1)
        sibs = [levels[l][(j >> l) ^ 1] for l in range(h)]
        paths.append([i, list(leaves[j]), sibs])
    kind = rng.random()
    qs = [p[0] for p in paths]
    bl = 2 ** h
    if kind < 0.08 and paths:
        rng.choice(paths)[1].append(rng.getrandbits(64))        # a leaf too long
    elif kind < 0.16 and paths:
        rng.choice(paths)[2].append(bytes(32))                   # a sibling too many
    elif kind < 0.24 and qs:
        k = rng.randrange(len(qs))
        qs[k] ^= 1 << rng.randrange(0, 64)                       # a position differs
    elif kind < 0.30:
        qs = qs + [rng.getrandbits(64)] if rng.random() < 0.5 or not qs else qs[:-1]   # another count
    elif kind < 0.38 and paths and h:
        p = rng.choice(paths)
        l = rng.randrange(h)
        p[2][l] = bytes([p[2][l][0] ^ 1]) + p[2][l][1:]         # a sibling flipped
    elif kind < 0.44:
        root = bytes([root[0] ^ 0x80]) + root[1:]                # the root flipped
    elif kind < 0.50:
        bl = rng.choice([3, 5, 6, 12, 2 ** h + 1, 2 ** 63 + 2 ** h]) # not a power of two
    # the proof: an earlier phase, then this one, then maybe one more; the offset may be past them all
    phases = [[], paths] + ([[]] if rng.random() < 0.3 else [])
    off = 1 if rng.random() < 0.85 else len(phases)
    q = bm.alloc(48)
    put_vec(q, 0, 8, 0)
    ob = bm.alloc(24 * len(phases))
    put_vec(q + 24, len(phases), ob, len(phases))
    for i, ph in enumerate(phases):
        pb = bm.alloc(56 * len(ph)) if ph else 8
        put_vec(ob + 24 * i, len(ph), pb, len(ph))
        for j, (li, lw, sb) in enumerate(ph):
            a = pb + 56 * j
            lb = bm.alloc(8 * len(lw)) if lw else 8
            for k, x in enumerate(lw):
                E.poke(lb + 8 * k, x)
            put_vec(a, len(lw), lb, len(lw))
            sbb = bm.alloc(32 * len(sb)) if sb else 1
            for k, s_ in enumerate(sb):
                E.put_bytes(sbb + 32 * k, s_)
            put_vec(a + 24, len(sb), sbb, len(sb))
            E.poke(a + 48, li)
    qb = bm.alloc(8 * len(qs) + 8) + ODD if qs else 8
    for k, x in enumerate(qs):
        E.poke(qb + 8 * k, x)
    put_sponge(TR, rng.random() < 0.2)
    E.poke(TR + 328, q)
    E.poke(TR + 336, 0)
    E.poke(TR + 344, off)
    E.poke(TR + 352, rng.choice([0, 1, 1, 1]) | (rng.getrandbits(56) << 8))
    E.put_bytes(ROOT, root)
    lo, tau = setup_heap(bm.p)
    t = t2.read_transcript(E, TR)
    t['opening'] = off
    kind, rows = t2b.merkle_ref(E, t, TR, root, bl, qs, w)
    P = max(0 if 'merkle-P-temp' in common.MUT else t2b.alloc_p(8 * w), t2b.alloc_p(16 * len(qs)))
    D = t2b.alloc_p(16 * len(qs))
    room = common.room(tau, P)
    r = go(F['merkle'], [SLOT, TR, ROOT, bl, qb, len(qs), w])
    if ODD:  # the negative control: an odd queries pointer faults where a query is loaded (if the code gets there)
        bump('fault' if r.startswith('fault') else 'stop' if r == 'halt2' else
             'no load ' + kind if kind != 'ok' or not qs else 'NOT CAUGHT')
        return
    if r == 'halt2':
        if room:
            fail('stops with Room', kind, 'P', P, 'tau', hex(tau))
            return
        bump('stop no room')
        return
    if r != 'ret':
        fail('run', r, kind)
        return
    ok_buf = None
    if kind == 'err':
        w = t2b.err_slot(E, SLOT)
        if w:
            fail(w)
            return
    else:
        cap, ptr, ln = t2b.vec(E, SLOT)
        if ln != len(rows) or cap < ln:
            fail('Ok header')
            return
        for k, (lp, words) in enumerate(rows):
            sp_, sl = E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)
            if sl != len(words) or [E.peek(sp_ + 8 * j) for j in range(sl)] != words:
                fail('slice', k)
                return
            if sl and not (BOT <= sp_ and sp_ + 8 * sl <= bm.p):
                fail('slice outside the proof', k)
                return
        if E.peek(TR + 344) != t['opening'] or E.peek(TR + 336) != 0 or not t2.sponge_eq(E, TR, t['sponge']):
            fail('transcript')
            return
        if cap:
            ok_buf = (ptr, 16 * cap)
    e = check_common(24, lo, tau, ok_buf, D, bm.p)
    if e:
        fail(e, kind)
        return
    bump('%s%s' % (kind, '' if room else ' no room'))


# ---- sumcheck ----

def t_sumcheck():
    E.reset()
    bm = Bump()
    count = rng.choice([2, 3, 4, 5, 9, 10, 12, 17])
    rounds = rng.randrange(0, 5)
    eqs = [None if rng.random() < 0.5 else (rng.getrandbits(64), rng.getrandbits(64)) for _ in range(rounds)]
    need = rounds * count + 1
    ns = need if rng.random() < 0.6 else rng.randrange(0, need + 2)
    q = bm.alloc(48)
    sb = bm.alloc(16 * ns) if ns else 8
    for k in range(ns):
        E.poke(sb + 16 * k, rng.getrandbits(64))
        E.poke(sb + 16 * k + 8, rng.getrandbits(64))
    put_vec(q, ns, sb, ns)
    put_vec(q + 24, 0, 8, 0)
    eb = ARR if rng.random() < 0.3 else (bm.alloc(24 * rounds + 8) if rounds else 8)
    if rounds:
        eb += ODD
    for k, e_ in enumerate(eqs):
        E.poke(eb + 24 * k, 0 if e_ is None else 1)
        E.poke(eb + 24 * k + 8, rng.getrandbits(64) if e_ is None else e_[0])
        E.poke(eb + 24 * k + 16, rng.getrandbits(64) if e_ is None else e_[1])
    put_sponge(TR, rng.random() < 0.15)
    E.poke(TR + 328, q)
    E.poke(TR + 336, 0 if rng.random() < 0.8 else rng.randrange(0, ns + 1))
    E.poke(TR + 344, 0)
    E.poke(TR + 352, rng.choice([0, 1, 1, 1]) | (rng.getrandbits(56) << 8))
    claim = (rng.getrandbits(64), rng.getrandbits(64))
    lo, tau = setup_heap(bm.p)
    t = t2.read_transcript(E, TR)
    kind, point, c = t2b.sumcheck_ref(E, t, claim, count, eqs)
    P = t2b.sumcheck_p(count, rounds)
    D = 0 if 'sumcheck-D-zero' in common.MUT else t2b.alloc_p(16 * rounds)
    room = common.room(tau, P)
    r = go(F['sumcheck'], [SLOT, TR, claim[0], claim[1], count, eb, rounds])
    if ODD:  # the negative control: an odd equalities pointer faults where a tag is loaded
        bump('fault' if r.startswith('fault') else 'stop' if r == 'halt2' else
             'no load ' + kind if not rounds or kind != 'ok' else 'NOT CAUGHT')
        return
    if r == 'halt2':
        if room and kind != 'panic':
            fail('stops with Room and no panic', kind, 'P', P)
            return
        bump('stop panic' if kind == 'panic' else 'stop no room')
        return
    if kind == 'panic':
        fail('returns where absorb panics', r)
        return
    if r != 'ret':
        fail('run', r, kind)
        return
    ok_buf = None
    if kind == 'err':
        w = t2b.err_slot(E, SLOT)
        if w:
            fail(w)
            return
    else:
        cap, ptr, ln = t2b.vec(E, SLOT)
        if ln != len(point) or cap < ln:
            fail('Ok header')
            return
        if cap != ln + (1 if 'sc-cap-plus1' in common.MUT else 0):
            fail('Ok capacity', cap, 'length', ln)
            return
        if [(E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)) for k in range(ln)] != point:
            fail('point')
            return
        if 'sumcheck-claim-off' in common.MUT:
            c = (c[0] ^ 1, c[1])
        if (E.peek(SLOT + 24), E.peek(SLOT + 32)) != c:
            fail('claim')
            return
        if E.peek(TR + 336) != t['off'] or not t2.sponge_eq(E, TR, t['sponge']):
            fail('transcript')
            return
        if cap:
            ok_buf = (ptr, 16 * cap)
    e = check_common(40, lo, tau, ok_buf, D, bm.p)
    if e:
        fail(e, kind)
        return
    bump('%s%s' % (kind, '' if room else ' no room'))


t0 = time.time()
for _ in range(N):
    if MODE in ('oddq', 'oddeq'):
        ODD = rng.choice([1, 2, 4])
    if MODE in ('merkle', 'oddq'):
        t_merkle()
    elif MODE in ('sumcheck', 'oddeq'):
        t_sumcheck()
    else:
        sys.exit('mode?')
print(MODE, N, 'seed', SEED, 'mut ' + ','.join(sorted(common.MUT)) if common.MUT else '', sorted(stats.items()),
      '%.0fs' % (time.time() - t0))
