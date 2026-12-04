# Wave B1's random-state fuzzer (`WFcommon.md` 5): runs one function of the faithful image from a random state that
# meets its Lean `Pre` (canonical heaps, near-full heaps, empty and out-of-range arguments) and checks the Lean post,
# the frame against the exact write set (`HeapW`, or `StackW` for `FormEvalC`), the heap post (new blocks fresh,
# drift at most `D`) and the exact stop (`a0 = 2` only without `Room` at `P` or where the Model fails). It reaches
# the states the fixtures never do: failed allocations and the panicking index checks. Standard library only.
#
#   python3 -I fuzz_b1.py ELF MODE N SEED [MUTATION]
#
# MODE: try_map, claim, claims_from, shifted, constraints, form_eval. MUTATION: `stop-loose` accepts nothing as a
# stop (every legitimate stop is then reported), `post-off` perturbs each reference, `frame-tight` drops `Out` from
# the write set (every return then fails the frame check), `prov-live` counts the returned blocks as in use at entry
# (every allocating return then fails the freshness check). The heap post: `used` grown by exactly `P` on return,
# each returned block fresh (apart from every block in use at entry and from each other) and ending at most `tau + D`.
# `try_map` is the reviewer's mode (review-wb1, R1-3).
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu
from llff import align_size
from bcmodel import hi
from contracts.field import e_mul

ELF, MODE, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
MUT = sys.argv[5] if len(sys.argv) > 5 else ''
BOT, TOP, ALLOC, SELF = 0x20000000, 0x78000000, 0xa0002008, 0xa0002010
SP, STACKLIM, RET = 0xbfff0000, 0xb0000000, 0x80000000
rng = random.Random(SEED)
E = emu.Emu(ELF)
F = {}
for line in open(os.path.join(HERE, '../../../Rv64mc/GenF/index.tsv')).read().splitlines()[1:]:
    mod, _, addr = line.split('\t')[:3]
    F[mod] = int(addr, 16)
ENTRY = {'claim': 'Verifier.Bus.VerifyBusBalance.Closure0',
         'claims_from': 'Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From',
         'try_map': 'Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3',
         'shifted': 'Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter',
         'constraints': 'Verifier.Layout.Table.Constraints', 'form_eval': 'Verifier.Layout.Form.Evaluate'}
stats = {}


def bump(k):
    stats[k] = stats.get(k, 0) + 1


def fail(*a):
    print('FAIL', MODE, *a)
    bump('FAIL')


def rand_canon(full=False):
    """A canonical heap: blocks in use and holes tiling `[BOT, TOP)`, no two holes adjacent; `full` leaves little."""
    live, holes, a, lasthole = [], [], BOT, False
    for _ in range(rng.randrange(1, 10)):
        s = 8 * rng.randrange(2, 40)
        if rng.random() < 0.4 and not lasthole:
            holes.append((a, s)); lasthole = True
        else:
            live.append((a, s)); lasthole = False
        a += s
    if lasthole:
        live.append((a, 16)); a += 16
    gap = rng.choice([0, 16, 24, 40, 96, 128]) if full else rng.choice([1 << 20, TOP - a])
    if gap < TOP - a:
        live.append((a, TOP - gap - a))
    if gap:
        holes.append((TOP - gap, gap))
    return holes, live


def put_canon(holes, live):
    E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in holes:
        E.poke(nxt, a); E.poke(a, s); nxt = a + 8
    E.poke(nxt, 0)
    E.poke(ALLOC, sum(s for _, s in live))
    for a, s in live:
        for o in range(0, min(s, 512), 8):
            E.poke(a + o, rng.getrandbits(64))


def get_holes():
    hs, p = [], E.peek(SELF + 8)
    while p and len(hs) < 100:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
    return hs


def go(pc, args):
    E.x = [rng.getrandbits(64) for _ in range(32)]
    E.x[0], E.x[2] = 0, SP
    for k, v in enumerate(args):
        E.x[10 + k] = v
    saved = list(E.x)
    E.written, E.steps = set(), 0
    try:
        E.run(pc, RET)
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:%s' % e
    if any(E.x[k] != saved[k] for k in [2, 8, 9] + list(range(18, 28))):
        return 'abi'
    return 'ret'


def in_block(live, a, n):
    return any(b <= a and a + n <= b + s for b, s in live)


def pick_in_live(live, n):
    """An 8-aligned address of `n` bytes inside a block in use, or None."""
    c = [(b, s) for b, s in live if s >= n and b + s < TOP - (1 << 19)]
    if not c:
        return None
    b, s = rng.choice(c)
    return b + 8 * rng.randrange(0, (s - n) // 8 + 1)


def check_heap(holes, live, out, P, D, fail_model, r, writes_ok=None):
    """The exact stop, the frame (`HeapW`: stack below `SP`, `out`, the allocator's static, the free heap) and the
    heap post: every new block fresh and its end at most `tau + D`. Returns the new blocks, or None after a stop."""
    tau = hi(holes, TOP)
    room = tau + P + 16 <= TOP
    if r.startswith('halt'):
        if MUT == 'stop-loose' or r != 'halt2' or (room and not fail_model):
            fail('stop', r, 'room' if room else 'no room', fail_model)
        else:
            bump('stop ok' + (' (fail)' if fail_model else ''))
        return None
    if r != 'ret':
        fail('run', r)
        return None
    if fail_model:
        fail('returned where the Model fails')
        return None
    for a in E.written:
        free = BOT <= a < TOP and not in_block(live, a, 1)
        if not (STACKLIM <= a < SP or (out(a) and MUT != 'frame-tight') or ALLOC <= a < ALLOC + 48 or free):
            fail('frame', hex(a), *(([hex(b), s] for b, s in holes) if os.environ.get('B1DEBUG') else ()),
                 '|', *(([hex(b), s] for b, s in live[:12]) if os.environ.get('B1DEBUG') else ()))
            return None
    hs2 = get_holes()
    used = E.peek(ALLOC)
    new = []
    # the new blocks: bytes neither free now nor in use before
    old_used = sum(s for _, s in live)
    if used < old_used:
        fail('used fell')
    return used - old_used, tau, hs2


def check_new(res, live, bufs, P, D):
    """The heap post on return: `used` grown by exactly the returned blocks' sizes (= `P` for these functions),
    each block fresh and ending at most `tau + D`, the blocks pairwise apart."""
    used_delta, tau, _ = res
    if used_delta != sum(z for _, z in bufs) or used_delta != P:
        fail('used', used_delta, P)
        return False
    seen = []
    for b, z in bufs:
        if MUT == 'prov-live' or in_block(live, b, 1) or any(not (b + z <= c or c + y <= b) for c, y in live) \
                or any(not (b + z <= c or c + y <= b) for c, y in seen):
            fail('fresh', hex(b))
            return False
        if b + z > tau + D:
            fail('drift', hex(b), z, tau, D)
            return False
        seen.append((b, z))
    return True


def e_add(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def vec_e(a):
    cap, ptr, ln = E.peek(a), E.peek(a + 8), E.peek(a + 16)
    return cap, ptr, ln, [(E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)) for k in range(min(ln, 4096))]


def off(v):
    return (v[0] ^ (1 if MUT == 'post-off' else 0), v[1])


def t_claim():
    E.reset()
    holes, live = rand_canon(full=rng.random() < 0.3)
    put_canon(holes, live)
    n = rng.choice([0, 0, 1, 2, 3, 5, 8, 33])
    ptr = pick_in_live(live, 16 * n) if n else rng.choice([8, 16, 0, SP + 512, BOT + 8])
    if ptr is None:
        return
    pt = [(E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)) for k in range(n)]
    slot = SP + 8 * rng.randrange(0, 16)
    col, v0, v1 = rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(64)
    r = go(F[ENTRY['claim']], [slot, col, ptr, n, v0, v1])
    P = 0 if n == 0 else align_size(16 * n)
    res = check_heap(holes, live, lambda a: slot <= a < slot + 48, P, P, False, r)
    if res is None:
        return
    cap, p, ln, es = vec_e(slot)
    if (cap, ln) != (n, n) or es != [off(e) for e in pt] or E.peek(slot + 24) != col or \
            (E.peek(slot + 32), E.peek(slot + 40)) != (v0, v1):
        fail('post', n)
        return
    if not check_new(res, live, [(p, P)] if n else [], P, P):
        return
    bump('ok n=%d' % min(n, 2))


def claim_words(live, k):
    """A `ColumnClaim` whose point is a `Vec<E>` owning a block in use (or empty): its six words."""
    n = rng.choice([0, 1, 2, 3])
    if n:
        c = [(b, s) for b, s in live if s >= 16 * n and b + s < TOP - (1 << 19)]
        if not c:
            return None
        b, sz = rng.choice(c)
        cap, ptr = sz // 16, b
        if align_size(16 * cap) != sz:
            return None
    else:
        cap, ptr = 0, 8
    return [cap, ptr, n, rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(64)]


def t_claims_from():
    E.reset()
    holes, live = rand_canon(full=rng.random() < 0.3)
    put_canon(holes, live)
    slot, arr = SP + 8 * rng.randrange(0, 6), SP + 64 + 8 * rng.randrange(0, 8)
    c0, c1 = claim_words(live, 0), claim_words(live, 1)
    if c0 is None or c1 is None:
        return
    words = c0 + c1
    for k, w in enumerate(words):
        E.poke(arr + 8 * k, w)
    r = go(F[ENTRY['claims_from']], [slot, arr])
    res = check_heap(holes, live, lambda a: slot <= a < slot + 24, 96, 96, False, r)
    if res is None:
        return
    cap, p, ln = E.peek(slot), E.peek(slot + 8), E.peek(slot + 16)
    got = [E.peek(p + 8 * k) for k in range(12)]
    if MUT == 'post-off':
        got[0] ^= 1
    if MUT == 'cap-off':
        cap ^= 1
    if cap != 2:
        fail('capacity')
        return
    if ln != 2 or got != words:
        fail('post')
        return
    if not check_new(res, live, [(p, 96)], 96, 96):
        return
    bump('ok')


def t_try_map():
    E.reset()
    holes, live = rand_canon(full=rng.random() < 0.4)
    put_canon(holes, live)
    n = rng.choice([0, 0, 1, 2, 3, 8])
    lp = pick_in_live(live, 16 * n) if n else rng.choice([8, 16, SP + 512])
    ml = rng.choice([0, 1, 2, 2, 2, 3])
    mcap = ml + rng.choice([0, 0, 2])
    mp = pick_in_live(live, 16 * mcap) if mcap else 8
    if lp is None or mp is None:
        return
    low = [(E.peek(lp + 16 * k), E.peek(lp + 16 * k + 8)) for k in range(n)]
    mem = [(E.peek(mp + 16 * k), E.peek(mp + 16 * k + 8)) for k in range(ml)]
    res_, cap_, mh = SP + 8 * rng.randrange(0, 4), SP + 256, SP + 384
    E.poke(cap_, rng.getrandbits(64)); E.poke(cap_ + 8, lp); E.poke(cap_ + 16, n); E.poke(cap_ + 24, mh)
    E.poke(mh, mcap); E.poke(mh + 8, mp); E.poke(mh + 16, ml)
    c0, c1 = (rng.choice([0, 1, 2, 3, rng.getrandbits(64)]) for _ in range(2))
    r = go(F[ENTRY['try_map']], [res_, c0, c1, cap_])
    P = 0 if n == 0 else 2 * align_size(16 * n)
    failm = not (c0 < ml and c1 < ml)
    res = check_heap(holes, live, lambda a: res_ <= a < res_ + 96, P, P, failm, r)
    if res is None:
        return
    for k, col in enumerate((c0, c1)):
        cap, p, ln, es = vec_e(res_ + 48 * k)
        if (cap, ln) != (n, n) or es != [off(e) for e in low] or E.peek(res_ + 48 * k + 24) != col or \
                (E.peek(res_ + 48 * k + 32), E.peek(res_ + 48 * k + 40)) != mem[col]:
            fail('post', k, n)
            return
        if n and (in_block(live, p, 1) or p + align_size(16 * n) > res[1] + P):
            fail('provenance', hex(p))
            return
    bs = [(E.peek(res_ + 8), align_size(16 * n)), (E.peek(res_ + 56), align_size(16 * n))] if n else []
    if not check_new(res, live, bs, P, P):
        return
    bump('ok n=%d' % min(n, 2))


def t_shifted():
    E.reset()
    holes, live = rand_canon(full=rng.random() < 0.3)
    put_canon(holes, live)
    n = rng.choice([0, 0, 1, 2, 3, 7])
    if n == 0:
        s = rng.choice([8, 16, SP + 512])
    elif rng.random() < 0.5:
        s = pick_in_live(live, 16 * n)
        if s is None:
            return
    else:
        s = SP + 256
        for k in range(2 * n):
            E.poke(s + 8 * k, rng.getrandbits(64))
    bp = SP + 128
    beta = (rng.getrandbits(64), rng.getrandbits(64))
    E.poke(bp, beta[0]); E.poke(bp + 8, beta[1])
    fs = [(E.peek(s + 16 * k), E.peek(s + 16 * k + 8)) for k in range(n)]
    slot, it = SP + 8 * rng.randrange(0, 4), SP + 64
    E.poke(it, s); E.poke(it + 8, s + 16 * n); E.poke(it + 16, bp)
    r = go(F[ENTRY['shifted']], [slot, it])
    P = 0 if n == 0 else align_size(16 * n)
    res = check_heap(holes, live, lambda a: slot <= a < slot + 24, P, P, False, r)
    if res is None:
        return
    cap, p, ln, es = vec_e(slot)
    if ln != n or cap < n or es != [off(e_add(beta, f)) for f in fs]:
        fail('post', n)
        return
    if not check_new(res, live, [(p, P)] if n else [], P, P):
        return
    bump('ok n=%d' % min(n, 2))


def jump(cols):
    cond, inv, flag = cols[5], cols[12], cols[13]
    return [e_add(flag, e_mul(*cond, *inv)), e_mul(*cond, *e_add(flag, (1, 0)))]


def t_constraints():
    E.reset()
    holes, live = rand_canon(full=rng.random() < 0.3)
    put_canon(holes, live)
    op = rng.choice([0, 1, 2, 3, 4, 4, 4, 5])
    n = rng.choice([0, 5, 6, 12, 13, 14, 14, 20])
    tab = SP + 1024
    E.poke(tab + 72, op)
    cp = SP + 2048
    cols = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    for k, c in enumerate(cols):
        E.poke(cp + 16 * k, c[0]); E.poke(cp + 16 * k + 8, c[1])
    slot = SP + 8 * rng.randrange(0, 8)
    r = go(F[ENTRY['constraints']], [slot, tab, cp, n])
    P = align_size(32) if op == 4 else 0
    res = check_heap(holes, live, lambda a: slot <= a < slot + 24, P, P, op == 4 and n <= 13, r)
    if res is None:
        return
    want = jump(cols) if op == 4 else []
    cap, p, ln, es = vec_e(slot)
    if ln != len(want) or cap < ln or es != [off(w) for w in want]:
        fail('post', op, n)
        return
    if not check_new(res, live, [(p, P)] if op == 4 else [], P, P):
        return
    bump('ok op=%s' % ('jump' if op == 4 else 'other'))


def t_form_eval():
    E.reset()
    holes, live = rand_canon()
    put_canon(holes, live)
    n = rng.choice([0, 1, 3, 8])
    cp = SP + 4096
    cols = [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(n)]
    for k, c in enumerate(cols):
        E.poke(cp + 16 * k, c[0]); E.poke(cp + 16 * k + 8, c[1])
    nt = rng.choice([0, 1, 2, 4])
    tb = BOT + 0x100000
    terms = []
    a = tb + 40 * nt
    for k in range(nt):
        mono = [rng.randrange(0, n + (2 if rng.random() < 0.2 else 0) or 1) for _ in range(rng.choice([0, 1, 2, 3]))]
        coef = (rng.getrandbits(64), rng.getrandbits(64))
        t = tb + 40 * k
        E.poke(t, len(mono)); E.poke(t + 8, a if mono else 8); E.poke(t + 16, len(mono))
        E.poke(t + 24, coef[0]); E.poke(t + 32, coef[1])
        for j, i in enumerate(mono):
            E.poke(a + 8 * j, i)
        a += 8 * max(len(mono), 2)
        terms.append((mono, coef))
    hdr = SP + 64
    E.poke(hdr, nt); E.poke(hdr + 8, tb if nt else 8); E.poke(hdr + 16, nt)
    r = go(F[ENTRY['form_eval']], [hdr, cp, n])
    failm = any(i >= n for mono, _ in terms for i in mono)
    if r.startswith('halt'):
        if MUT == 'stop-loose' or r != 'halt2' or not failm:
            fail('stop', r, failm)
        else:
            bump('stop ok')
        return
    if r != 'ret' or failm:
        fail('run', r, failm)
        return
    for w in E.written:
        if not (STACKLIM <= w < SP):
            fail('frame', hex(w))
            return
    acc = (0, 0)
    for mono, coef in terms:
        v = coef
        for i in mono:
            v = e_mul(*v, *cols[i])
        acc = e_add(acc, v)
    if (E.x[10], E.x[11]) != off(acc):
        fail('post')
        return
    bump('ok')


T = {'try_map': t_try_map, 'claim': t_claim, 'claims_from': t_claims_from, 'shifted': t_shifted, 'constraints': t_constraints,
     'form_eval': t_form_eval}
for _ in range(N):
    T[MODE]()
print('fuzz_b1 %s n=%d seed=%d mutation=%s: %s' % (MODE, N, SEED, MUT or '-', ' '.join(
    '%s=%d' % kv for kv in sorted(stats.items()))))
