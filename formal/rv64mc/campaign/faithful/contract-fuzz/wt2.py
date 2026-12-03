# Unit fuzz of wave T2's sponge and transcript contracts (`Shared/Contracts/Transcript.lean`) from random states,
# including those the fixtures never reach: a waiting ground challenge (the `absorb` panic), an exhausted stream,
# every grind width, `checked` off. References and memory readers are `contracts/t2.py`'s.
#
#   python3 -I wt2.py HERE ELF MODE N SEED [MUT]
#
# Modes `duplex`, `sample`, `nextscalar`, `grind`. Per case: a sponge (lanes random, 0 to 4 waiting scalars, the
# ground none or some), for the transcript modes a transcript (on the caller's stack or in the heap) whose proof's
# stream is a heap buffer of 0 to 6 scalars, the offset at or before its end. Checked: the stop exactly where the
# reference panics (`a0 = 2`), else the return and the post against the reference; every doubleword written on the
# stack below `sp` or in `Out`; the ABI's registers restored. MUT=1 switches on all of t2.py's mutations, another
# value names them, comma-separated.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
sys.path.insert(0, HERE)
import emu, emu_fast
from contracts import common
if len(sys.argv) > 6 and sys.argv[6] == '1':
    common.MUT.update({'duplex-skip-tag', 'sample-swap', 'next-noobserve', 'grind-mask-off1', 'runtime-P-zero',
                       'scalars-P-low', 'scalars-cap-len', 'scalars-err-code', 'grind-err-code',
                       'next-errword-low'})
elif len(sys.argv) > 6:
    common.MUT.update(sys.argv[6].split(','))
from contracts import t2, t2c

BOT = 0x20000000; SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F = dict(duplex=0x80008f50, sample=0x80011084, nextscalar=0x80010670, grind=0x80010510)
rng = random.Random(SEED)
E = emu_fast.FastEmu(ELF)
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')

def go(pc, args, limit=5_000_000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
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

def put_sponge(a):
    for k in range(25): E.poke(a + 24 + 8 * k, rng.getrandbits(64))
    for k in range(4):
        for o in (0, 8, 16): E.poke(a + 224 + 24 * k + o, rng.getrandbits(64))
    E.poke(a + 320, rng.randrange(0, 5))
    if rng.random() < 0.3:
        E.poke(a, 1); E.poke(a + 8, rng.getrandbits(64)); E.poke(a + 16, rng.getrandbits(64))
    else:
        E.poke(a, 0); E.poke(a + 8, rng.getrandbits(64)); E.poke(a + 16, rng.getrandbits(64))

def frame_ok(outs):
    for w in E.written:
        if not (STACKLIM <= w < SP or any(lo <= w < hi for lo, hi in outs)):
            return hex(w)
    return None

def t_sponge(which):
    E.reset()
    a = rng.choice([BOT + 8 * rng.randrange(0, 4096), SP + 8 * rng.randrange(0, 64)])
    put_sponge(a)
    s = t2.read_sponge(E, a)
    g = s['ground'] is not None
    r = go(F[which], [a])
    if r != 'ret': fail('run', r); return
    if which == 'duplex':
        t2.duplex(s)
    else:
        v = t2.sample(s)
        if 'sample-swap' in common.MUT: v = (v[1], v[0])
        if (E.x[10], E.x[11]) != v: fail('challenge'); return
    if not t2.sponge_eq(E, a, s): fail('sponge'); return
    w = frame_ok([(a, a + 328)])
    if w: fail('frame', w); return
    bump('ok ground' if g and which == 'sample' else 'ok')

def put_transcript(unaligned=False):
    tr = rng.choice([SP + 0x100 + 8 * rng.randrange(0, 32), BOT + 0x10000 + 8 * rng.randrange(0, 512)])
    q = rng.choice([SP + 0x800, BOT + 0x20000])
    put_sponge(tr)
    n = rng.randrange(0, 7)
    buf = BOT + 0x40000 + 8 * rng.randrange(0, 128) + (rng.choice([1, 2, 4]) if unaligned else 0)
    for k in range(n): E.poke(buf + 16 * k, rng.getrandbits(64)); E.poke(buf + 16 * k + 8, rng.getrandbits(64))
    E.poke(q, n + rng.randrange(0, 3)); E.poke(q + 8, buf); E.poke(q + 16, n)
    E.poke(tr + 328, q); E.poke(tr + 336, rng.randrange(0, n + 1)); E.poke(tr + 344, 0)
    E.poke(tr + 352, rng.choice([0, 1]) | (rng.getrandbits(56) << 8))
    return tr

def t_next():
    E.reset()
    tr = put_transcript()
    res = SP + 0x40 + 8 * rng.randrange(0, 16)
    t = t2.read_transcript(E, tr)
    try:
        kind, v = t2.next_scalar_ref(E, t)
    except t2.Panic:
        kind, v = 'panic', None
    r = go(F['nextscalar'], [res, tr])
    if kind == 'panic':
        if r != 'halt2': fail('no panic', r); return
        bump('panic'); return
    if r != 'ret': fail('run', r, kind); return
    if kind == 'err':
        if E.peek(res) != 1 or E.peek(res + 8) == t2.OK_UNIT: fail('Err slot'); return
        if not t2.err_word_ok(E.peek(res + 8)): fail('err word', E.peek(res + 8)); return
    else:
        if E.peek(res) != 0 or (E.peek(res + 8), E.peek(res + 16)) != v: fail('Ok slot'); return
        if E.peek(tr + 336) != t['off'] + 1: fail('offset'); return
        if not t2.sponge_eq(E, tr, t['sponge']): fail('sponge'); return
    w = frame_ok([(res, res + 24), (tr, tr + 360)])
    if w: fail('frame', w); return
    bump('ok ' + kind)

def t_grind():
    E.reset()
    tr = put_transcript()
    bits = rng.choice([0, 0, 1, 2, 3, 7, 11, 17, 31, 32, 63, 64, rng.randrange(0, 1 << 32)])
    t = t2.read_transcript(E, tr)
    try:
        kind = t2.grind_ref(E, t, bits)
    except t2.Panic:
        kind = 'panic'
    r = go(F['grind'], [tr, bits])
    if kind == 'panic':
        if r != 'halt2': fail('no panic', r); return
        bump('panic'); return
    if r != 'ret': fail('run', r, kind); return
    if (E.x[10] == t2.OK_UNIT) != (kind == 'ok'): fail('tag', kind, bits); return
    if kind == 'ok':
        if E.peek(tr + 336) != t['off']: fail('offset'); return
        if not t2.sponge_eq(E, tr, t['sponge']): fail('sponge', bits); return
    elif not t2.grind_err_ok(E.x[10]): fail('err word', E.x[10]); return
    w = frame_ok([(tr, tr + 360)])
    if w: fail('frame', w); return
    bump('ok ' + kind + ('' if kind == 'ok' else ' %d' % E.x[10]))

def t_unaligned():
    # the Pre's alignment is needed: an unaligned stream buffer faults where a scalar is read
    E.reset()
    tr = put_transcript(True)
    t = t2.read_transcript(E, tr)
    which = rng.choice(['nextscalar', 'grind'])
    args = [SP + 0x40, tr] if which == 'nextscalar' else [tr, rng.randrange(1, 33)]
    reads = t['off'] < t['len'] and t['sponge']['ground'] is None
    r = go(F[which], args)
    if reads and not r.startswith('fault'): fail('no fault', which, r); return
    bump('fault' if reads else 'no read')

TOP = 0x78000000; ALLOC = 0xa0002008; SELF = ALLOC + 8
CONCAT_VEC = 0x8002a848

def empty_heap():
    # one hole, the whole heap (`fuzz.py`'s `put_holes([(BOT, TOP - BOT)])`), nothing in use
    E.poke(ALLOC, 0); E.poke(SELF, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    E.poke(SELF + 8, BOT); E.poke(BOT, TOP - BOT); E.poke(BOT + 8, 0)

def t_sretfree():
    # `SretOk`'s `OffFree` is needed: `sret` in the free hole the allocation hands out is overwritten
    E.reset()
    empty_heap()
    hdr = SP + 0x100
    bufs = [SP + 0x400, SP + 0x800]
    lens = [rng.randrange(1, 9), rng.randrange(1, 9)]
    want = []
    for v in range(2):
        E.poke(hdr + 24 * v, lens[v]); E.poke(hdr + 24 * v + 8, bufs[v]); E.poke(hdr + 24 * v + 16, lens[v])
        for k in range(lens[v]):
            x = (rng.getrandbits(64), rng.getrandbits(64))
            E.poke(bufs[v] + 16 * k, x[0]); E.poke(bufs[v] + 16 * k + 8, x[1]); want.append(x)
    sret = BOT + 8 * rng.randrange(0, 2 * (lens[0] + lens[1]))  # inside the block the allocation returns
    r = go(CONCAT_VEC, [sret, hdr])
    if r != 'ret': bump('run ' + r); return
    cap, ptr, ln = E.peek(sret), E.peek(sret + 8), E.peek(sret + 16)
    got = [(E.peek(ptr + 16 * k), E.peek(ptr + 16 * k + 8)) for k in range(min(ln, 64))]
    bump('post holds' if (ln == len(want) and got == want) else 'post broken')

CONCAT_SLICE = 0x8002aa08; FROM_ELEM_OPT = 0x8000438c

def t_badargs():
    # the review's three negative controls (R1-2 to R1-4): each excluded case breaks the code or its post
    E.reset()
    empty_heap()
    case = rng.choice(['odd-a1', 'ss-empty', 'a1-used'])
    sret = SP + 0x40
    if case == 'odd-a1':
        hdr = SP + 0x100 + rng.choice([1, 2, 4])
        for v in range(2): E.poke(hdr + 24 * v, 0); E.poke(hdr + 24 * v + 8, 8); E.poke(hdr + 24 * v + 16, 0)
        r = go(CONCAT_VEC, [sret, hdr])
        bump('odd-a1 ' + ('fault' if r.startswith('fault') else 'NOT CAUGHT ' + r))
    elif case == 'ss-empty':
        arr = SP + 0x200
        for k in range(4): E.poke(arr + 8 * k, rng.getrandbits(64))
        r = go(CONCAT_SLICE, [sret, arr, 0], 200_000)
        ok = r == 'ret' and E.peek(sret + 16) == 0
        bump('ss-empty ' + ('NOT CAUGHT' if ok else 'broken'))
    else:
        o = (rng.getrandbits(64), rng.getrandbits(64))
        E.poke(ALLOC, 1); E.poke(ALLOC + 8, o[0])  # `used` and the next word hold the element's tag and limb
        n = rng.randrange(1, 6)
        r = go(FROM_ELEM_OPT, [sret, ALLOC, n])
        ptr, ln = E.peek(sret + 8), E.peek(sret + 16)
        good = r == 'ret' and ln == n and all(E.peek(ptr + 24 * k) == 1 and E.peek(ptr + 24 * k + 8) == o[0]
                                                for k in range(n))
        bump('a1-used ' + ('NOT CAUGHT' if good else 'broken'))

NEXT_SCALARS = 0x80010798

def t_peak():
    # fresh heap (the top at its bottom, tau = BOT): the result's buffer ends by tau + P, and not by tau + P'
    # for the mutated P' (`runtime-P-zero`, `scalars-P-low`), so the peak claim is exercised
    E.reset()
    empty_heap()
    which = rng.choice(['concat', 'scalars'])
    if which == 'concat':
        hdr = SP + 0x100; bufs = [SP + 0x400, SP + 0x800]; lens = [rng.randrange(0, 9), rng.randrange(1, 9)]
        for v in range(2):
            E.poke(hdr + 24 * v, lens[v]); E.poke(hdr + 24 * v + 8, bufs[v]); E.poke(hdr + 24 * v + 16, lens[v])
        r = go(CONCAT_VEC, [SP + 0x40, hdr])
        P = t2c.alloc_p(16 * sum(lens))
    else:
        tr = SP + 0x100; q = SP + 0x800; buf = SP + 0x1000
        n = rng.randrange(1, 40); E.poke(tr + 320, 0); E.poke(tr, 0)
        for k in range(25): E.poke(tr + 24 + 8 * k, rng.getrandbits(64))
        for k in range(n): E.poke(buf + 16 * k, rng.getrandbits(64)); E.poke(buf + 16 * k + 8, rng.getrandbits(64))
        E.poke(q, n); E.poke(q + 8, buf); E.poke(q + 16, n)
        E.poke(tr + 328, q); E.poke(tr + 336, 0); E.poke(tr + 352, 1)
        cnt = rng.randrange(1, n + 1)
        r = go(NEXT_SCALARS, [SP + 0x40, tr, cnt])
        P = t2.collect_p(cnt)
        if r == 'ret' and E.peek(SP + 0x40) != t2.collect_cap(cnt):
            fail('capacity', cnt, E.peek(SP + 0x40), t2.collect_cap(cnt)); return
    if r != 'ret': fail('peak run', which, r); return
    hs = []; pnt = E.peek(SELF + 8)
    while pnt: hs.append((pnt, E.peek(pnt))); pnt = E.peek(pnt + 8)
    top_used = next((a for a, z in hs if a + z == TOP), TOP)  # the last hole runs to TOP: its start is the top
    if top_used > BOT + P: fail('peak', which, top_used - BOT, P); return
    bump('ok ' + which)

def t_scalarserr():
    # `next_scalars` past the stream's end (`count > |stream|`, no ground waiting, checked or not): `Err`, the niche in
    # the first word and `StreamExhausted` (`2`) in the second, the hole list back to the empty heap's; both exits
    # (the first scalar missing, label 131; a later one, label 150, after the buffer's allocation)
    E.reset()
    empty_heap()
    tr = SP + 0x100; q = SP + 0x800; buf = SP + 0x1000
    n = rng.choice([0, 0, 1, rng.randrange(0, 40)]); E.poke(tr + 320, rng.randrange(0, 4)); E.poke(tr, 0)
    for k in range(25): E.poke(tr + 24 + 8 * k, rng.getrandbits(64))
    for k in range(n): E.poke(buf + 16 * k, rng.getrandbits(64)); E.poke(buf + 16 * k + 8, rng.getrandbits(64))
    E.poke(q, n); E.poke(q + 8, buf); E.poke(q + 16, n)
    E.poke(tr + 328, q); E.poke(tr + 336, 0); E.poke(tr + 352, rng.randrange(0, 2))
    cnt = n + rng.randrange(1, 10)
    before = holes()
    r = go(NEXT_SCALARS, [SP + 0x40, tr, cnt])
    if r != 'ret': fail('err run', r); return
    want = 3 if 'scalars-err-code' in common.MUT else 2
    if E.peek(SP + 0x40) != (1 << 64) - 1: fail('err tag', hex(E.peek(SP + 0x40))); return
    if E.peek(SP + 0x48) != want: fail('err code', E.peek(SP + 0x48), n, cnt); return
    if holes() != before: fail('err holes', n, cnt); return
    bump('ok err first' if n == 0 else 'ok err later')


def holes():
    hs = []; pnt = E.peek(SELF + 8)
    while pnt: hs.append((pnt, E.peek(pnt))); pnt = E.peek(pnt + 8)
    return hs


t0 = time.time()
for _ in range(N):
    if MODE in ('duplex', 'sample'): t_sponge(MODE)
    elif MODE == 'nextscalar': t_next()
    elif MODE == 'grind': t_grind()
    elif MODE == 'unaligned': t_unaligned()
    elif MODE == 'sretfree': t_sretfree()
    elif MODE == 'badargs': t_badargs()
    elif MODE == 'peak': t_peak()
    elif MODE == 'scalarserr': t_scalarserr()
    else: sys.exit('mode?')
print(MODE, N, 'seed', SEED, 'mut' if common.MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))
