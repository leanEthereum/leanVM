# Fuzz the image's machine code against the hypothesis contracts of Alloc/Hyps.lean and DeallocateDefs.lean.
import sys, random
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
sys.path.insert(0, HERE)
import emu, llff
from llff import align_size
BOT, TOP = 0x20000000, 0x78000000
ALLOC = 0xa0002008; SELF = ALLOC + 8
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000  # return sentinel (never executed)
F = dict(dealloc=0x800009a4, aff=0x80000c3c, rust_alloc=0x8002b78c, finish_grow=0x8001038c, do_reserve=0x80003ea4)
# grow_one instances: (entry, align, elem size), read from the disassembly's `addi a4`/`addi a5`
GROW = eval(open(HERE + '/grow.txt').read())
rng = random.Random(SEED)
E = emu.Emu(ELF)
def clusters():
    return rng.choice([BOT, BOT, BOT, TOP - 512, TOP - 512, 0x40000000])
def rand_holes(sorted_p=0.7, kmax=6):
    hs = []
    for _ in range(rng.randrange(0, kmax + 1)):
        for _ in range(20):
            a = clusters() + 8 * rng.randrange(0, 64); s = 8 * rng.randrange(2, 9)
            if rng.random() < 0.15 and a + s < TOP: s = min(TOP - a, s)
            if a + s <= TOP and all(a + s <= b or b + t <= a for b, t in hs):
                hs.append((a, s)); break
    if rng.random() < sorted_p: hs.sort()
    else: rng.shuffle(hs)
    return hs
def put_holes(hs, noise=True):
    E.poke(SELF + 0, 0); E.poke(SELF + 16, BOT); E.poke(SELF + 24, TOP); E.poke(SELF + 32, 0)
    nxt = SELF + 8
    for a, s in hs:
        E.poke(nxt, a); E.poke(a, s); nxt = a + 8
        if noise:
            for o in range(16, min(s, 256), 8): E.poke(a + o, rng.getrandbits(64))
    E.poke(nxt, 0)
def get_holes():
    hs = []; p = E.peek(SELF + 8)
    while p:
        hs.append((p, E.peek(p))); p = E.peek(p + 8)
        if len(hs) > 100: return None
    return hs
def go(pc, args):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(pc, RET)
        # ABI: sp and s0..s11 restored
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)
def instack(a): return STACKLIM <= a < SP
def inhole(hs, a): return any(b <= a < b + s for b, s in hs)
stats = {}
def fail(*a):
    print('FAIL', MODE, *a); stats['FAIL'] = stats.get('FAIL', 0) + 1
def bump(k): stats[k] = stats.get(k, 0) + 1

def t_dealloc(allow8):
    E.reset()
    hs = rand_holes()
    for _ in range(50):
        p = clusters() + 8 * rng.randrange(0, 64) if rng.random() < 0.8 else BOT + 8 * rng.randrange(0, 4)
        raw = rng.choice([0, 1, 7, 8, 15, 16, 17, 24, 25, 32, 40, 64]); s = align_size(raw)
        if p + s <= TOP and all(p + s <= b or b + t <= p for b, t in hs) and (allow8 or p == BOT or p >= BOT + 16):
            break
    else: return
    al = rng.choice([1, 2, 4, 8])
    put_holes(hs)
    for o in range(0, s, 8): E.poke(p + o, rng.getrandbits(64))
    r = go(F['dealloc'], [SELF, p, al, raw])
    m = llff.deallocate(hs, BOT, TOP, p, s)
    if m is None:
        bump('model none')
        if r != 'halt2': fail('stop', hs, p, raw, r)
        return
    got = get_holes()
    if r != 'ret' or got != m or E.x[10] != al or E.x[11] != s:
        fail('post', [(hex(a), b) for a, b in hs], hex(p), raw, r, got and [(hex(a), b) for a, b in got],
             [(hex(a), b) for a, b in m]); return
    for a in E.written:
        if not (instack(a) or a == SELF + 8 or inhole(hs, a) or p <= a < p + s or inhole(m, a)):
            fail('frame', hs, p, raw, hex(a)); return
    bump('ok p=bot' if p == BOT else 'ok')

def t_aff():
    E.reset()
    hs = rand_holes()
    put_holes(hs)
    raw = rng.choice([0, 1, 8, 16, 17, 24, 32, 40, 48, 64, 2 ** 31, 2 ** 63 - 8]); al = rng.choice([1, 2, 4, 8])
    if raw + al > 2 ** 63: return
    res = SP + 8 * rng.randrange(0, 8)
    r = go(F['aff'], [res, SELF, al, raw])
    m = llff.first_fit(hs, align_size(raw), al)
    got = get_holes()
    if r != 'ret': fail('aff', hs, raw, r); return
    if m is None:
        bump('none')
        if E.peek(res + 8) != 0 or got != hs: fail('aff none', hs, raw)
    else:
        bump('some')
        if E.peek(res) != m[0] or E.peek(res + 8) != al or E.peek(res + 16) != align_size(raw) or got != m[1]:
            fail('aff some', hs, raw, al, got, m)
    for a in E.written:
        if not (a in (res, res + 8, res + 16, SELF + 8) or inhole(hs, a)): fail('aff frame', hex(a))

def rand_canon():
    # A tiling of [BOT, x) by blocks in use and holes (no two holes adjacent, each at least 16), then either one hole
    # to TOP, or a block in use to TOP or to 16 or 24 below it with a hole after.
    live = []; holes = []; a = BOT; lasthole = False
    for _ in range(rng.randrange(0, 10)):
        s = 8 * rng.randrange(2, 12)
        if rng.random() < 0.4 and not lasthole: holes.append((a, s)); lasthole = True
        else: live.append((a, s)); lasthole = False
        a += s
    k = rng.random()
    if k < 0.6:
        if lasthole: b, _ = holes.pop(); holes.append((b, TOP - b))
        else: holes.append((a, TOP - a))
    else:
        gap = rng.choice([0, 16, 24, 64, 4096, 1 << 20])
        live.append((a, TOP - gap - a))
        if gap: holes.append((TOP - gap, gap))
    return holes, live
def put_canon(holes, live):
    put_holes(holes)
    used = sum(s for _, s in live)
    E.poke(ALLOC, used)
    for a, s in live:
        for o in range(0, min(s, 128), 8): E.poke(a + o, rng.getrandbits(64))
    return used
def prot(live, own, a): return any(b <= a < b + s for b, s in live if (b, s) not in own)
def heapw(live, own, out, a):
    return instack(a) or a in out or ALLOC <= a < ALLOC + 48 or (BOT <= a < TOP and not prot(live, own, a))
def alloc_mem(h):
    return E.peek(ALLOC + 8) == 0 and E.peek(ALLOC + 40) % 256 == 0 and E.peek(ALLOC + 24) == BOT and \
        E.peek(ALLOC + 32) == TOP and E.peek(ALLOC) == h[1] and get_holes() == h[0]
def rand_size():
    return rng.choice([0, 1, 2, 8, 16, 17, 24, 32, 48, 96, 1024, 1 << 20, 1 << 30, TOP - BOT, 1 << 40, 2 ** 63 - 8])

def t_rust_alloc():
    E.reset()
    holes, live = rand_canon(); used = put_canon(holes, live)
    size = rand_size(); al = rng.choice([1, 2, 4, 8])
    if size + al > 2 ** 63: return
    r = go(F['rust_alloc'], [size, al])
    m = llff.galloc((holes, used), size, al)
    if m is None:
        bump('none')
        if r != 'halt2': fail('rust_alloc stop', r)
        return
    bump('some')
    if r != 'ret' or E.x[10] != m[0] or not alloc_mem(m[1]): fail('rust_alloc post', holes, live, size, al, r)
    for a in E.written:
        if not heapw(live, [], (), a): fail('rust_alloc frame', hex(a))

def pick_old(live, sz):
    # a block in use that is `alignSize (sz * cap)` for some cap >= 1
    c = [(a, s) for a, s in live
         if s <= 4096 and any(align_size(sz * cap) == s for cap in range(max(1, (s - 15) // sz), s // sz + 1))]
    if not c: return None
    a, s = rng.choice(c)
    caps = [cap for cap in range(max(1, (s - 15) // sz), s // sz + 1) if align_size(sz * cap) == s]
    return a, s, rng.choice(caps)
def grow_check(tag, r, holes, live, used, cap, ptr, nc, al, sz, hdr, out, res=None, before=None):
    ovf = 2 ** 63 - al < sz * nc
    old = [(ptr, align_size(sz * cap))] if cap else []
    m = None if ovf else llff.grow_step((holes, used), BOT, TOP, cap, ptr, nc, al, sz)
    if res is not None and ovf:  # finish_grow returns Err(CapacityOverflow)
        bump('ovf')
        if r != 'ret' or E.peek(res) != 1 or E.peek(res + 8) != 0 or not alloc_mem((holes, used)):
            fail(tag, 'ovf post', r)
        return
    if m is None:
        bump('ovf stop' if ovf else 'none')
        if r != 'halt2': fail(tag, 'stop', r, cap, nc, al, sz)
        return
    bump('some cap=0' if cap == 0 else 'some')
    q, h2 = m
    if r != 'ret' or not alloc_mem(h2): fail(tag, 'post', r, holes, live, cap, hex(ptr), nc, al, sz); return
    if res is not None:
        if E.peek(res) != 0 or E.peek(res + 8) != q or E.peek(res + 16) != sz * nc: fail(tag, 'result')
    else:
        if E.peek(hdr) != nc or E.peek(hdr + 8) != q: fail(tag, 'header', E.peek(hdr), nc)
    for k in range(sz * cap):
        if E.rb(q + k) != before[k]: fail(tag, 'copied'); break
    for a in E.written:
        if not heapw(live, old, out, a): fail(tag, 'frame', hex(a)); break

def t_finish_grow():
    E.reset()
    holes, live = rand_canon(); used = put_canon(holes, live)
    al = rng.choice([1, 2, 4, 8]); sz = rng.choice([1, 2, 3, 8, 16, 24, 32, 80, 2 ** 40])
    cap, ptr = 0, rng.getrandbits(64)
    if rng.random() < 0.6:
        o = pick_old(live, sz)
        if o: ptr, _, cap = o
    nc = rng.choice([cap, cap + 1, 2 * cap, 4, 8, 100, 1 << 20, 1 << 27, 1 << 60, 2 ** 64 - 1])
    if nc < cap or nc == 0 or nc >= 2 ** 64: return
    res = SP + 8 * rng.randrange(0, 8)
    before = [E.rb(ptr + k) for k in range(sz * cap)]
    r = go(F['finish_grow'], [res, cap, ptr, nc, al, sz])
    grow_check('finish_grow', r, holes, live, used, cap, ptr, nc, al, sz, None, (res, res + 8, res + 16), res, before)

def t_grow(which):
    E.reset()
    holes, live = rand_canon(); used = put_canon(holes, live)
    if which == 'do_reserve':
        pc, al = F['do_reserve'], 8
        sz = rng.choice([1, 2, 8, 16, 16, 16, 24, 1024, 1025, 2000, 2 ** 33])
    else:
        pc, al, sz = rng.choice(GROW)
    cap, ptr = 0, rng.getrandbits(64) & ~7
    if rng.random() < 0.7:
        o = pick_old(live, sz)
        if o: ptr, _, cap = o
    old = [(ptr, align_size(sz * cap))] if cap else []
    # the header: on the caller's stack, or inside a block in use other than the old buffer
    hdr = SP + 8 * rng.randrange(0, 8)
    if rng.random() < 0.4:
        c = [(a, s) for a, s in live if (a, s) not in old]
        if c:
            a, s = rng.choice(c); hdr = a + 8 * rng.randrange(0, min(s, 4096) // 8 - 1)
    E.poke(hdr, cap); E.poke(hdr + 8, ptr)
    before = [E.rb(ptr + k) for k in range(sz * cap)]
    if which == 'do_reserve':
        ln = rng.choice([0, cap, cap, 3, 1 << 20, 2 ** 64 - 1])
        add = rng.choice([1, 1, 2, 5, 100, 1 << 27, 2 ** 64 - 1])
        nc = max(2 * cap, ln + add, 4)
        r = go(pc, [hdr, ln, add, sz])
    else:
        nc = max(2 * cap, 4)
        r = go(pc, [hdr])
    grow_check(which, r, holes, live, used, cap, ptr, nc, al, sz, hdr, (hdr, hdr + 8), None, before)

def t_mem(which):
    E.reset()
    n = rng.choice([0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 100, 255, 256, 1000])
    dst = BOT + 8 * rng.randrange(0, 4096)
    if rng.random() < 0.5: src = dst + (n + 7) // 8 * 8 + 8 * rng.randrange(0, 16)
    else: src = dst - (n + 7) // 8 * 8 - 8 * rng.randrange(0, 16)
    if src < BOT: return
    for o in range(-16, n + 24, 8): E.poke(dst + o, rng.getrandbits(64)); E.poke(src + o, rng.getrandbits(64))
    before = {a: E.rb(a) for a in list(range(dst - 16, dst + n + 24)) + list(range(src - 16, src + n + 24))}
    c = rng.getrandbits(64)
    r = go(0x8002c790 if which == 'memcpy' else 0x8002c7a0, [dst, src if which == 'memcpy' else c, n])
    if r != 'ret': fail(which, r, n); return
    for k in range(n):
        if E.rb(dst + k) != (before[src + k] if which == 'memcpy' else c & 255): fail(which, 'post', n, k); return
    for a in E.written:
        if not (instack(a) or dst <= a < dst + n): fail(which, 'frame', n, hex(a - dst)); return
    for a, v in before.items():
        if not (dst <= a < dst + n) and E.rb(a) != v: fail(which, 'bytes outside', n, a - dst); return
    bump('ok')

for _ in range(N):
    if MODE == 'dealloc': t_dealloc(False)
    elif MODE == 'dealloc8': t_dealloc(True)
    elif MODE == 'aff': t_aff()
    elif MODE == 'rust_alloc': t_rust_alloc()
    elif MODE == 'finish_grow': t_finish_grow()
    elif MODE in ('memcpy', 'memset'): t_mem(MODE)
    else: t_grow(MODE)
print(MODE, N, sorted(stats.items()))
