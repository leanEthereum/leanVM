# Fuzz wave T1's functions of the faithful image against their frozen contracts (`ProofF/Mem/Defs.lean`,
# `ProofF/Hash/KeccakF/Defs.lean`, `BytecodeNew/Cut.lean`'s `MemcpyGH`), from random states.
#
#   python3 -I wt1.py HERE ELF MODE N SEED [MUT]
#
# Modes: `memset_gen`, `memmove`, `memcpy_rd`, `memcmp`, `keccak_f`, `stubs`. MUT=1 runs a deliberately wrong
# reference (`memset` the byte plus one, `memmove` the source read after the call, `memcpy` the source shifted by one,
# `memcmp` the difference negated, `keccak_f` one round short, `stubs` expecting `a0 = 1`): each must FAIL.
#
# Per case, random registers, the destination in the heap at any alignment or on the caller's stack (at or above the
# entry `sp`, `DstOk`), the sources in the heap, the input region, the static data or the caller's stack (`ReadOk`).
# Checked: the run returns (`ret`, the ABI's registers restored; `stubs`: `halt` with `a0 = 2`); the post's bytes
# against the reference; every other byte of the surroundings kept unless on the stack below `sp`; every doubleword
# written on the stack below `sp` or from `dst` rounded down to `dst + n` (`StackW`; `memcmp`: none); every
# doubleword read in the source's or the destination's doublewords, the stack below `sp`, or (`keccak_f`) the
# image's static data (its tables), so in a window.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; MODE = sys.argv[3]; N = int(sys.argv[4]); SEED = int(sys.argv[5])
MUT = len(sys.argv) > 6 and sys.argv[6] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast, bcmodel as bm

BOT = 0x20000000; INPUT = 0x10000000; DATA = 0xa0000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F = dict(memset=0x8002c7a0, memmove=0x8002c798, memcpy=0x8002c790, memcmp=0x8002c760, keccak_f=0x8001d4c8)
STUBS = [0x80000028, 0x80000030, 0x8000006c, 0x800000b8, 0x800000f8, 0x80000138, 0x800004f8, 0x80000500,
         0x80000508, 0x80000510, 0x80000518, 0x80000760, 0x80000768]
rng = random.Random(SEED)


class E2(emu_fast.FastEmu):
    def load(self, a, n):
        self.read.add((a & emu.M64) & ~7)
        if (a & 7) + n > 8: self.read.add(((a & emu.M64) + 8) & ~7)
        return emu_fast.FastEmu.load(self, a, n)


E = E2(ELF)
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def fail(*a):
    print('FAIL', MODE, *a); bump('FAIL')

def go(pc, args, limit=10_000_000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(pc, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)

def rand_n():
    return rng.choice([0, 1, 2, 7, 8, 9, 15, 16, 17, 23, 24, 31, 32, 33, 63, 64, 65, 100, 255, 256, 1000,
                       rng.randrange(0, 64), 8 * rng.randrange(1, 300) + rng.randrange(0, 8)])

def rand_dst(n):
    if rng.random() < 0.6: return 'heap', BOT + 8 * rng.randrange(0, 4096) + rng.randrange(0, 8)
    return 'stack', SP + 8 * rng.randrange(0, 64) + rng.randrange(0, 8)

def rand_src(n):
    k = rng.choice(['heap', 'input', 'stack', 'data'])
    if k == 'heap': return k, BOT + 0x100000 + rng.randrange(0, 4096)
    if k == 'input': return k, INPUT + rng.randrange(0, 4096)
    if k == 'stack': return k, SP + 0x4000 + rng.randrange(0, 512)
    return k, DATA + rng.randrange(0, 0x1000)

def dw(a, n): return set(range(a & ~7, (a + n + 7) & ~7, 8)) if n else set()
def below_sp(a): return STACKLIM <= a < SP

def check_bytes(lo, before, want):
    after = E.get_bytes(lo, len(before))
    for i in range(len(before)):
        a = lo + i
        w = want(a, before[i])
        if after[i] != w and not below_sp(a): return a
    return None

def check_frame(dst, n):
    for a in E.written:
        if not (below_sp(a) or ((dst & ~7) <= a < dst + n)): return a
    return None

def t_set():
    E.reset()
    n = rand_n(); kind, dst = rand_dst(n); c = rng.getrandbits(64)
    lo, hi = dst - 24, dst + n + 24
    E.put_bytes(lo, bytes(rng.getrandbits(8) for _ in range(hi - lo)))
    before = E.get_bytes(lo, hi - lo)
    r = go(F['memset'], [dst, c, n])
    if r != 'ret': fail('run', r, n); return
    b = ((c + 1) if MUT else c) & 255
    bad = check_bytes(lo, before, lambda a, v: b if dst <= a < dst + n else v)
    if bad is not None: fail('bytes', kind, n, hex(dst), bad - dst); return
    bad = check_frame(dst, n)
    if bad is not None: fail('frame', kind, n, hex(bad - dst)); return
    if E.read: fail('read', kind, n); return
    bump('ok %s %s' % (kind, 'aligned' if dst % 8 == 0 else 'unaligned'))

def t_copy(which):
    E.reset()
    n = rand_n(); kd, dst = rand_dst(n)
    if which == 'memmove' and rng.random() < 0.5:
        ks, src = 'overlap', dst + rng.randrange(-min(n, 64) - 8, min(n, 64) + 9)
        if rng.random() < 0.3: src = (src & ~7) | (dst & 7)
        if dst >= SP and (src & ~7) < SP: return  # `ReadOk`: the source off the callee's stack
    else:
        ks, src = rand_src(n)
        if rng.random() < 0.3: src = (src & ~7) | (dst & 7)
        if dst < src + n and src < dst + n: return
    lo = min(dst, src) - 24; hi = max(dst, src) + n + 24
    if hi - lo > 1 << 20:
        E.put_bytes(src - 8, bytes(rng.getrandbits(8) for _ in range(n + 16)))
        E.put_bytes(dst - 24, bytes(rng.getrandbits(8) for _ in range(n + 48)))
        lo, hi = dst - 24, dst + n + 24
    else:
        E.put_bytes(lo, bytes(rng.getrandbits(8) for _ in range(hi - lo)))
    before = E.get_bytes(lo, hi - lo); srcb = E.get_bytes(src, n)
    r = go(F[which], [dst, src, n])
    if r != 'ret': fail('run', ks, r, n); return
    if MUT and which == 'memmove': srcb = E.get_bytes(src, n)
    if MUT and which == 'memcpy': srcb = E.get_bytes(src + 1, n)
    bad = check_bytes(lo, before, lambda a, v: srcb[a - dst] if dst <= a < dst + n else v)
    if bad is not None: fail('bytes', ks, kd, n, hex(dst), hex(src), bad - dst); return
    bad = check_frame(dst, n)
    if bad is not None: fail('frame', ks, kd, n, hex(bad - dst)); return
    ok_rd = dw(src, n) | dw(dst, n)
    for a in E.read:
        if not (below_sp(a) or a in ok_rd): fail('read', ks, kd, n, hex(a - src)); return
    bump('ok %s %s %s' % (ks, kd, 'aligned' if dst % 8 == src % 8 else 'unaligned'))

def memcmp_val(x, y):
    for a, b in zip(x, y):
        if a != b: return (a - b) & emu.M64
    return 0

def t_cmp():
    E.reset()
    n = rand_n()
    ka, a = rand_src(n); kb, b = rand_src(n)
    xs = bytes(rng.getrandbits(8) for _ in range(n))
    style = rng.choice(['equal', 'prefix', 'random'])
    if style == 'equal': ys = xs
    elif style == 'prefix' and n:
        j = rng.randrange(0, n); ys = xs[:j] + bytes([rng.getrandbits(8)]) + xs[j + 1:]
    else: ys = bytes(rng.getrandbits(8) for _ in range(n))
    if a < b + n and b < a + n:
        if a != b: return
        ys = xs
    E.put_bytes(a, xs); E.put_bytes(b, ys)
    r = go(F['memcmp'], [a, b, n])
    if r != 'ret': fail('run', r, n); return
    want = memcmp_val(xs, ys)
    if MUT: want = (-want) & emu.M64
    if E.x[10] != want: fail('value', style, n, hex(E.x[10]), hex(want)); return
    if E.written: fail('write', n); return
    for x in E.read:
        if x not in dw(a, n) | dw(b, n): fail('read', n, hex(x)); return
    bump('ok %s %s' % (style, 'diff' if want else 'zero'))

def t_keccak():
    E.reset()
    kd = rng.choice(['heap', 'stack'])
    st = BOT + 8 * rng.randrange(0, 4096) if kd == 'heap' else SP + 8 * rng.randrange(0, 64)
    ws = [rng.getrandbits(64) for _ in range(25)]
    if rng.random() < 0.1: ws = [0] * 25
    for k, w in enumerate(ws): E.poke(st + 8 * k, w)
    lo, hi = st - 64, st + 264
    for a in range(lo, st, 8): E.poke(a, rng.getrandbits(64))
    for a in range(st + 200, hi, 8): E.poke(a, rng.getrandbits(64))
    before = E.get_bytes(lo, hi - lo)
    r = go(F['keccak_f'], [st])
    if r != 'ret': fail('run', kd, r); return
    want = bm.keccak_f(ws)
    if MUT:
        save = bm.RC; bm.RC = save[:-1]; want = bm.keccak_f(ws); bm.RC = save
    got = [E.peek(st + 8 * k) for k in range(25)]
    if got != want: fail('lanes', kd); return
    bad = check_bytes(lo, before, lambda a, v: E.rb(a) if st <= a < st + 200 else v)
    if bad is not None: fail('bytes', kd, bad - st); return
    bad = check_frame(st, 200)
    if bad is not None: fail('frame', kd, hex(bad - st)); return
    for a in E.read:
        if not (below_sp(a) or st <= a < st + 200 or DATA <= a < DATA + 0x2000): fail('read', kd, hex(a)); return
    bump('ok %s' % kd)

def t_stubs():
    E.reset()
    pc = rng.choice(STUBS)
    r = go(pc, [rng.getrandbits(64) for _ in range(8)], 100000)
    if r != ('halt1' if MUT else 'halt2'): fail('abort', hex(pc), r); return
    for a in E.written:
        if not below_sp(a): fail('frame', hex(pc), hex(a)); return
    bump('halt2 %x' % pc)

t0 = time.time()
for _ in range(N):
    if MODE == 'memset_gen': t_set()
    elif MODE in ('memmove', 'memcpy_rd'): t_copy('memmove' if MODE == 'memmove' else 'memcpy')
    elif MODE == 'memcmp': t_cmp()
    elif MODE == 'keccak_f': t_keccak()
    elif MODE == 'stubs': t_stubs()
    else: sys.exit('mode?')
print(MODE, N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))
