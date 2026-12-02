# Fuzz `E::sum` over `verify_layer`'s closure 3 of the faithful image against `SumLocalC`
# (`ProofF/Keccak/SumLocal/Defs.lean`) from random states: what `capture.py` cannot check, the stop and the frame.
#
#   python3 -I wk1_sumlocal.py HERE ELF N SEED [MUT]
#
# Per case: the `Map` (64 bytes: the weights' slice, chunk size 64, `eq_lane`'s iterator, index 0, the zip's length,
# the closure's `&eq_z`) on the caller's stack or in the heap, `eq_z`'s `Vec` header likewise, the three element
# lists in the heap or on the caller's stack, of lengths that make every `dot` defined or not. Checked: where
# `Model.atLocalRust` (`contracts/k1_sumlocal.at_local`) has a value the run returns it (`a0`, `a1`) with the ABI's
# registers restored; where it is `None` the run halts with `a0 = 2` (the exact stop); every doubleword written is on
# the stack below the entry `sp` (`StackW`, no `Out`); every doubleword read is in a window. MUT=1 expects the
# limbs swapped: it must FAIL.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
MUT = len(sys.argv) > 5 and sys.argv[5] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast
from contracts.common import in_window
from contracts.k1_sumlocal import at_local, read_map

BOT = 0x20000000; SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F = 0x80000e5c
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
    print('FAIL', *a); bump('FAIL')


def go(args, limit=50_000_000):
    E.x = [rng.getrandbits(64) for _ in range(32)]; E.x[0] = 0; E.x[2] = SP
    for i, v in enumerate(args): E.x[10 + i] = v
    saved = list(E.x)
    E.written = set(); E.read = set(); E.steps = 0
    try:
        r = E.run(F, RET, limit)
        for i in [2, 8, 9] + list(range(18, 28)):
            if E.x[i] != saved[i]: return 'abi'
        return r
    except emu.Halt:
        return 'halt%d' % E.x[10]
    except emu.Fault as e:
        return 'fault:' + str(e)


class Alloc:
    """Disjoint 8-aligned regions: the heap from `BOT`, the caller's stack from `SP`."""
    def __init__(self):
        self.h = BOT + 8 * rng.randrange(0, 512); self.s = SP + 8 * rng.randrange(0, 8)
    def get(self, n, where=None):
        where = where or rng.choice(['heap', 'heap', 'stack'])
        if where == 'stack' and self.s + n + 64 > 0xc0000000: where = 'heap'
        if where == 'heap':
            a = self.h; self.h += n + 8 * rng.randrange(0, 4)
        else:
            a = self.s; self.s += n + 8 * rng.randrange(0, 4)
        return a


def rand_e():
    k = rng.random()
    if k < 0.05: return (0, 0)
    if k < 0.1: return (1, 0)
    return (rng.getrandbits(64), rng.getrandbits(64))


def put_list(al, xs):
    if not xs and rng.random() < 0.5:
        return rng.getrandbits(64)  # an empty slice asks nothing of its pointer (`ESliceH`)
    p = al.get(16 * len(xs))
    for k, (a, b) in enumerate(xs):
        E.poke(p + 16 * k, a); E.poke(p + 16 * k + 8, b)
    return p


def case():
    E.reset()
    al = Alloc()
    n = rng.choice([0, 1, 5, 63, 64, 65, 127, 128, 192, 256, 320, rng.randrange(0, 400),
                    1600 if rng.random() < 0.1 else 64])
    nz = 64 if rng.random() < 0.75 else rng.choice([0, 1, 5, 63, 65, rng.randrange(0, 70)])
    nl = rng.choice([0, 1, 2, 3, 5, 25, 32, rng.randrange(0, 30)])
    ws = [rand_e() for _ in range(n)]; zs = [rand_e() for _ in range(nz)]; ls = [rand_e() for _ in range(nl)]
    P = put_list(al, ws); Z = put_list(al, zs); Q = put_list(al, ls)
    V = al.get(24); E.poke(V, rng.getrandbits(64)); E.poke(V + 8, Z); E.poke(V + 16, nz)
    a = al.get(64, rng.choice(['stack', 'stack', 'heap']))
    for k, w in enumerate([P, n, 64, Q, Q + 16 * nl, 0, min((n + 63) // 64, nl), V]): E.poke(a + 8 * k, w)
    lists, why = read_map(E, SP, a)
    if lists is None: fail('pre', why); return
    want = at_local(ws, zs, ls)
    lo, hi = min(BOT, SP), 0
    r = go([a])
    for w in E.written:
        if not STACKLIM <= w < SP: fail('frame', hex(w)); return
    for x in E.read:
        if not in_window(x, 8): fail('read', hex(x)); return
    if want is None:
        if r != 'halt2': fail('stop', r, n, nz, nl); return
        bump('halt2'); return
    if r != 'ret': fail('run', r, n, nz, nl); return
    if MUT: want = want[::-1]
    if (E.x[10], E.x[11]) != want: fail('value', n, nz, nl); return
    bump('ok pairs=%d' % min((n + 63) // 64, nl) if min((n + 63) // 64, nl) < 3 else 'ok pairs>=3')


t0 = time.time()
for _ in range(N): case()
print('sumlocal', N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))
