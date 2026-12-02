# Fuzz wave K1's `try_from_fn` with `verify_layer`'s closure 4 (`LaneWeightsC`, `ProofF/Keccak/LaneWeights/Defs.lean`)
# from random states, the whole image's code run (its `clmul` and `memcpy` too).
#
#   python3 -I wk1_laneweights.py HERE ELF N SEED [MUT]
#
# Per case: random registers, `sret` 8-aligned on the caller's stack (at or above the entry `sp`) or in the heap;
# `eq_lane` 8-aligned, of 25 to 40 random elements, in the heap, the input region, the static data or the caller's
# stack, possibly overlapping `sret`; `beta` random (a tenth of the cases zero or one). Checked: the run returns
# (`ret`, `sp` and the ABI's saved registers restored); the 25 weights at `sret` against the reference
# (`contracts/k1_laneweights.py`); every doubleword written on the stack below `sp` or in `[sret, sret + 400)`
# (`StackW`); every byte of the surroundings outside both kept; every doubleword read in the slice, the stack below
# `sp`, `sret` (`memcpy` reads its destination's doublewords), or the static data (the division's constant). A
# further tenth of the cases have a slice shorter than 25, outside the contract's `Pre`: they must stop with `a0 = 2`
# (reported, not a failure of the contract). MUT=1 swaps the shifted lanes in the reference: the run must FAIL.
import sys, random, time
HERE = sys.argv[1]; ELF = sys.argv[2]; N = int(sys.argv[3]); SEED = int(sys.argv[4])
MUT = len(sys.argv) > 5 and sys.argv[5] == '1'
sys.path.insert(0, HERE)
import emu, emu_fast
from contracts import common
if MUT:
    common.MUT.add('k1lw-swap')
from contracts.k1_laneweights import lane_weights

BOT = 0x20000000; INPUT = 0x10000000; DATA = 0xa0000000
SP = 0xbffff000; STACKLIM = 0xb0000000; RET = 0x80000000
F = 0x80002074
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

def go(args, limit=2_000_000):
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

def below_sp(a): return STACKLIM <= a < SP

def rand_e():
    c = rng.random()
    if c < 0.05: return (0, 0)
    if c < 0.1: return (1, 0)
    return (rng.getrandbits(64), rng.getrandbits(64))

def case():
    E.reset()
    short = rng.random() < 0.1
    n = rng.randrange(0, 25) if short else rng.randrange(25, 41)
    ks = 'stack' if rng.random() < 0.4 else 'heap'
    sret = SP + 8 * rng.randrange(0, 200) if ks == 'stack' else BOT + 8 * rng.randrange(0, 4096)
    ke = rng.choice(['heap', 'input', 'static', 'stack', 'overlap'])
    if ke == 'heap': q = BOT + 0x100000 + 8 * rng.randrange(0, 4096)
    elif ke == 'input': q = INPUT + 8 * rng.randrange(0, 4096)
    elif ke == 'static': q = DATA + 0x1000 + 8 * rng.randrange(0, 512)
    elif ke == 'stack': q = SP + 0x2000 + 8 * rng.randrange(0, 256)
    else: q = sret + 8 * rng.randrange(-60, 60)
    if ke == 'overlap' and (q < SP <= sret or (sret < BOT + 0x10000 and q < BOT)):
        q = sret
    eq = [rand_e() for _ in range(n)]
    regions = [(q - 64, q + 16 * n + 64), (sret - 64, sret + 464)]
    for lo, hi in regions: E.put_bytes(lo, bytes(rng.getrandbits(8) for _ in range(hi - lo)))
    for k, (a, b) in enumerate(eq): E.poke(q + 16 * k, a); E.poke(q + 16 * k + 8, b)
    beta = rand_e()
    before = [E.get_bytes(lo, hi - lo) for lo, hi in regions]
    r = go([sret, q, n, beta[0], beta[1]])
    if short:
        if r != 'halt2': fail('short slice', n, r); return
        bump('short: halt2'); return
    if r != 'ret': fail('run', ks, ke, n, r); return
    want = lane_weights(eq, beta)
    got = [(E.peek(sret + 16 * k), E.peek(sret + 16 * k + 8)) for k in range(25)]
    if got != want: fail('weights', ks, ke, n, next(k for k in range(25) if got[k] != want[k])); return
    for (lo, hi), b0 in zip(regions, before):
        after = E.get_bytes(lo, hi - lo)
        for i in range(hi - lo):
            a = lo + i
            if after[i] != b0[i] and not below_sp(a) and not (sret <= a < sret + 400):
                fail('byte kept', ks, ke, hex(a)); return
    for a in E.written:
        if not (below_sp(a) or sret <= a < sret + 400): fail('frame', ks, ke, hex(a)); return
    for a in E.read:
        if not (below_sp(a) or q <= a < q + 16 * n or sret <= a < sret + 400 or DATA <= a < DATA + 0x1000):
            fail('read', ks, ke, hex(a)); return
    bump('ok %s %s' % (ks, ke))

t0 = time.time()
for _ in range(N): case()
print('laneweights', N, 'seed', SEED, 'mut' if MUT else '', sorted(stats.items()), '%.0fs' % (time.time() - t0))
