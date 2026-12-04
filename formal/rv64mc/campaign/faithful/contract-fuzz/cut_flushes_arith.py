# The cut predicates of `verifier::layout::flushes_arith` (`Rv64mcFaithful/ProofF/Layout/FlushesArith/Cut.lean`)
# checked at their program counters (`WFcommon.md` 5): runs the faithful image from `_start` on whole guest inputs
# under `capture.Cap` (its shadow `llff.py` heap), and at each label of `Verifier.Layout.FlushesArith` checks the
# Python transcription of its cut, conjunct by conjunct (each `chk` names the Lean conjunct it checks):
#
#   entry (label 0; `Fx`'s dynamic facts, `FlushesArithPre`, `HeapPre`), `C70`, `C171`, the multiplying arm's `C402`,
#   `C490`, `C580`, `C668`, the adding arm's `C300`, the join `J772`, the return `CR` (880).
#
# `tables` calls `flushes_arith` twice (`XOR`: opcode 0, `multiply` false; `MUL`: opcode 1, true). MODE `capture` runs
# the inputs as they are; MODE `shape` perturbs each call at its entry, before the entry's facts are recorded: a random
# opcode (small or any 64-bit word), `multiply` 0, 1 or a random word, random values in every caller-saved register that
# is not an argument (the callee-saved ones are the caller's: `Saved` and `CR` check them), random words over the stack
# the call may use and over the result's slot, and on half the calls the heap's last hole carved into blocks in use with
# the result's slot moved into one of them (`fuzz_flushes.py`'s `heap` carving, copied; the result is copied back to the
# caller's slot after `CR`), and on 60% of the other calls the result's slot at the entry's `sp` exactly, directly
# above the saves (the lowest stack address `HdrH` admits; the caller's 48 bytes there are saved at the entry and
# restored after `CR`). MODE `stop` is `shape` with the heap's last hole cut down at each entry (a block in use before
# it) so that allocations fail inside the parts. On half the runs the first call is aimed: it multiplies, one of the
# arm's parts M1 to M5 is chosen, and a probe pass of the same run records the allocator's top at its peak in each part,
# so that the hole ends between the peak before the chosen part and the part's own (M2, M4 and M5 allocate only what
# the previous part's drop freed, so the probe reports them unreachable). The other calls cut the hole near a cut's
# `D` or anywhere up to the peak. A run that halts inside `flushes_arith` must have `a0 = 2` and no `Room` for the next
# cut's `D` above `τ` (`Parts.lean`'s `Stops`); a halt outside it ends the run without failing it. Each cut's `D` is
# the composition's (`Parts.lean`): the sum of the charges `cF1`, `cF2`, `cM0`, `cM`, `cA`, `cT` of the parts before
# it on the run's path, transcribed from the Lean through `contracts/flushes.py`'s peaks; `charge` checks that the run
# allocates at most the part's own charge between the previous cut and this one (every block's `alignSize`, frees not
# credited). The Model's values are Python ports of `Rv64mc.Model.Layout` and of the cut module's
# prefixes (`aF0` to `aF3`, `mLane`, `aSum`, `arithResult`); `CR` compares the image's result with the port's
# `flushesArithRust` on every call, which a port wrong at any prefix fails (the Model against the Rust is
# `fuzz_flushes.py`'s `FlushesArithC`). The run stops after the second `CR`. Inputs that halt before `tables` never
# reach `flushes_arith`: counted apart, not as failures.
#
# `MUT` (the third argument) is a deliberate mutation, each of which must fail: `reg` (`Alc` with `s6` and `s0`
# swapped), `heap` (`HeapAt` with the last block of `B` left out), `model` (every cut's Model value replaced by
# another: `C70`'s first operand by the second, `aF3` by `aF2`, each partial sum by the next, `aSum 0` by `aSum 1`,
# `result` and `CR`'s value by the other arm's), `frame` (`Base.frame`'s and `CR.frame`'s `StepW` without the
# function's own frame), `saved` (`Saved` with the slots of `ra` and `s0` swapped), `sret` (`Base.sret` as `a0 + 8`),
# `cap` (the capacity pins of `C402`, `C580`, `C668`, `4`, expected `2`), `charge` (each part's charge lowered by 16),
# `regs` (shifts each of `C70.x18`, `C70.x19`, `C171.x18`, the `x27` equations of `C402`, `C490`, `C580`,
# `C70.OpBuf`'s address, the arm conjuncts `R0 .x12 ≠ 0` / `= 0`, `CR.sp` and `CR.regs`; each shifted conjunct records
# its failure and the cut goes on, so the log's `conjuncts failed` line names every one). Standard library only.
#
#   python3 -I cut_flushes_arith.py MODE SEED MUT|- WORDS...
import sys, os, time, struct, collections, random, bisect
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture, bcmodel
from llff import align_size
from contracts.common import BOT, TOP, ALLOC, STACKLIM, STACKTOP
from contracts.layout import read_form, read_vec, read_term, gpow, add_scaled, Bad, buf
from contracts import flushes as fl

ROOT = capture.ROOT
MOD = 'Verifier.Layout.FlushesArith'
BASE = 0x80026bb8
NEED = capture.needs()[MOD]
M64 = (1 << 64) - 1
MODE, SEED, MUTN = sys.argv[1], int(sys.argv[2]), sys.argv[3]
assert MODE in ('capture', 'shape', 'stop'), MODE
ONE, GEN, ZERO = (1, 0), (2, 0), (0, 0)
FRAME = 0x1a0


def lab(n):
    return BASE + 4 * n


def mut(k):
    return k == MUTN


# ---- the Model (`Rv64mc.Model.Layout`) ----
def col(i, e):
    return (((i,), gpow(e)),)


def prod(a, b, e):
    return (((min(a, b), max(a, b)), gpow(e)),)


def const(v):
    return (((), v),)


def add(f, g):
    return add_scaled(f, g, ONE)


def form_sum(fs):
    acc = ()
    for f in fs:
        acc = add(acc, f)
    return acc


def pair(f, push, pull):
    return (f[0] + [tuple(push)], f[1] + [tuple(pull)])


def state_step(f, pc, fp):
    return pair(f, [const(ONE), col(pc, 1), col(fp, 0)], [const(ONE), col(pc, 0), col(fp, 0)])


def counted(f, pre, counter, count, suffix):
    return pair(f, pre + [counter] + suffix, pre + [col(count, 0)] + suffix)


def bytecode(f, pc, count, opcode, operands):
    return counted(f, [const((4, 0)), col(pc, 0)], col(count, 1), count, [const(gpow(opcode))] + operands)


def memory(f, address, count, values):
    return counted(f, [const(GEN), address], col(count, 1), count, values)


def memory_cols(f, address, count, cols):
    return memory(f, address, count, [col(cols[k], 0) if k < len(cols) else const(ZERO) for k in range(2)])


PC, FP, OA, OB, OC, VA, VB, CNTA, CNTB, CNTC, CNTBC = 0, 1, 2, 3, 4, [5, 6], [7, 8], 9, 10, 11, 12
TOWER = [[(0, 0, 0), (1, 1, 0)], [(0, 1, 0), (1, 0, 0), (1, 1, 1)]]
OPERANDS = [col(OA, 0), col(OB, 0), col(OC, 0), const(ZERO), const(ZERO)]   # `arithOperands`
AF0 = state_step(([], []), PC, FP)


def af1(op):
    return bytecode(AF0, PC, CNTBC, op, OPERANDS)


def af2(op):
    return memory_cols(af1(op), prod(FP, OA, 0), CNTA, VA)


def af3(op):
    return memory_cols(af2(op), prod(FP, OB, 0), CNTB, VB)


def m_lane(k):
    return [prod(VA[j], VB[i], e) for j, i, e in TOWER[k]]


def a_sum(i):
    return add(col(VA[i], 0), col(VB[i], 0))


def arith_result(mul):
    return [form_sum(m_lane(k)) for k in range(2)] if mul else [a_sum(i) for i in range(2)]


def flushes_arith(op, mul):
    return memory(af3(op), prod(FP, OC, 0), CNTC, arith_result(mul))


# ---- the charges (`Parts.lean`), through `contracts/flushes.py`'s peaks ----
def shape(f):
    return tuple((m, None) for m, _ in f)


C_F1 = 2 * fl.COLP + fl.state_derived_p(0, 0) + align_size(24 * 5) + 3 * fl.COLP
C_F2 = (2 * align_size(40) + fl.bytecode_p(1, 1, fl.ARITH_OPS) + fl.PRODP +
        fl.memory_cols_p(2, 2, fl.prod(1, 2), VA) + fl.PRODP + fl.memory_cols_p(3, 3, fl.prod(1, 3), VB))
C_M0 = fl.PRODP + align_size(40 * 4) + fl.bufcost(8, 2)
C_M = fl.PRODP + fl.bufcost(8, 2)
C_A = 2 * fl.COLP + align_size(40 * 4) + fl.bufcost(8, 1)


def c_t(mul):
    return fl.PRODP + fl.memory_p(4, 4, fl.prod(1, 4), [shape(f) for f in arith_result(mul)])


def charge_at(name, mul):
    """The composition's `D` at cut `name`: the charges of the parts before it on the path of `multiply = mul`."""
    pre = {'C70': [C_F1], 'C171': [C_F1, C_F2], 'C402': [C_F1, C_F2, C_M0], 'C490': [C_F1, C_F2, C_M0, C_M],
           'C580': [C_F1, C_F2, C_M0, C_M, C_M0], 'C668': [C_F1, C_F2, C_M0, C_M, C_M0, C_M],
           'C300': [C_F1, C_F2, C_A]}
    if name in pre:
        return sum(pre[name])
    arm = [C_M0, C_M, C_M0, C_M, C_M] if mul else [C_A, C_A]
    d = C_F1 + C_F2 + sum(arm)
    return d if name == 'J772' else d + c_t(mul)


def part_charge(name, mul):
    """The charge of the part that ends at cut `name` on the path of `multiply = mul`."""
    if name == 'CR':
        return c_t(mul)
    return {'C70': C_F1, 'C171': C_F2, 'C402': C_M0, 'C490': C_M, 'C580': C_M0, 'C668': C_M, 'C300': C_A,
            'J772': C_M if mul else C_A}[name]


# ---- the static data (`Fx.dVA`, `Fx.dVB`) from the image's link and the template ----
def data_refs():
    import re
    link = open(os.path.join(ROOT, 'Rv64mc/GenF/Link/Verifier/Layout.lean')).read()
    tm = open(os.path.join(ROOT, 'Rv64mc/GenF/Tmpl/Verifier/Layout/FlushesArith.lean')).read()
    i = link.index('kernel_eq head : (liftProg fns)[Idx.Verifier.Layout.FlushesArith]')
    blk = link[:i]
    out = []
    for n in ['d_c16_493630ab', 'd_c16_1f281a4e']:
        m = list(re.finditer(r'  %s := ⟨0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64⟩' % n, blk))[-1]
        hi, lo, ad = (int(m.group(k), 16) for k in (1, 2, 3))
        w = re.search(r'def %s_words : List Word := \[([^\]]*)\]' % n, tm).group(1)
        ws = [int(x.split('#')[0], 16) for x in w.split(',')]
        out.append((n, (hi + lo) & M64, ad, ws))
    return out


DATA = data_refs()
COV = collections.Counter()      # conjunct -> evaluations
FAILS = collections.Counter()
SOFT = []                         # the shifted conjuncts that failed in the current cut (mutation `regs`)
REGS = {'C70.x18', 'C70.x19', 'C171.x18', 'C402.x27', 'C490.x27', 'C580.x27', 'C70.OpBuf', 'C402.arm', 'C490.arm',
        'C580.arm', 'C668.arm', 'C300.arm', 'CR.sp', 'CR.regs'}


class Fail(Exception):
    pass


def shifted(name):
    return mut('regs') and name in REGS


def chk(name, ok, msg=''):
    COV[name] += 1
    if not ok:
        FAILS[name] += 1
        if shifted(name):
            SOFT.append('%s %s' % (name, msg))
            return
        raise Fail('%s %s' % (name, msg))


class Done(Exception):
    pass


class FCap(capture.Cap):
    def __init__(self, elf):
        names = []
        for nm, n, pred in CUTDEFS:
            name = 'arith-%s@%d' % (nm, n)
            capture.CUTS[name] = (MOD, lab(n), self.wrap(pred))
            names.append(name)
        super().__init__(elf, capture.funcs(), [], False, names)
        self.t = None
        self.calls = []

    def wrap(self, pred):
        def p(cap):
            del SOFT[:]
            try:
                pred(cap)
                return '; '.join(SOFT) or None
            except Fail as e:
                return '; '.join(SOFT + [str(e)])
            except Bad as e:
                FAILS['read'] += 1
                return 'read: %s' % e
        return p

    def on_alloc(self, f):
        n0 = len(self.live)
        super().on_alloc(f)
        if self.t is not None and len(self.live) > n0:
            self.t['spent'] += self.live[self.order[self.seq - 1]][0]
            self.t['hpk'] = max(self.t['hpk'], self.hi - self.t['tau'])


# ---- the `shape` perturbation (`fuzz_flushes.py`'s `heap` carving, copied: that module patches the capture) ----
def last_hole_prev(cap):
    h0, hs = cap.holes[-1]
    if h0 + hs != TOP:
        return None
    prev = cap.selfp
    while cap.peek(prev + 8) != h0:
        prev = cap.peek(prev + 8)
        if prev == 0:
            return None
    return prev


def use(cap, a, size):
    q = cap.seq
    cap.seq += 1
    cap.live[a] = (size, q)
    cap.order[q] = a
    bisect.insort(cap.starts, a)
    cap.used += size
    cap.store(cap.alloc, 8, cap.peek(cap.alloc) + size, track=False)


def carve(cap, pieces, slack=1 << 20):
    prev = last_hole_prev(cap)
    if prev is None:
        return []
    h0, hs = cap.holes[-1]
    if sum(s for _, s in pieces) + max(slack, 16) > hs:
        return []
    a, holes, blocks = h0, [], []
    for kind, s in pieces:
        (holes if kind == 'hole' else blocks).append((a, s))
        a += s
    holes.append((a, TOP - a))
    for k, (p, s) in enumerate(holes):
        cap.store(p, 8, s, track=False)
        cap.store(p + 8, 8, holes[k + 1][0] if k + 1 < len(holes) else 0, track=False)
    cap.store(prev + 8, 8, holes[0][0], track=False)
    for p, s in blocks:
        use(cap, p, s)
    cap.holes = cap.holes[:-1] + holes
    cap.hi = bcmodel.hi(cap.holes, TOP)
    return blocks


def perturb(c, r, place=True):
    x = c.x
    x[11] = r.choice([r.randrange(64), r.getrandbits(64)])
    x[12] = r.choice([0, 1, r.getrandbits(64)])
    for k in [5, 6, 7, 13, 14, 15, 16, 17, 28, 29, 30, 31]:
        x[k] = r.getrandbits(64)
    for a in range((x[2] - NEED) & ~7, x[2], 8):
        c.store(a, 8, r.getrandbits(64), track=False)
    placed = ''
    if place and r.random() < 0.5:
        pieces = []
        for _ in range(r.randrange(1, 9)):
            pieces.append(('use', 16 * r.randrange(1, 1025)))
            pieces.append(('hole', 16 * r.randrange(1, 257)))
        blocks = carve(c, pieces[:-1])
        big = [(p, s) for p, s in blocks if s >= 48]
        if big:
            p, s = r.choice(big)
            c.moved = x[10]
            x[10] = p + 8 * r.randrange(0, (s - 48) // 8 + 1)
            placed = ' sret in a block'
    if not placed and r.random() < 0.6:
        c.saved = [(x[2] + k, c.peek(x[2] + k)) for k in range(0, 48, 8)]
        c.moved = x[10]
        x[10] = x[2]
        placed = ' sret at the entry sp'
    for k in range(0, 48, 8):
        c.store(x[10] + k, 8, r.getrandbits(64), track=False)
    return 'opcode %x multiply %x%s' % (x[11], x[12], placed)


# ---- the common part (`Base`, `HeapAt`, `Saved`, `Alc`) ----
def mem_snapshot(c):
    return {p: bytes(pg) for p, pg in c.pages.items()}


def frame_ok(c, out=None):
    """`FrameW (StepW env live (sp + 0x1a0))`: every changed word is in the stack below the entry's `sp`, in the
    allocator's static, or in the heap outside the entry's blocks in use (or in `out`, `CR`'s result slot)."""
    t = c.t
    PS = len(next(iter(c.pages.values())))
    for p, pg in c.pages.items():
        old = t['snap'].get(p)
        if old is None:
            b = c.basepages.get(p)
            old = bytes(b) if b is not None else bytes(PS)
        if old == pg:
            continue
        for o in range(0, PS, 8):
            if pg[o:o + 8] != old[o:o + 8]:
                a = p * PS + o
                if STACKLIM <= a < (t['sp'] if mut('frame') else t['top']) or (out and out[0] <= a < out[1]):
                    continue
                if ALLOC <= a < ALLOC + 48:
                    continue
                if BOT <= a < TOP and not any(b <= a < b + s for b, s in t['live0'].items()):
                    continue
                return 'word %x changed' % a
    return None


def heap_at(c, B, name):
    t = c.t
    D = charge_at(name, t['mul'])
    ch = part_charge(name, t['mul']) - (16 if mut('charge') else 0)
    d = t['spent'] - t['spent0']
    t['spent0'], t['last'] = t['spent'], name
    chk('charge', d <= ch, 'part to %s spent %d > its charge %d' % (name, d, ch))
    if len(c.calls) == 1:
        c.peaks1.append((name, t['hpk']))
    t['hpk'] = c.hi - t['tau']
    if mut('heap') and B:
        B = B[:-1]
    chk('HeapAt.AllocAt', c.mem_holes() == c.holes and c.peek(ALLOC) == sum(s for s, _ in c.live.values()) and
        c.peek(ALLOC + 8) == 0 and c.peek(ALLOC + 40) % 256 == 0 and c.peek(ALLOC + 24) == BOT and
        c.peek(ALLOC + 32) == TOP)
    lv = sorted((p, s) for p, (s, _) in c.live.items())
    want = sorted(B + list(t['live0'].items()))
    chk('HeapAt.perm', lv == want, 'live %d blocks, B ++ live %d' % (len(lv), len(want)))
    for b in B:
        chk('HeapAt.fresh', t['live0'].get(b[0]) != b[1])
        chk('HeapAt.stop', b[0] + b[1] <= t['tau'] + D, '%x+%d > tau %x + %d' % (b[0], b[1], t['tau'], D))
    chk('HeapAt.hi', c.hi <= t['tau'] + D, 'hi %x > %x + %d' % (c.hi, t['tau'], D))


SAVES = [(0x198, 1), (0x190, 8), (0x188, 9), (0x180, 18), (0x178, 19), (0x170, 20), (0x168, 21), (0x160, 22),
         (0x158, 23), (0x150, 24), (0x148, 25), (0x140, 26), (0x138, 27)]


def base(c, B, name):
    t, x = c.t, c.x
    sp = t['sp']
    chk('Base.hsp', x[2] == sp)
    R0 = t['R0']
    saves = SAVES
    if mut('saved'):
        saves = [(0x190 if r == 1 else 0x198 if r == 8 else o, r) for o, r in saves]
    for o, r in saves:
        chk('Base.saved', c.peek(sp + o) == R0[r], 'slot %x' % o)
    chk('Base.sret', x[9] == (R0[10] + (8 if mut('sret') else 0)) & M64)
    heap_at(c, B, name)
    f = frame_ok(c)
    chk('Base.frame', f is None, f or '')
    # `static`, `code`: inside `frame` (the static data and the code are outside its write set)


def alc(c):
    if mut('reg'):
        chk('Alc', c.x[22] == ALLOC + 8 and c.x[8] == ALLOC)
    chk('Alc', c.x[22] == ALLOC and c.x[8] == ALLOC + 8)


def reg(c, r, v, name):
    v += 8 if shifted(name) else 0
    chk(name, c.x[r] == v & M64, 'x%d = %x, want %x' % (r, c.x[r], v & M64))


def pin4(c, r, name):
    """A capacity register pinned to 4 (`r .xN = 4#64`; mutation `cap`: to 2)."""
    reg(c, r, 2 if mut('cap') else 4, name)


def form_at(c, a, want, name):
    f, bs = read_form(c, a)
    chk(name, f == want, 'at %x' % a)
    return bs


def form_reg(c, cap, ptr, ln, want, name):
    """`FormRegH M cap ptr len f bs`: `VecAtH`'s facts with the header given."""
    if ln > cap or ptr + 40 * cap >= 1 << 64 or ln > 1 << 20:
        raise Bad('form header %x %x %x' % (cap, ptr, ln))
    ts, bs = [], buf(cap, ptr, 40)
    for k in range(ln):
        tm, b = read_term(c, ptr + 40 * k)
        ts.append(tm)
        bs += b
    chk(name, tuple(ts) == want, 'cap %d ptr %x len %d' % (cap, ptr, ln))
    return bs


def read_forms(e, a):
    return read_vec(e, a, 24, read_form)


def read_flushes(e, a):
    """`FlushesAtH`: (push, pull), the blocks `b1 ++ b2`."""
    p, b1 = read_vec(e, a, 24, read_forms)
    q, b2 = read_vec(e, a + 24, 24, read_forms)
    return ([tuple(x) for x in p], [tuple(x) for x in q]), b1 + b2


def flushes_at(c, a, want, name):
    f, bs = read_flushes(c, a)
    chk(name, f == (list(want[0]), list(want[1])), 'at %x: push %d pull %d, want %d %d' % (
        a, len(f[0]), len(f[1]), len(want[0]), len(want[1])))
    return bs


# ---- the cuts ----
def cut_entry(c):
    x = c.x
    note = ''
    aim = MODE == 'stop' and not c.calls and c.rng.random() < 0.5
    if MODE in ('shape', 'stop'):
        note = perturb(c, c.rng, not aim)
    if MODE == 'stop':
        note += cut_down(c, c.rng, aim)
        c.inside = True
        if not c.calls:
            c.peaks1.append(('entry', 0))
    R0 = list(x)
    c.t = dict(R0=R0, sp=(x[2] - FRAME) & M64, top=x[2], tau=c.hi, spent=0, spent0=0, last='entry', hpk=0,
               snap=mem_snapshot(c),
               live0={p: s for p, (s, _) in c.live.items()}, op=x[11], mul=x[12] != 0, path=[])
    c.calls.append(note or 'opcode %x multiply %x' % (x[11], x[12]))
    chk('Fx.stk', STACKLIM + NEED <= x[2])
    chk('Fx.al', x[2] % 16 == 0)
    for n, a, ad, ws in DATA:
        chk('Fx.data', a == ad and all(c.peek(a + 8 * k) == w for k, w in enumerate(ws)), n)
    a, n = x[10], 48
    ok = a % 8 == 0 and ((x[2] <= a and a + n <= STACKTOP) or
                         any(b <= a and a + n <= b + s for b, s in c.t['live0'].items()))
    chk('FlushesArithPre.HdrH', ok, 'sret %x' % a)
    chk('HeapPre', c.mem_holes() == c.holes and c.hi <= c.t['tau'])


def cut_c70(c):
    x, sp, R0 = c.x, c.t['sp'], c.t['R0']
    alc(c)
    reg(c, 18, R0[12], 'C70.x18')
    reg(c, 19, R0[11], 'C70.x19')
    bF = flushes_at(c, sp + 0x18, AF0, 'C70.flushes')
    ob = (x[20] + (8 if shifted('C70.OpBuf') else 0), align_size(0x78))
    chk('C70.OpBuf', ob[0] % 8 == 0 and c.live.get(ob[0], (None,))[0] == ob[1], 'at %x' % ob[0])
    c0 = form_at(c, sp + 0xc0, OPERANDS[1 if mut('model') else 0], 'C70.op0')
    c1 = form_at(c, sp + 0xd8, OPERANDS[1], 'C70.op1')
    c2 = form_at(c, sp + 0x120, OPERANDS[2], 'C70.op2')
    base(c, bF + [ob] + c0 + c1 + c2, 'C70')


def cut_c171(c):
    t, sp = c.t, c.t['sp']
    alc(c)
    reg(c, 18, t['R0'][12], 'C171.x18')
    bF = flushes_at(c, sp + 0x18, af2(t['op']) if mut('model') else af3(t['op']), 'C171.flushes')
    base(c, bF, 'C171')


def mid(c, Bt, name):
    """`Mid`: `Base` over the `Flushes`' blocks and `Bt`, `Alc`, `aF3 opcode` at `sp + 0x18`."""
    t = c.t
    alc(c)
    bF = flushes_at(c, t['sp'] + 0x18, af3(t['op']), name + '.Mid.flushes')
    base(c, bF + Bt, name)


def arm(c, name, mul):
    c.t['path'].append(name)
    chk(name + '.arm', (c.t['R0'][12] != 0) == (mul != shifted(name + '.arm')))


def lane(k, n):
    return form_sum(m_lane(k)[:n + (1 if mut('model') else 0)])


def cut_c402(c):
    x, sp = c.x, c.t['sp']
    arm(c, 'C402', True)
    pin4(c, 20, 'C402.cap')
    reg(c, 27, sp + 0x108, 'C402.x27')
    bA = form_reg(c, x[20], x[21], x[23], lane(0, 1), 'C402.acc')
    mid(c, bA, 'C402')


def cut_c490(c):
    x, sp = c.x, c.t['sp']
    arm(c, 'C490', True)
    reg(c, 27, sp + 0x108, 'C490.x27')
    b0 = form_reg(c, x[21], x[24], x[23], form_sum(m_lane(0)[:1 if mut('model') else 2]), 'C490.lane0')
    mid(c, b0, 'C490')


def cut_c580(c):
    x, sp = c.x, c.t['sp']
    arm(c, 'C580', True)
    pin4(c, 21, 'C580.cap')
    reg(c, 27, sp + 0x108, 'C580.x27')
    b0 = form_reg(c, c.peek(sp + 0x10), x[24], x[23], form_sum(m_lane(0)), 'C580.lane0')
    b1 = form_reg(c, x[21], x[25], x[26], lane(1, 1), 'C580.lane1')
    mid(c, b0 + b1, 'C580')


def cut_c668(c):
    x, sp = c.x, c.t['sp']
    arm(c, 'C668', True)
    pin4(c, 25, 'C668.cap')
    b0 = form_reg(c, c.peek(sp + 0x10), x[24], x[23], form_sum(m_lane(0)), 'C668.lane0')
    b1 = form_reg(c, x[25], x[26], x[27], lane(1, 2), 'C668.lane1')
    mid(c, b0 + b1, 'C668')


def cut_c300(c):
    sp = c.t['sp']
    arm(c, 'C300', False)
    bA = form_at(c, sp + 0x120, a_sum(1 if mut('model') else 0), 'C300.lane0')
    mid(c, bA, 'C300')


def cut_j772(c):
    t, x, sp = c.t, c.x, c.t['sp']
    t['path'].append('J772')
    res = arith_result(t['mul'] != mut('model'))
    b0 = form_at(c, sp + 0xf0, res[0], 'J772.res0')
    b1 = form_at(c, sp + 0x108, res[1], 'J772.res1')
    reg(c, 19, c.peek(sp + 0xf8), 'J772.x19')
    reg(c, 23, c.peek(sp + 0x100), 'J772.x23')
    mid(c, b0 + b1, 'J772')


def cut_cr(c):
    try:
        check_cr(c)
    finally:
        c.inside = False
        if c.moved is not None:
            for k in range(0, 48, 8):
                c.store(c.moved + k, 8, c.peek(c.t['R0'][10] + k), track=False)
            c.moved = None
        for a, v in c.saved:
            c.store(a, 8, v, track=False)
        c.saved = []


# ---- the `stop` mode ----
SEQ = {True: ['entry', 'C70', 'C171', 'C402', 'C490', 'C580', 'C668', 'J772', 'CR'],
       False: ['entry', 'C70', 'C171', 'C300', 'J772', 'CR']}
AIM = [('M1', 'C171', True), ('M2', 'C402', True), ('M3', 'C490', True), ('M4', 'C580', True), ('M5', 'C668', True),
       ('A1', 'C171', False), ('A2', 'C300', False)]
STOPS = collections.Counter()


def cut_down(c, r, aim):
    """Cut the heap's last hole down to `X` bytes (a block in use before it). On half the runs the first call is aimed
    (`aim`, and the result's slot not carved into the heap): one part of either arm chosen, `multiply` set to 1 or 0
    to match; a probe pass of the same run with the hole left large records the allocator's top above `τ` at its peak in
    each part (`peaks`), and `X` is drawn above the highest peak before the chosen part and below that part's own peak,
    so that an allocation inside it fails. A part whose peak is not above the earlier ones (its allocations fit in the
    blocks the previous part's drop freed) is reported unreachable. Otherwise `X` is near a cut's `D` or uniform up to
    the peak."""
    x = c.x
    h0, hs = c.holes[-1]
    if aim:
        name, prev, arm = r.choice(AIM)
        x[12] = 1 if arm else 0
        sq = SEQ[arm]
        u = r.random()
        nxt = sq[sq.index(prev) + 1]
        if c.peaks is None:
            X = hs - 64
        else:
            lo = max(v for n, v in c.peaks if n in sq and sq.index(n) <= sq.index(prev))
            hi = dict(c.peaks).get(nxt, lo)
            if hi <= lo:
                return ' multiply %d, aimed at %s, unreachable (peak %d before it, %d in it)' % (x[12], name, lo, hi)
            X = lo + 16 + 16 * int(u * max(0, (hi - lo) // 16 - 2))
        note = ' multiply %d, aimed at %s' % (x[12], name)
    elif r.random() < 0.7:
        mul = x[12] != 0
        X = charge_at(r.choice(SEQ[mul][1:]), mul) + 16 * r.randrange(-3, 4)
        note = ''
    else:
        X = 16 * r.randrange(1, (8248 + 64) // 16)
        note = ''
    X = max(16, X)
    if h0 + hs != TOP or hs <= X + 32 or not carve(c, [('use', hs - X)], slack=X):
        return note + ' last hole not cut'
    return note + ' last hole %d' % X


def on_halt(c):
    """A halt in `stop` mode: inside `flushes_arith`, `Stops V D` for the next cut's `D`."""
    t = c.t
    seq = SEQ[t['mul']]
    nxt = seq[seq.index(t['last']) + 1]
    D = charge_at(nxt, t['mul'])
    key = '%s->%s' % (t['last'], nxt)
    STOPS[key] += 1
    room = t['tau'] + D + 16 <= TOP
    chk('Stops', c.x[10] == 2 and not room, 'in part %s: a0 %d, %d bytes above tau, D %d' % (
        key, c.x[10], TOP - t['tau'], D))


def check_cr(c):
    t, x = c.t, c.x
    R0 = t['R0']
    t['path'].append('CR')
    c.ncr += 1
    k = 8 if mut('regs') else 0
    chk('CR.sp', x[2] == (t['top'] + k) & M64)
    for r in [1, 8, 9] + list(range(18, 28)):
        chk('CR.regs', x[r] == (R0[r] + k) & M64, 'x%d' % r)
    bs = flushes_at(c, R0[10], flushes_arith(t['op'], t['mul'] != mut('model')), 'CR.flushes')
    heap_at(c, bs, 'CR')
    f = frame_ok(c, (R0[10], R0[10] + 48))
    chk('CR.frame', f is None, f or '')
    want = ['C402', 'C490', 'C580', 'C668', 'J772', 'CR'] if t['mul'] else ['C300', 'J772', 'CR']
    chk('path', t['path'] == want, ' '.join(t['path']))


CUTDEFS = [('entry', 0, cut_entry), ('C70', 70, cut_c70), ('C171', 171, cut_c171), ('C402', 402, cut_c402),
           ('C490', 490, cut_c490), ('C580', 580, cut_c580), ('C668', 668, cut_c668), ('C300', 300, cut_c300),
           ('J772', 772, cut_j772), ('CR', 880, cut_cr)]


def run_one(label, words, elf, peaks=None):
    c = FCap(elf)
    c.peaks, c.peaks1 = peaks, []
    c.load_input(words)
    c.ncr = 0
    c.moved = None
    c.saved = []
    c.inside = False
    c.rng = random.Random('%d/%s' % (SEED, label))
    orig = c.hooks[lab(880)]

    def stop(e):
        orig(e)
        if c.ncr >= 2:
            raise Done()
    c.hooks[lab(880)] = stop
    t0 = time.time()
    try:
        c.run(c.start, 0x7ffffff0, 3_000_000_000)
        outcome = 'returned'
    except Done:
        outcome = 'stopped after the second CR'
    except emu.Halt:
        outcome = 'halt %d' % c.x[10]
        if c.inside:
            try:
                on_halt(c)
                outcome = 'stop inside flushes_arith (%s)' % outcome
            except Fail as e:
                c.errs.append(str(e))
    except emu.Fault as e:
        outcome = 'fault: %s' % e
    return dict(label=label, outcome=outcome, peaks=c.peaks1, wall=time.time() - t0, cutres=c.cutres, cutfail=c.cutfail,
                errs=c.errs, calls=c.calls, cov=dict(COV), fails=dict(FAILS))


def main():
    elf = os.path.join(ROOT, 'out/genF.elf')
    out = lambda s: print(s, flush=True)
    out('cut_flushes_arith.py %s' % ' '.join(sys.argv[1:4] + [os.path.basename(p) for p in sys.argv[4:]]))
    out('mode: %s, mutation: %s' % (MODE, MUTN))
    tot = collections.Counter()
    cov = collections.Counter()
    failed = collections.Counter()
    fails = unreached = 0
    t0 = time.time()
    for p in sys.argv[4:]:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        peaks = None
        if MODE == 'stop':
            st = STOPS.copy()
            peaks = run_one(label, words, elf)['peaks']
            STOPS.clear()
            STOPS.update(st)
        COV.clear()
        FAILS.clear()
        r = run_one(label, words, elf, peaks)
        out('run %s: %s, %.0fs; calls: %s' % (label, r['outcome'], r['wall'], '; '.join(r['calls'])))
        for e in r['errs']:
            out('  ERROR ' + e)
            fails += 1
        for (name, ok), k in sorted(r['cutres'].items()):
            out('  cut %s: %s %d' % (name, 'held' if ok else 'FAILED', k))
            tot[(name, ok)] += k
            if not ok:
                fails += k
        for name, msg in r['cutfail'][:5]:
            out('  cut %s FAILED: %s' % (name, msg))
        if not r['calls']:
            if r['outcome'].startswith('halt'):
                out('  never reached flushes_arith (%s before its entry)' % r['outcome'])
                unreached += 1
            else:
                out('  ERROR the run neither reached flushes_arith nor halted')
                fails += 1
        elif MODE == 'stop' and r['outcome'].startswith(('stop inside', 'halt')):
            out('  stopped: %s' % r['outcome'])
        elif r['outcome'] != 'stopped after the second CR':
            out('  ERROR the run did not reach the second CR')
            fails += 1
        cov.update(r['cov'])
        failed.update(r['fails'])
    out('conjuncts evaluated: ' + ', '.join('%s %d' % kv for kv in sorted(cov.items())))
    out('conjuncts failed: ' + (', '.join('%s %d' % kv for kv in sorted(failed.items())) or 'none'))
    if MODE == 'stop':
        out('stops inside flushes_arith, by part: ' + (', '.join('%s %d' % kv for kv in sorted(STOPS.items())) or
                                                        'none'))
    out('summary: %d runs (%d never reach flushes_arith), %s, %d failures, %.0fs' % (
        len(sys.argv) - 4, unreached, ', '.join('%s %s %d' % (n[6:], 'held' if ok else 'FAILED', k)
                                     for (n, ok), k in sorted(tot.items())), fails, time.time() - t0))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
