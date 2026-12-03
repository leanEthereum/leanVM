# The cut predicates of `verifier::layout::tables` (`Rv64mcFaithful/ProofF/Layout/Tables/Cut.lean`) checked at their
# program counters (`WFcommon.md` 5): runs the faithful image from `_start` on whole guest inputs under `capture.Cap`
# (its shadow `llff.py` heap), and at each label of `Verifier.Layout.Tables` checks the Python transcription of its
# cut, conjunct by conjunct (each `chk` names the Lean conjunct it checks):
#
#   entry (label 0; `Fx`'s dynamic facts, `TablesPre`, `HeapPre`), `C60`, `C152`, `C203`, `HS` (340), `HC` (369),
#   `HD` (366), inside a cell `CV` (410), `CA0` (955), `CC0` (1036), `CC1` (574, 859), `CM0` (681), `CM1` (738),
#   `CM2` (806), `HV` (1093); `CX` (1166), `CP` (1292); `CF` (1386), `CS1` (1430), `CS2` (1564), `CD0` (1647, 1756,
#   1864), `CD1` (1937), `CD2` (2076, 2148, 2200), `CD5` (2303), `CJ1` (2357), `CJ2` (2458), `CJ3` (2538), `CJ4`
#   (2627), `CJ5` (2686), the return `CR` (2820).
#
# The Model's values are Python ports of `Rv64mc.Model.Layout` (`colRust`, `prodRust`, `constantRust`, `addRust`,
# `FlushesRust.*` with `memoryCols`, `keccakCellLanesRust`, `layoutLimbRust`, `keccakAddressRust`, `keccakCellRust`,
# `flushesArithRust`, `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`, `tablesRust`) and of the cut module's
# prefixes (`kf0`, `kf1`, `kSide`, `kfSide`, `kfCell`, `sF0`, `dS0`, `dStore`, `dF0`, `dF1`, `jNpc`, `jF0`, `jF2`, ..),
# compared once with the Lean definitions' `#eval` (wave L1b). Each cut's `D` is what the run has allocated since the
# entry (every block's `alignSize`, no credit for frees), the instantiation the composition will use. The run stops
# after the last cut (`LAST`). Inputs that halt before `tables`' entry (the truncated ones) never reach it: counted
# apart, not as failures. `MUT` (the second argument) is a deliberate mutation, each of which must fail: `reg`
# (`LoopRegs` with `s9 = 9`, `CS2` with `s2 = 16`, `Ops` with `s9 = 2`), `heap` (`HeapAt` with the last block of `B`
# left out), `model` (`HC` with `kfCell s (c + 1)`, `CV`'s `values` of the next cell, `CP`'s padding with its first
# output lane changed, and in every cut from `CF` on one Model value replaced by another: `MUT_MODEL`), `frame`
# (`Base.frame`'s and `CR.frame`'s `StepW` without the function's own frame, `[sp, sp + 0x600)`), `saved` (`Saved`
# with the slots of `ra` and `s0` swapped), `sret` (`Base.sret` at `sp + 0x18`), `cap` (the capacity words `CC0`, `CC1`,
# `CM1` and `CM2` pin to 1, for the frees of 40 bytes, expected 2).
# Standard library only.
#
#   python3 -I cut_tables.py SEED MUT|- WORDS...
import sys, os, re, time, struct, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture
from bcmodel import keccak_f
from llff import align_size
from contracts.common import BOT, TOP, ALLOC, STACKLIM, STACKTOP
from contracts.layout import read_form, read_vec, read_term, gpow, add_scaled, Bad

ROOT = capture.ROOT
MOD = 'Verifier.Layout.Tables'
BASE = 0x80027bcc
NEED = capture.needs()[MOD]
M64 = (1 << 64) - 1
SEED, MUTN = int(sys.argv[1]), sys.argv[2]
ONE, GEN, ZERO = (1, 0), (2, 0), (0, 0)


def lab(n):
    return BASE + 4 * n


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


def state_derived(f, pc, fp, npc, nfp):
    return pair(f, [const(ONE), npc, nfp], [const(ONE), col(pc, 0), col(fp, 0)])


def state_step(f, pc, fp):
    return state_derived(f, pc, fp, col(pc, 1), col(fp, 0))


def counted(f, pre, counter, count, suffix):
    return pair(f, pre + [counter] + suffix, pre + [col(count, 0)] + suffix)


def bytecode(f, pc, count, opcode, operands):
    return counted(f, [const((4, 0)), col(pc, 0)], col(count, 1), count, [const(gpow(opcode))] + operands)


def memory(f, address, count, values):
    return counted(f, [const(GEN), address], col(count, 1), count, values)


def memory_if(f, flag, address, count, values):
    counter = add(add(col(count, 0), prod(flag, count, 1)), prod(flag, count, 0))
    return counted(f, [const(GEN), address], counter, count, values)


PC, FP, OM, OTAIL, OB8, OCAP, OOUT, ODDIN, ODDOUT, OUTTWO, OUTALL, FREE, KLEN = 0, 1, [2, 3, 4, 5], 6, 7, 8, 9, 10, \
    11, 12, 13, 14, 15
K_IN, K_OUT = KLEN, KLEN + 25
K_CNT = K_OUT + 25
K_CNT_BC = K_CNT + 26
CELLS = 13


def cell_lanes(odd, c):
    if 9 <= c or (odd and 1 <= c):
        return (2 * c - 1, 2 * c)
    if odd:
        return (None, 0)
    if c == 8:
        return (16, None)
    return (2 * c, 2 * c + 1)


def limb(even, odd, flag, missing):
    a = even if even is not None else missing
    b = odd if odd is not None else missing
    if a == b:
        return const(ZERO) if a is None else col(a, 0)
    fs = [x for x in [None if a is None else col(a, 0), None if a is None else prod(flag, a, 0),
                      None if b is None else prod(flag, b, 0)] if x is not None]
    return form_sum(fs)


def address(c):
    if c < 4:
        return prod(FP, OM[c], 0)
    if c < 8:
        return prod(FP, OTAIL, c - 4)
    if c == 8:
        return prod(FP, OB8, 0)
    return prod(FP, OCAP, c - 9)


def cell(side, lanes, flag, missing, f, c):
    ln = lambda l: None if l is None else lanes + l
    e, o = cell_lanes(False, c), cell_lanes(True, c)
    values = [limb(ln(e[0]), ln(o[0]), flag, missing), limb(ln(e[1]), ln(o[1]), flag, missing)]
    count = K_CNT + CELLS * side + c
    if side == 0:
        return memory(f, address(c), count, values)
    if c == 0:
        return memory(f, prod(FP, OOUT, 0), count, values)
    return memory_if(f, OUTTWO if c == 1 else OUTALL, prod(FP, OOUT, c), count, values)


K_OPERANDS = [col(c, 0) for c in OM + [OTAIL, OB8, OCAP, OOUT, ODDIN, ODDOUT, OUTTWO, OUTALL]]
KF0 = state_step(([], []), PC, FP)
KF1 = bytecode(KF0, PC, K_CNT_BC, 5, K_OPERANDS)


def k_side(s):
    return (0, K_IN, ODDIN, FREE) if s == 0 else (1, K_OUT, ODDOUT, None)


def kf_cell(s, c):
    f = kf_side(s)
    for k in range(c):
        f = cell(*k_side(s), f, k)
    return f


def kf_side(s):
    f = KF1
    for t in range(s):
        for k in range(CELLS):
            f = cell(*k_side(t), f, k)
    return f


FLUSHES_KECCAK = kf_side(2)


def k_limbs(s, c):
    """`kLimbs s c`."""
    side, lanes, flag, missing = k_side(s)
    ln = lambda l: None if l is None else lanes + l
    e, o = cell_lanes(False, c), cell_lanes(True, c)
    return [limb(ln(e[0]), ln(o[0]), flag, missing), limb(ln(e[1]), ln(o[1]), flag, missing)]


def k_count(s, c):
    return K_CNT + CELLS * s + c


def k_flag(c):
    return OUTTWO if c == 1 else OUTALL


def k_addr(s, c):
    return address(c) if s == 0 else prod(FP, OOUT, c)


def k_counter(s, c):
    n = k_count(s, c)
    if s == 0 or c == 0:
        return col(n, 1)
    return add(add(col(n, 0), prod(k_flag(c), n, 1)), prod(k_flag(c), n, 0))
KF = {}


def kfc(s, c):
    if (s, c) not in KF:
        KF[(s, c)] = kf_cell(s, c)
    return KF[(s, c)]


# ---- reading values (`Shared/Repr/Layout.lean`) ----
def read_forms(e, a):
    return read_vec(e, a, 24, read_form)


def read_flushes(e, a):
    """`FlushesAtH`: (push, pull), the blocks `b1 ++ b2`."""
    p, b1 = read_vec(e, a, 24, read_forms)
    q, b2 = read_vec(e, a + 24, 24, read_forms)
    return ([tuple(x) for x in p], [tuple(x) for x in q]), b1 + b2


# ---- the static data (`Fx.dOM` .. `Fx.d7'`) from the image's link and the template ----
def data_refs():
    link = open(os.path.join(ROOT, 'Rv64mc/GenF/Link/Verifier/Layout.lean')).read()
    tm = open(os.path.join(ROOT, 'Rv64mc/GenF/Tmpl/Verifier/Layout/Tables.lean')).read()
    i = link.index('kernel_eq head : (liftProg fns)[Idx.Verifier.Layout.Tables]')
    blk = link[:i]
    out = []
    for n in ['d_c32_b0e6f25f', 'd_c16_fd223b85', 'd_c8_aae89fc0', 'd_c16_5ec0616d', 'd_c8_f13ee6ed', 'd_c8_23d7f42b',
              'd_c8_aae89fc0_1']:
        m = list(re.finditer(r'  %s := ⟨0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64⟩' % n, blk))[-1]
        hi, lo, ad = (int(m.group(k), 16) for k in (1, 2, 3))
        w = re.search(r'def %s_words : List Word := \[([^\]]*)\]' % n, tm).group(1)
        ws = [int(x.split('#')[0], 16) for x in w.split(',')]
        out.append((n, (hi + lo) & M64, ad, ws))
    return out


DATA = data_refs()
COV = collections.Counter()      # conjunct -> evaluations
FAILS = collections.Counter()


class Fail(Exception):
    pass


def chk(name, ok, msg=''):
    COV[name] += 1
    if not ok:
        FAILS[name] += 1
        raise Fail('%s %s' % (name, msg))


class Done(Exception):
    pass


class TCap(capture.Cap):
    def __init__(self, elf):
        names = []
        for nm, n, pred in CUTDEFS:
            name = 'tables-%s@%d' % (nm, n)
            capture.CUTS[name] = (MOD, lab(n), self.wrap(pred))
            names.append(name)
        super().__init__(elf, capture.funcs(), [], False, names)
        self.t = None

    def wrap(self, pred):
        def p(cap):
            try:
                pred(cap)
                return None
            except Fail as e:
                return str(e)
            except Bad as e:
                FAILS['read'] += 1
                return 'read: %s' % e
            finally:
                if pred is LAST[2]:
                    cap.done_last = True
        return p

    def on_alloc(self, f):
        n0 = len(self.live)
        super().on_alloc(f)
        if self.t is not None and len(self.live) > n0:
            self.t['spent'] += self.live[self.order[self.seq - 1]][0]


# ---- the common part (`Base`, `HeapAt`, `Saved`, `Alc`) ----
def mem_snapshot(c):
    return {p: bytes(pg) for p, pg in c.pages.items()}


def frame_ok(c, out=None):
    """`FrameW (StepW env live (sp + 0x600))`: every changed word is in the stack below the entry's `sp`, in the
    allocator's static, or in the heap outside the entry's blocks in use (or in `out`, `CR`'s `sret` header)."""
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
                if STACKLIM <= a < (t['sp'] if 'frame' in MUTN else t['top']) or (out and out[0] <= a < out[1]):
                    continue
                if ALLOC <= a < ALLOC + 48:
                    continue
                if BOT <= a < TOP and not any(b <= a < b + s for b, s in t['live0'].items()):
                    continue
                return 'word %x changed' % a
    return None


def heap_at(c, B, D):
    t = c.t
    if 'heap' in MUTN and B:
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


def base(c, B):
    t, x = c.t, c.x
    sp = t['sp']
    chk('Base.hsp', x[2] == sp)
    R0 = t['R0']
    saves = [(0x5f8, 1), (0x5f0, 8), (0x5e8, 9), (0x5e0, 18), (0x5d8, 19), (0x5d0, 20), (0x5c8, 21), (0x5c0, 22),
             (0x5b8, 23), (0x5b0, 24), (0x5a8, 25), (0x5a0, 26), (0x598, 27)]
    if 'saved' in MUTN:
        saves = [(0x5f0 if r == 1 else 0x5f8 if r == 8 else o, r) for o, r in saves]
    for o, r in saves:
        chk('Base.saved', c.peek(sp + o) == R0[r], 'slot %x' % o)
    chk('Base.sret', c.peek(sp + (0x18 if 'sret' in MUTN else 0x10)) == R0[10])
    heap_at(c, B, t['spent'])
    f = frame_ok(c)
    chk('Base.frame', f is None, f or '')
    # `static`, `code`: inside `frame` (the static data and the code are outside its write set)


def alc(c):
    chk('Alc', c.x[9] == ALLOC and c.x[8] == ALLOC + 8)


def reg(c, r, v, name):
    chk(name, c.x[r] == v, 'x%d = %x, want %x' % (r, c.x[r], v))


def pin1(c, a, name):
    """A capacity word pinned to 1 (`M.getMem a = 1#64`; mutation `cap`: to 2)."""
    chk(name, c.peek(a) == (2 if 'cap' in MUTN else 1), 'cap %d at %x' % (c.peek(a), a))


def form_at(c, a, want, name):
    f, bs = read_form(c, a)
    chk(name, f == want, 'at %x' % a)
    return bs


def flushes_at(c, a, want, name):
    f, bs = read_flushes(c, a)
    chk(name, f == (list(want[0]), list(want[1])), 'at %x: push %d pull %d, want %d %d' % (
        a, len(f[0]), len(f[1]), len(want[0]), len(want[1])))
    return bs


# ---- the cuts ----
def cut_entry(c):
    x = c.x
    c.t = dict(R0=list(x), sp=(x[2] - 0x600) & M64, top=x[2], tau=c.hi, spent=0, snap=mem_snapshot(c),
               live0={p: s for p, (s, _) in c.live.items()})
    chk('Fx.stk', STACKLIM + NEED <= x[2])
    chk('Fx.al', x[2] % 16 == 0)
    chk('Fx.hsp', True)                         # `R0 .x2 = sp + 0x600`: `sp` is defined so
    for n, a, ad, ws in DATA:
        chk('Fx.data', a == ad and all(c.peek(a + 8 * k) == w for k, w in enumerate(ws)), n)
    a, n = x[10], 24
    ok = a % 8 == 0 and ((x[2] <= a and a + n <= STACKTOP) or
                         any(b <= a and a + n <= b + s for b, s in c.t['live0'].items()))
    chk('TablesPre.HdrH', ok, 'sret %x' % a)
    chk('HeapPre', c.mem_holes() == c.holes and c.hi <= c.t['tau'])


def cut_c60(c):
    x, sp = c.x, c.t['sp']
    alc(c)
    reg(c, 18, 1, 'C60.x18')
    reg(c, 26, 8, 'C60.x26')
    bF = flushes_at(c, sp + 0x4c0, KF0, 'C60.flushes')
    ob = (x[22], align_size(0x120))
    chk('C60.ob', x[22] % 8 == 0)
    bc = form_at(c, sp + 0x2c0, col(2, 0), 'C60.col')
    base(c, bF + [ob] + bc)


def cut_c152(c):
    x, sp = c.x, c.t['sp']
    alc(c)
    for r, v in [(18, 1), (19, 6), (20, 9), (21, 7), (23, 10), (26, 8)]:
        reg(c, r, v, 'C152.regs')
    bF = flushes_at(c, sp + 0x4c0, KF0, 'C152.flushes')
    ob = (x[22], align_size(0x120))
    chk('C152.ob', x[22] % 8 == 0)
    ebs = []
    for k in range(8):
        ebs += form_at(c, x[22] + 24 * k, K_OPERANDS[k], 'C152.arr')
    bc = form_at(c, sp + 0x2c0, col(10, 0), 'C152.col')
    base(c, bF + [ob] + ebs + bc)


def cut_c203(c):
    sp = c.t['sp']
    alc(c)
    for r, v in [(18, 1), (19, 6), (20, 9), (21, 7), (23, 10), (24, 11), (25, 12), (26, 8), (27, 13)]:
        reg(c, r, v, 'C203.regs')
    bF = flushes_at(c, sp + 0x4c0, KF1, 'C203.flushes')
    base(c, bF)


def opt_usize(c, a, v, name):
    if v is None:
        chk(name, c.peek(a) == 0, 'at %x' % a)
    else:
        chk(name, c.peek(a) == 1 and c.peek(a + 8) == v, 'at %x' % a)


def lane_tabs(c):
    sp = c.t['sp']
    for k in range(CELLS):
        e, o = cell_lanes(False, k), cell_lanes(True, k)
        opt_usize(c, sp + 0x120 + 32 * k, e[0], 'LaneTabs')
        opt_usize(c, sp + 0x130 + 32 * k, e[1], 'LaneTabs')
        opt_usize(c, sp + 0x2c0 + 32 * k, o[0], 'LaneTabs')
        opt_usize(c, sp + 0x2d0 + 32 * k, o[1], 'LaneTabs')


def side_tup(c, s):
    sp, k = c.t['sp'], k_side(s)
    chk('SideTup', c.peek(sp + 0x470 + 40 * s) == k[0] and c.peek(sp + 0x478 + 40 * s) == k[1] and
        c.peek(sp + 0x480 + 40 * s) == k[2], 'side %d' % s)
    opt_usize(c, sp + 0x488 + 40 * s, k[3], 'SideTup')


def side_slots(c, s):
    sp, k = c.t['sp'], k_side(s)
    chk('SideSlots.next', c.peek(sp + 0x18) == s + 1)
    chk('SideSlots.base', c.peek(sp + 0x20) == K_CNT + CELLS * s)
    chk('SideSlots.side', c.peek(sp + 0x28) == s)
    chk('SideSlots.env', c.peek(sp + 0x30) == sp + 0x568)
    chk('SideSlots.lanes', c.peek(sp + 0x568) == k[1])
    chk('SideSlots.flag', c.peek(sp + 0x580) == k[2])
    opt_usize(c, sp + 0x60, k[3], 'SideSlots.missing')


def loop_regs(c):
    alc(c)
    reg(c, 18, 1, 'LoopRegs')
    reg(c, 24, 2, 'LoopRegs')
    reg(c, 25, 9 if 'reg' in MUTN else 8, 'LoopRegs')
    reg(c, 27, c.t['sp'] + 0x520, 'LoopRegs')


def cut_hs(c):
    s = c.x[10]
    chk('HS.s', s < 2)
    c.t['side'] = s
    loop_regs(c)
    bF = flushes_at(c, c.t['sp'] + 0x4c0, kf_side(s), 'HS.flushes')
    lane_tabs(c)
    for t in range(s, 2):
        side_tup(c, t)
    base(c, bF)
    c.t.setdefault('hs', []).append(s)


def cell_cut(c, name, done):
    s, k = c.t['side'], c.x[19]       # `s`: the side the run is in, `HS`'s `a0`
    if name == 'HC':
        c.t['cell'] = k               # the cell the run is in, for the cuts inside it
    chk(name + '.s', s < 2)
    chk(name + '.c', k < CELLS)
    loop_regs(c)
    n = k + 1 if done else k
    if name == 'HC' and 'model' in MUTN:
        n += 1
    bF = flushes_at(c, c.t['sp'] + 0x4c0, kfc(s, min(n, CELLS)), name + '.flushes')
    side_slots(c, s)
    lane_tabs(c)
    for t in range(s + 1, 2):
        side_tup(c, t)
    base(c, bF)
    c.t.setdefault(name, []).append((s, k))
    if name == 'HD':
        chk('HD.c', k == c.t['cell'], 'x19 %d, cell %d' % (k, c.t['cell']))


def cut_hc(c):
    cell_cut(c, 'HC', False)


def cut_hd(c):
    cell_cut(c, 'HD', True)


# ---- inside a cell ----
def term_buf(c, p, want, name):
    """`TermBufH`: a one-term form's terms' buffer at `p`, no header."""
    t, bs = read_term(c, p)
    chk(name, len(want) == 1 and t == want[0], 'at %x' % p)
    return [(p, align_size(40))] + bs


def cell_ctx(c, name, n_done, Bt):
    """`Cell s c n Bt`: the run's side and cell (from `HS` and `HC`), `n_done` cells folded."""
    s, k = c.t['side'], c.t['cell']
    chk(name + '.Cell.s', s < 2)
    chk(name + '.Cell.c', k < CELLS)
    alc(c)
    reg(c, 18, 1, name + '.Cell.x18')
    reg(c, 19, k, name + '.Cell.x19')
    bF = flushes_at(c, c.t['sp'] + 0x4c0, kfc(s, n_done(k)), name + '.Cell.flushes')
    side_slots(c, s)
    lane_tabs(c)
    for t in range(s + 1, 2):
        side_tup(c, t)
    base(c, bF + Bt)
    c.t.setdefault(name, []).append((s, k))
    return s, k


def vals(c, s, k, name):
    sp, v = c.t['sp'], k_limbs(s, k)
    if 'model' in MUTN and name == 'CV':
        v = k_limbs(s, (k + 1) % CELLS)
    return form_at(c, sp + 0x508, v[0], name + '.Vals') + form_at(c, sp + 0x520, v[1], name + '.Vals')


def cur(c):
    return c.t['side'], c.t['cell']


def cut_cv(c):
    s, k = cur(c)
    loop_regs(c)
    reg(c, 26, k_count(s, k), 'CV.x26')
    bv = vals(c, s, k, 'CV')
    cell_ctx(c, 'CV', lambda k: k, bv)


def cut_ca0(c):
    s, k = cur(c)
    chk('CA0.side', s == 0)
    loop_regs(c)
    reg(c, 26, k_count(0, k), 'CA0.x26')
    bv = vals(c, 0, k, 'CA0')
    ba = form_at(c, c.t['sp'] + 0xc0, address(k), 'CA0.addr')
    cell_ctx(c, 'CA0', lambda k: k, bv + ba)


def cut_cc0(c):
    s, k = cur(c)
    sp = c.t['sp']
    chk('CC0.side', s == 0)
    reg(c, 25, 8, 'CC0.x25')
    reg(c, 27, sp + 0x520, 'CC0.x27')
    bv = vals(c, 0, k, 'CC0')
    bk = form_at(c, sp + 0x538, const(GEN), 'CC0.const')
    pin1(c, sp + 0x538, 'CC0.cap')
    chk('CC0.x22', c.x[22] == c.peek(sp + 0x540))
    ba = form_at(c, sp + 0x550, address(k), 'CC0.addr')
    cell_ctx(c, 'CC0', lambda k: k + 1, bv + bk + ba)


def cut_cc1(c):
    s, k = cur(c)
    sp = c.t['sp']
    chk('CC1.side', s == 1)
    reg(c, 27, sp + 0x520, 'CC1.x27')
    if k != 0:
        reg(c, 24, 2, 'CC1.x24x25')
        reg(c, 25, 8, 'CC1.x24x25')
    bv = vals(c, 1, k, 'CC1')
    bk = form_at(c, sp + 0x538, const(GEN), 'CC1.const')
    pin1(c, sp + 0x538, 'CC1.cap')
    chk('CC1.x23', c.x[23] == c.peek(sp + 0x540))
    ba = form_at(c, sp + 0x550, k_addr(1, k), 'CC1.addr')
    pin1(c, sp + 0x550, 'CC1.addrcap')
    chk('CC1.x22', c.x[22] == c.peek(sp + 0x558))
    cell_ctx(c, 'CC1', lambda k: k + 1, bv + bk + ba)


def cut_cm0(c):
    s, k = cur(c)
    sp = c.t['sp']
    chk('CM0.side', s == 1)
    chk('CM0.c', 0 < k)
    reg(c, 20, k_flag(k), 'CM0.x20')
    reg(c, 26, k_count(1, k), 'CM0.x26')
    bv = vals(c, 1, k, 'CM0')
    ba = term_buf(c, c.x[22], k_addr(1, k), 'CM0.addr')
    bc = form_at(c, sp + 0xf0, col(k_count(1, k), 0), 'CM0.col')
    cell_ctx(c, 'CM0', lambda k: k, bv + ba + bc)


def cut_cm1(c):
    s, k = cur(c)
    sp, n, f = c.t['sp'], k_count(1, k), k_flag(k)
    chk('CM1.side', s == 1)
    chk('CM1.c', 0 < k)
    reg(c, 20, max(f, n), 'CM1.x20')
    reg(c, 21, min(f, n), 'CM1.x21')
    reg(c, 26, n, 'CM1.x26')
    bv = vals(c, 1, k, 'CM1')
    ba = term_buf(c, c.x[22], k_addr(1, k), 'CM1.addr')
    bc = form_at(c, sp + 0xf0, add(col(n, 0), prod(f, n, 1)), 'CM1.acc')
    br = form_at(c, sp + 0x538, prod(f, n, 1), 'CM1.rhs')
    pin1(c, sp + 0x538, 'CM1.cap')
    chk('CM1.x23', c.x[23] == c.peek(sp + 0x540))
    cell_ctx(c, 'CM1', lambda k: k, bv + ba + bc + br)


def cut_cm2(c):
    s, k = cur(c)
    sp, n, f = c.t['sp'], k_count(1, k), k_flag(k)
    chk('CM2.side', s == 1)
    chk('CM2.c', 0 < k)
    loop_regs(c)
    reg(c, 26, n, 'CM2.x26')
    bv = vals(c, 1, k, 'CM2')
    ba = term_buf(c, c.x[22], k_addr(1, k), 'CM2.addr')
    bc = form_at(c, sp + 0xf0, k_counter(1, k), 'CM2.counter')
    br = form_at(c, sp + 0x538, prod(f, n, 0), 'CM2.rhs')
    pin1(c, sp + 0x538, 'CM2.cap')
    chk('CM2.x23', c.x[23] == c.peek(sp + 0x540))
    cell_ctx(c, 'CM2', lambda k: k, bv + ba + bc + br)


def cut_hv(c):
    s, k = cur(c)
    loop_regs(c)
    bv = vals(c, s, k, 'HV')
    cell_ctx(c, 'HV', lambda k: k + 1, bv)


def cut_cx(c):
    alc(c)
    bF = flushes_at(c, c.t['sp'] + 0x4c0, FLUSHES_KECCAK, 'CX.flushes')
    base(c, bF)


def keccak_padding():
    """`keccakPaddingRust.map limbs`: 92 zeros, `keccak_f` of the zero state at `KECCAK_OUT`."""
    out = keccak_f([0] * 25)
    pad = [(0, 0)] * 92
    for l in range(25):
        pad[K_OUT + l] = (out[l], 0)
    return pad


KECCAK_PADDING = keccak_padding()


def e_buf(c, p, es, name):
    """`EBufH`: `es` at `p`, the one block."""
    n = 16 * len(es)
    chk(name + '.range', p + n < 1 << 64)
    chk(name + '.elems', all((c.peek(p + 16 * k), c.peek(p + 16 * k + 8)) == e for k, e in enumerate(es)), 'at %x' % p)
    return [(p, align_size(n))] if n else []


def cut_cp(c):
    alc(c)
    bF = flushes_at(c, c.t['sp'] + 0x30, FLUSHES_KECCAK, 'CP.flushes')
    pad = KECCAK_PADDING
    if 'model' in MUTN:
        pad = pad[:K_OUT] + [(pad[K_OUT][0] ^ 1, 0)] + pad[K_OUT + 1:]
    bp = e_buf(c, c.x[19], pad, 'CP.padding')
    base(c, bF + bp)


# ---- the other tables' Model (`flushesArithRust`, `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`) ----
EMPTY = ([], [])
ZOPS = [const(ZERO), const(ZERO)]
TOWER = [[(0, 0, 0), (1, 1, 0)], [(0, 1, 0), (1, 0, 0), (1, 1, 1)]]      # `towerLanesRust`


def memory_cols(f, address, count, columns):
    """`FlushesRust.memoryCols`: limb `l` is `col(columns[l], 0)`, or `constant(0)` past the slice."""
    return memory(f, address, count, [col(columns[l], 0) if l < len(columns) else const(ZERO) for l in range(2)])


def flushes_arith(opcode, multiply):
    """`flushesArithRust` (`ArithCol`: pc 0, fp 1, o_a 2, o_b 3, o_c 4, va [5, 6], vb [7, 8], counts 9 to 12)."""
    va, vb = [5, 6], [7, 8]
    f = state_step(EMPTY, 0, 1)
    f = bytecode(f, 0, 12, opcode, [col(2, 0), col(3, 0), col(4, 0)] + ZOPS)
    f = memory_cols(f, prod(1, 2, 0), 9, va)
    f = memory_cols(f, prod(1, 3, 0), 10, vb)
    if multiply:
        res = [form_sum([prod(va[j], vb[k], e) for j, k, e in lane]) for lane in TOWER]
    else:
        res = [add(col(va[i], 0), col(vb[i], 0)) for i in range(2)]
    return memory(f, prod(1, 4, 0), 11, res)


# `SetCol`: pc 0, fp 1, o 2, k [3, 4], cnt 5, cnt_bc 6
S_OPS = [col(2, 0), col(3, 0), col(4, 0)] + ZOPS
S_F0 = state_step(EMPTY, 0, 1)
S_F1 = bytecode(S_F0, 0, 6, 2, S_OPS)
FLUSHES_SET = memory_cols(S_F1, prod(1, 2, 0), 5, [3, 4])


# `DerefCol`: pc 0, fp 1, o1 2, o2 3, o3 4, f_pc 5, f_fp 6, ptr 7, v3 [8, 9], counts 10 to 13
def d_gated(lane):
    return [col(lane, 0), prod(5, lane, 0), prod(6, lane, 0)]


D_S0 = d_gated(8) + [prod(5, 0, 2), prod(6, 1, 0)]
D_S1 = d_gated(9)
D_POS0 = [0x120, 0x138, 0x150, 0x508, 0x520]
D_STORE = [form_sum(D_S0), form_sum(D_S1)]
D_OPS = [col(2, 0), col(3, 0), col(4, 0), col(5, 0), col(6, 0)]
D_F0 = state_step(EMPTY, 0, 1)
D_F1 = bytecode(D_F0, 0, 13, 3, D_OPS)
FLUSHES_DEREF = memory_cols(memory(memory_cols(D_F1, prod(1, 2, 0), 10, [7]), prod(7, 3, 0), 11, D_STORE),
                            prod(1, 4, 0), 12, [8, 9])

# `JumpCol`: pc 0, fp 1, o_c 2, o_d 3, o_f 4, v_cond 5, v_pc 6, v_fp 7, counts 8 to 11, w 12, b 13
J_ADD1 = add(prod(13, 6, 0), prod(13, 0, 1))
J_NPC = add(J_ADD1, col(0, 1))
J_ADD2 = add(prod(13, 7, 0), prod(13, 1, 0))
J_NFP = add(J_ADD2, col(1, 0))
J_OPS = [col(2, 0), col(3, 0), col(4, 0)] + ZOPS
J_F0 = state_derived(EMPTY, 0, 1, J_NPC, J_NFP)
J_F2 = memory_cols(bytecode(J_F0, 0, 11, 4, J_OPS), prod(1, 2, 0), 8, [5])
FLUSHES_JUMP = memory_cols(memory_cols(J_F2, prod(1, 3, 0), 9, [6]), prod(1, 4, 0), 10, [7])

# `tablesRust`: (opcode, padding, flushes)
TABLES = [(0, [ZERO] * 13, flushes_arith(0, False)), (1, [ZERO] * 13, flushes_arith(1, True)),
          (2, [ZERO] * 7, FLUSHES_SET), (3, [ZERO] * 14, FLUSHES_DEREF), (4, [ZERO] * 14, FLUSHES_JUMP),
          (5, KECCAK_PADDING, FLUSHES_KECCAK)]


# ---- the cuts after `KECCAK`'s table (T16 to T32) ----
def mut(name):
    """The `model` mutation of the cut `name`."""
    return 'model' in MUTN and name in MUT_MODEL


MUT_MODEL = {'CF', 'CS1', 'CS2', 'CD0', 'CD1', 'CD2', 'CD5', 'CJ1', 'CJ2', 'CJ3', 'CJ4', 'CJ5', 'CR'}


def tab_at(c, fa, pa, k, name):
    """`TabAt`: table `k`'s flushes at `fa`, its padding in the buffer at `pa`."""
    _, pad, fl = TABLES[k]
    return flushes_at(c, fa, fl, name + '.flushes') + e_buf(c, pa, pad, name + '.padding')


def kept(c, name):
    """`Kept`: the result's buffer at `s5`, `KECCAK`'s table."""
    x, sp = c.x, c.t['sp']
    chk(name + '.Kept.res', x[21] % 8 == 0)
    return [(x[21], align_size(0x1e0))] + tab_at(c, sp + 0x30, x[19], 5, name + '.Kept.keccak')


def fin3(c, name, swap=False):
    """`Fin3`: `XOR`, `MUL`, `SET` at their slots (`swap`: the `model` mutation, `SET`'s and `MUL`'s tables)."""
    sp = c.t['sp']
    return (tab_at(c, sp + 0x60, c.peek(sp + 0x28), 0, name + '.Fin3') +
            tab_at(c, sp + 0x90, c.peek(sp + 0x20), 2 if swap else 1, name + '.Fin3') +
            tab_at(c, sp + 0xc0, c.peek(sp + 0x18), 1 if swap else 2, name + '.Fin3'))


def op_buf(c, p, name):
    chk(name + '.OpBuf', p % 8 == 0)
    return [(p, align_size(0x78))]


def empty_flushes(c, a, name):
    """`FlushesAtH M a {} []`."""
    chk(name + '.nil', flushes_at(c, a, EMPTY, name) == [])


def ops(c, name):
    for r, v in [(25, 1), (26, 2), (22, 4), (20, 5)]:
        reg(c, r, (v + 1) if ('reg' in MUTN and r == 25) else v, name + '.Ops')


def cut_cf(c):
    sp, x = c.t['sp'], c.x
    alc(c)
    reg(c, 23, sp + 0x520, 'CF.x23')
    bK = kept(c, 'CF')
    b0 = tab_at(c, sp + 0x60, x[24], 1 if mut('CF') else 0, 'CF.xor')
    b1 = tab_at(c, sp + 0x90, x[25], 1, 'CF.mul')
    empty_flushes(c, sp + 0x120, 'CF.default')
    base(c, bK + b0 + b1)


def cut_cs1(c):
    sp, x = c.t['sp'], c.x
    alc(c)
    reg(c, 23, sp + 0x520, 'CS1.x23')
    bK = kept(c, 'CS1')
    b0 = tab_at(c, sp + 0x60, x[24], 0, 'CS1.xor')
    b1 = tab_at(c, sp + 0x90, x[25], 1, 'CS1.mul')
    bF = flushes_at(c, sp + 0x120, S_F0, 'CS1.flushes')
    ob = op_buf(c, x[20], 'CS1')
    o = S_OPS[1:] if mut('CS1') else S_OPS
    cs = [form_at(c, sp + a, o[j], 'CS1.ops') for j, a in enumerate([0x4c0, 0x508, 0x538])]
    base(c, bK + b0 + b1 + bF + ob + sum(cs, []))


def cut_cs2(c):
    sp = c.t['sp']
    alc(c)
    reg(c, 18, 16 if 'reg' in MUTN else 8, 'CS2.x18')
    reg(c, 23, sp + 0x520, 'CS2.x23')
    bK = kept(c, 'CS2')
    bT = fin3(c, 'CS2', mut('CS2'))
    base(c, bK + bT)


def cut_cd0(k):
    def p(c):
        sp = c.t['sp']
        chk('CD0.k', k in (1, 3, 5))
        alc(c)
        reg(c, 24, sp + 0x478, 'CD0.x24')
        if k == 1:
            reg(c, 25, sp + 0x150, 'CD0.k1')
            reg(c, 26, sp + 0x138, 'CD0.k1')
        if k == 3:
            reg(c, 22, sp + 0x520, 'CD0.k3')
        bK = kept(c, 'CD0')
        bT = fin3(c, 'CD0')
        bA = form_at(c, sp + 0x460, form_sum(D_S0[:k - 1 if mut('CD0') else k]), 'CD0.acc')
        ebs = [form_at(c, sp + D_POS0[j], D_S0[j], 'CD0.rest') for j in range(k, 5)]
        chk('CD0.len', len(ebs) == 5 - k)
        base(c, bK + bT + bA + sum(ebs, []))
    return p


class RegHdr:
    """A memory whose words at `HB` are a `Vec` header held in registers (`FormRegH`)."""
    HB = 1 << 63

    def __init__(self, c, cap, ptr, ln):
        self.c, self.h = c, {self.HB: cap, self.HB + 8: ptr, self.HB + 16: ln}

    def peek(self, a):
        return self.h[a] if a in self.h else self.c.peek(a)


def form_reg(c, cap, ptr, ln, want, name):
    """`FormRegH`: the `Form` whose header is `(cap, ptr, len)`."""
    f, bs = read_form(RegHdr(c, cap, ptr, ln), RegHdr.HB)
    chk(name, f == want, 'header %x %x %x' % (cap, ptr, ln))
    return bs


def cut_cd1(c):
    sp, x = c.t['sp'], c.x
    alc(c)
    reg(c, 24, sp + 0x478, 'CD1.x24')
    reg(c, 25, sp + 0x490, 'CD1.x25')
    bK = kept(c, 'CD1')
    bT = fin3(c, 'CD1')
    b0 = form_reg(c, x[27], x[20], x[22], D_STORE[0], 'CD1.store0')
    bA = form_at(c, sp + 0x538, form_sum(D_S1[:2 if mut('CD1') else 1]), 'CD1.acc')
    e1 = form_at(c, sp + 0x478, D_S1[1], 'CD1.rest')
    e2 = form_at(c, sp + 0x490, D_S1[2], 'CD1.rest')
    base(c, bK + bT + b0 + bA + e1 + e2)


def store_at(c, name):
    sp, x = c.t['sp'], c.x
    bs = form_at(c, sp + 0x4c0, D_STORE[0], name + '.store') + form_at(c, sp + 0x4d8, D_STORE[1], name + '.store')
    for r, o in [(27, 0x4c0), (20, 0x4c8), (22, 0x4d0), (25, 0x4d8), (18, 0x4e0), (26, 0x4e8)]:
        reg(c, r, c.peek(sp + o), name + '.store.regs')
    return bs


def cut_cd2(a, f, g):
    """`CD2 a f` (`g`: the `model` mutation's flushes)."""
    def p(c):
        sp = c.t['sp']
        alc(c)
        bK = kept(c, 'CD2')
        bT = fin3(c, 'CD2')
        bS = store_at(c, 'CD2')
        bF = flushes_at(c, sp + a, g if mut('CD2') else f, 'CD2.flushes')
        base(c, bK + bT + bS + bF)
    return p


def deref_done(c, name):
    alc(c)
    bK = kept(c, name)
    bT = fin3(c, name)
    b3 = tab_at(c, c.t['sp'] + 0x538, c.x[18], 4 if mut(name) and name == 'CD5' else 3, name + '.deref')
    return bK + bT + b3


def cut_cd5(c):
    bs = deref_done(c, 'CD5')
    empty_flushes(c, c.t['sp'] + 0x120, 'CD5.default')
    base(c, bs)


def cut_cj1(c):
    sp = c.t['sp']
    bs = deref_done(c, 'CJ1')
    empty_flushes(c, sp + 0x120, 'CJ1.default')
    bn = form_at(c, sp + 0x568, J_ADD2 if mut('CJ1') else J_ADD1, 'CJ1.npc')
    base(c, bs + bn)


def cut_cj2(c):
    sp = c.t['sp']
    bs = deref_done(c, 'CJ2')
    empty_flushes(c, sp + 0x120, 'CJ2.default')
    bn = form_at(c, sp + 0x568, J_NFP if mut('CJ2') else J_NPC, 'CJ2.npc')
    bf = form_at(c, sp + 0x580, J_ADD2, 'CJ2.nfp')
    base(c, bs + bn + bf)


def cut_cj3(c):
    sp, x = c.t['sp'], c.x
    bs = deref_done(c, 'CJ3')
    bF = flushes_at(c, sp + 0x120, J_F2 if mut('CJ3') else J_F0, 'CJ3.flushes')
    ob = op_buf(c, x[22], 'CJ3')
    cs = [form_at(c, sp + a, J_OPS[j], 'CJ3.ops') for j, a in enumerate([0xf0, 0x4c0, 0x508])]
    base(c, bs + bF + ob + sum(cs, []))


def cut_cj4(c):
    sp = c.t['sp']
    bs = deref_done(c, 'CJ4')
    ops(c, 'CJ4')
    bF = flushes_at(c, sp + 0x120, J_F0 if mut('CJ4') else J_F2, 'CJ4.flushes')
    base(c, bs + bF)


def cut_cj5(c):
    sp, x = c.t['sp'], c.x
    ops(c, 'CJ5')
    reg(c, 24, 3, 'CJ5.x24')
    bK = kept(c, 'CJ5')
    bT = fin3(c, 'CJ5')
    b3 = tab_at(c, sp + 0x538, x[18], 3, 'CJ5.deref')
    b4 = tab_at(c, sp + 0x460, x[8], 3 if mut('CJ5') else 4, 'CJ5.jump')
    base(c, bK + bT + b3 + b4)


def read_table(e, a):
    """`TableAtH`: ((opcode, padding, flushes), blocks: the padding's, then the flushes')."""
    pad, b1 = read_vec(e, a, 16, lambda e, p: ((e.peek(p), e.peek(p + 8)), []))
    fl, b2 = read_flushes(e, a + 24)
    return (e.peek(a + 72), pad, fl), b1 + b2


def cut_cr(c):
    t, x = c.t, c.x
    R0 = t['R0']
    chk('CR.sp', x[2] == t['top'])
    for r in [1, 8, 9] + list(range(18, 28)):
        chk('CR.regs', x[r] == R0[r], 'x%d' % r)
    ts, bs = read_vec(c, R0[10], 80, read_table)
    want = [(op, pad, (list(fl[0]), list(fl[1]))) for op, pad, fl in TABLES]
    if mut('CR'):
        want = [want[1], want[0]] + want[2:]
    chk('CR.tables', ts == want, '%d tables' % len(ts))
    heap_at(c, bs, t['spent'])
    f = frame_ok(c, (R0[10], R0[10] + 24))
    chk('CR.frame', f is None, f or '')

CUTDEFS = [('entry', 0, cut_entry), ('C60', 60, cut_c60), ('C152', 152, cut_c152), ('C203', 203, cut_c203),
           ('HS', 340, cut_hs), ('HC', 369, cut_hc), ('HD', 366, cut_hd), ('CV', 410, cut_cv), ('CA0', 955, cut_ca0),
           ('CC0', 1036, cut_cc0),
           ('CC1', 574, cut_cc1), ('CC1', 859, cut_cc1), ('CM0', 681, cut_cm0), ('CM1', 738, cut_cm1),
           ('CM2', 806, cut_cm2), ('HV', 1093, cut_hv), ('CX', 1166, cut_cx), ('CP', 1292, cut_cp),
           ('CF', 1386, cut_cf), ('CS1', 1430, cut_cs1), ('CS2', 1564, cut_cs2), ('CD0', 1647, cut_cd0(1)),
           ('CD0', 1756, cut_cd0(3)), ('CD0', 1864, cut_cd0(5)), ('CD1', 1937, cut_cd1),
           ('CD2', 2076, cut_cd2(0x538, D_F0, D_F1)), ('CD2', 2148, cut_cd2(0x538, D_F1, D_F0)),
           ('CD2', 2200, cut_cd2(0xf0, FLUSHES_DEREF, FLUSHES_SET)), ('CD5', 2303, cut_cd5), ('CJ1', 2357, cut_cj1),
           ('CJ2', 2458, cut_cj2), ('CJ3', 2538, cut_cj3), ('CJ4', 2627, cut_cj4), ('CJ5', 2686, cut_cj5),
           ('CR', 2820, cut_cr)]
LAST = CUTDEFS[-1]


def run_one(label, words, elf):
    c = TCap(elf)
    c.load_input(words)
    c.done_last = False
    orig = c.hooks[lab(LAST[1])]

    def stop(e):
        orig(e)
        if c.done_last:
            raise Done()
    c.hooks[lab(LAST[1])] = stop
    t0 = time.time()
    try:
        c.run(c.start, 0x7ffffff0, 3_000_000_000)
        outcome = 'returned'
    except Done:
        outcome = 'stopped after ' + LAST[0]
    except emu.Halt:
        outcome = 'halt %d' % c.x[10]
    except emu.Fault as e:
        outcome = 'fault: %s' % e
    visits = (c.t or {}).get('HC', [])
    return dict(label=label, outcome=outcome, wall=time.time() - t0, cutres=c.cutres, cutfail=c.cutfail,
                errs=c.errs, hs=(c.t or {}).get('hs', []), hc=len(visits), hd=len((c.t or {}).get('HD', [])),
                cov=dict(COV), fails=dict(FAILS))


def main():
    elf = os.path.join(ROOT, 'out/genF.elf')
    out = lambda s: print(s, flush=True)
    out('cut_tables.py %s' % ' '.join(sys.argv[1:]))
    out('mutation: %s' % MUTN)
    tot = collections.Counter()
    cov = collections.Counter()
    fails = unreached = 0
    t0 = time.time()
    for p in sys.argv[3:]:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        COV.clear()
        FAILS.clear()
        r = run_one(label, words, elf)
        out('run %s: %s, %.0fs; sides %s, HC %d, HD %d' % (label, r['outcome'], r['wall'], r['hs'], r['hc'], r['hd']))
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
        if not any(name == 'tables-entry@0' for name, _ in r['cutres']):
            if r['outcome'].startswith('halt'):
                out('  never reached tables (%s before its entry)' % r['outcome'])
                unreached += 1
            else:
                out('  ERROR the run neither reached tables nor halted')
                fails += 1
        elif r['outcome'] != 'stopped after ' + LAST[0]:
            out('  ERROR the run did not reach ' + LAST[0])
            fails += 1
        cov.update(r['cov'])
    out('conjuncts evaluated: ' + ', '.join('%s %d' % kv for kv in sorted(cov.items())))
    out('summary: %d runs (%d never reach tables), %s, %d failures, %.0fs' % (
        len(sys.argv) - 3, unreached, ', '.join('%s %s %d' % (n[7:], 'held' if ok else 'FAILED', k)
                                     for (n, ok), k in sorted(tot.items())), fails, time.time() - t0))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
