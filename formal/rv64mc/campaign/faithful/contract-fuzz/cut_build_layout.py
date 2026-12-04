# The cut predicates of `verifier::layout::build_layout` (`Rv64mcFaithful/ProofF/Layout/BuildLayout/Cut.lean`) checked
# at their program counters (`WFcommon.md` 5): runs the faithful image from `_start` on whole guest inputs under
# `capture.Cap` (its shadow `llff.py` heap), and at each label of `Verifier.Layout.BuildLayout` checks the Python
# transcription of its cut, conjunct by conjunct (each `chk` names the Lean conjunct it checks):
#
#   the entry (label 0: `Fx`'s dynamic facts, `BuildLayoutPre`, `HeapPre`), the guards' `CEg` (163), the heights'
#   `HH` (127) and `CH` (181), the tables' loop `OT` (235), push's `UF` (288), `UC` (334), `UT` (373), pull's `LF`
#   (442), `LC` (489), `LT` (528), the count blocks' `CC` (606), `CX` (750), the kappas' `KT` (794), `KD` (1003), the
#   filter's `FP` (929) and `FS` (944), `BI` (961), `BK` (983), `SO` (993), the offsets' `OF` (1059), `FR` (1076),
#   the placements' `PL` (1333), `CW` (1376) and the return `CR` (166).
#
# **The path.** Each cut is visited at the indices the composition (`Parts.lean`'s `total_of_parts`) gives it: from the
# cut just checked, the next one is the goal's successor at the Model's counts (`nxt`), and the label the run reaches
# must be that cut's (conjunct `path`). Each cut's `D` is the composition's: the sum of the charges (`charge`, a
# transcription of `Parts.lean`'s `cE0` .. `cPL`) of the parts on the path before it; conjunct `charge` checks that the
# run allocates at most the part's charge between two cuts (every block's `alignSize`, frees not credited), and
# `HeapAt.stop`, `HeapAt.hi` check the blocks and the allocator's top against that `D`.
#
# MODE `capture` runs the inputs as they are. MODE `shape` perturbs each call at its entry, before the entry's facts are
# recorded (as `fuzz_build_layout.py`'s modes `ok` and `err`, untracked stores): `log_memory`, the rows and the
# bytecode's length drawn so that the guards pass (70%) or fail, random words in the caller-saved registers that are
# not arguments, over the stack the call may use and over the result's slot. MODE `stop` is `shape` with the guards
# passing and the heap's last hole cut down at the entry (a block in use before it) so that an allocation fails: on
# 70% of the runs at a part with a positive charge, `X` drawn between that part's `D` and its next cut's (a probe pass
# of the same run, the hole left large, records the path), else uniform up to the call's peak. A run that halts inside
# `build_layout` must have `a0 = 2` and no `Room` for the next cut's `D` above `τ` (`Parts.lean`'s `Stops`); the halts
# are counted by part. The run stops after the first `CR`. Inputs that halt before `build_layout` never reach it:
# counted apart, not as failures.
#
# MODE `err` is `shape` with the guards failing on every run, at one guard drawn per run, the others passing so that
# the code leaves at that guard: `log_bytecode`'s `log2_strict` (`len` not a power of two: label 34, code `1`), the
# `log_memory` bound (33), a row above `2^30` (47) or `log_bytecode` outside `[4, 34]` (53, code `0xf` with the other
# two). The run line names the guard (`guard N`) and the summary counts the exits by guard and code.
#
# MODE `aim` (MUT `sites:N,...`, labels of `build_layout`'s calls): `stop`'s perturbation, a probe recording every
# allocation by the label of the call that serves it, then for each site its first allocation above the high-water
# mark made to fail by the heap's last hole (`aim_input`); the run must halt at that site with `Stops` and every cut
# before it holding. A site whose blocks all land below the mark is reported as not aimable on that input.
#
# The Model's values are Python ports of `Rv64mc.Model.Layout` (`hts`, `busBlocksRust`, `columnKappasRust`,
# `stackOffsetsRust`, `stackRust`, `placementRust`) and of the cut module's prefixes (`blk`, `kap`, `bks`, `ofs`, `pls`,
# `vcap`, `capAfter`, `pcap`); `tablesRust` is `cut_tables.py`'s port (its Model section, executed here); the constants
# (`tableWidthsRust`, `countColumnsRust`, `stackedBlocksRust 158`, `qkeccakSlotRust`, `isOutputLaneRust`) are the
# Lean's `#eval`. `CR` compares the layout in the slot with the port's `buildLayoutRust` (the Model against the Rust is
# `fuzz_build_layout.py`'s Model route).
#
# `MUT` (the third argument) is a deliberate mutation, each of which must fail: `heap` (`HeapAt` with the last block of
# `B` left out), `model` (each cut's Model value replaced by another, `mv`), `frame` (`Base.frame`'s and `CR.frame`'s
# `StepW` without the function's own frame), `saved` (`Saved` with the slots of `ra` and `s0` swapped), `sret` (`Km`'s
# `sret` at `sp + 0x10`), `cap` (every capacity pin one higher: `Vecs`, the kappas', the index list's, the
# placements'), `charge` (each part's charge lowered by 16), `regs` (each cut's register conjuncts shifted by 8),
# `errword` (`errVariants` lowered to 1, below both guard codes: `CEg.x11` and `CR.Err.word`), `base` (`KT`'s
# `TABLE_WIDTHS` base 8 higher, `CC`'s `COUNT_COLUMNS` entry the next opcode's). `model`, `cap`, `regs` and `errword`
# record each failing conjunct and let the cut go on, so the log's `conjuncts failed` line names every one. Standard
# library only.
#
#   python3 -I cut_build_layout.py MODE SEED MUT|- WORDS...
import sys, os, re, time, struct, collections, random, bisect
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, capture, bcmodel
from llff import align_size
from contracts.common import BOT, TOP, ALLOC, STACKLIM, STACKTOP
from contracts.layout import read_form, read_term, read_vec, Bad, buf, bufcost
from contracts import build_layout as blc

ROOT = capture.ROOT
MOD = 'Verifier.Layout.BuildLayout'
BASE = 0x80025518
NEED = capture.needs()[MOD]
M64 = (1 << 64) - 1
FRAME = 0x240
HL = ALLOC + 8
MODE, SEED, MUTN = sys.argv[1], int(sys.argv[2]), sys.argv[3]
assert MODE in ('capture', 'shape', 'err', 'stop', 'aim'), MODE
AIM_SITES = [int(v) for v in MUTN[6:].split(',')] if MODE == 'aim' and MUTN.startswith('sites:') else None
assert ALLOC == 0xa0002008


def lab(n):
    return BASE + 4 * n


def mut(k):
    return k == MUTN


# ---- `tablesRust`: `cut_tables.py`'s Model section, executed with its arguments given ----
def load_tables():
    src = open(os.path.join(HERE, 'cut_tables.py')).read()
    src = src[:src.index('# ---- the cuts after `KECCAK`')]
    src = src.replace('SEED, MUTN = int(sys.argv[1]), sys.argv[2]', 'SEED, MUTN = 0, "-"')
    ns = {'__file__': os.path.join(HERE, 'cut_tables.py'), '__name__': 'cut_tables_model'}
    exec(compile(src, 'cut_tables.py', 'exec'), ns)
    return ns


_T = load_tables()
COL = _T['col']
TABLES = [(op, list(pad), ([tuple(f) for f in fl[0]], [tuple(f) for f in fl[1]])) for op, pad, fl in _T['TABLES']]

# ---- the constants (the Lean's `#eval`) ----
WIDTHS = [13, 13, 7, 14, 14, 92]
COUNTS = [[9, 10, 11, 12], [9, 10, 11, 12], [5, 6], [10, 11, 12, 13], [8, 9, 10, 11], list(range(65, 92))]
FLOORS = [0, 0, 0, 0, 0, 9]
SB = list(range(66)) + [80] + list(range(131, 158))
QK = dict([(66 + i, 50 + i) for i in range(14)] + [(81 + i, i) for i in range(25)])
OUTL = set(range(106, 131))
NBK = len(SB)
assert [op for op, _, _ in TABLES] == list(range(6))
assert [len(fl[0]) for _, _, fl in TABLES] == [5, 5, 3, 5, 5, 28]


def own(c):
    return c not in QK and c not in OUTL


assert [c for c in range(158) if own(c)] == SB


# ---- the Model (`Rv64mc.Model.Layout`, `Rv64mc.Model.Multilinear`) ----
def log2ceil(v):
    return (v - 1).bit_length() if v else 0


def log2strict(n):
    return (n & -n).bit_length() - 1 if n and not n & (n - 1) else None


def guards(n, lm, rows):
    L = log2strict(n)
    return L is not None and 1 <= lm <= 30 and all(r <= 1 << 30 for r in rows) and 4 <= L <= 34


def guard_label(n, lm, rows):
    """The label of the first guard the code fails, in its order (`None` where all pass)."""
    if log2strict(n) is None:
        return 34
    if not 1 <= lm <= 30:
        return 33
    if any(r > 1 << 30 for r in rows):
        return 47
    return None if 4 <= log2strict(n) <= 34 else 53


def lgb(n):
    L = log2strict(n)
    return max((L or 0) - 4, 0)


def hts(rows):
    return [max(log2ceil(r), f) for r, f in zip(rows, FLOORS)]


def fls(sd, t):
    return TABLES[t][2][1 if sd else 0]


def bb(rows, t, c):
    return (hts(rows)[t], rows[t], TABLES[t][0], tuple(c))


def blk(rows, t):
    u, l, n = [], [], []
    for i in range(t):
        u += [bb(rows, i, c) for c in fls(False, i)]
        l += [bb(rows, i, c) for c in fls(True, i)]
        n += [bb(rows, i, (COL(k, 0),)) for k in COUNTS[i]]
    return u, l, n


def kap(lm, lb, rows, t):
    h = hts(rows)
    ks = [lm, lm, lm, lb, h[5] + 6]
    for i in range(t):
        ks += [h[TABLES[i][0]]] * WIDTHS[i]
    return ks


def bks(K):
    return [K[c] for c in SB]


def stack_offsets(sizes):
    offs, tot = [0] * len(sizes), 0
    for s in range(max(sizes, default=0), -1, -1):
        for i, z in enumerate(sizes):
            if z == s:
                offs[i] = tot
                tot = (tot + (1 << (s % 64))) & M64
    return offs, log2ceil(tot)


def ofs(K, i):
    o = [None] * len(K)
    for c, v in list(zip(SB, stack_offsets(bks(K))[0]))[:i]:
        o[c] = v
    return o


def stack(K):
    return ofs(K, NBK), max(16, stack_offsets(bks(K))[1])


def placement(offsets, k, c):
    """`placementRust offsets (k, c)`: `'err'` for the outer `none`."""
    if c in QK:
        o = offsets[4]
        return 'err' if o is None else (k, (o + (QK[c] << (k % 64))) & M64)
    if c in OUTL:
        return None
    o = offsets[c]
    return 'err' if o is None else (k, o)


def pls(K, c):
    offsets = stack(K)[0]
    ps = [placement(offsets, k, i) for i, k in enumerate(K[:c])]
    return None if 'err' in ps else ps


def rsv_cap(c, l, n):
    return c if n <= max(c - l, 0) else max(2 * c, l + n, 4)


def cap_after(c, l, ns):
    for n in ns:
        c, l = rsv_cap(c, l, n), l + n
    return c


VF = {'push': lambda t: len(fls(False, t)), 'pull': lambda t: len(fls(True, t)), 'count': lambda t: len(COUNTS[t])}


def vcap(f, t):
    return cap_after(0, 0, [VF[f](i) for i in range(t)])


def pcap(l, fuel=16):
    if fuel == 0:
        return 4
    return 4 if l <= 4 else 2 * pcap((l + 1) // 2, fuel - 1)


def nsb(c):
    return len([b for b in SB if b < c])


def layout_model(n, lm, rows):
    if not guards(n, lm, rows):
        return None
    lb, h = lgb(n), hts(rows)
    K = kap(lm, lb, rows, 6)
    ps = pls(K, 158)
    if ps is None:
        return None
    u, l, cn = blk(rows, 6)
    return dict(words=(lm, lb, stack(K)[1], h[5], 12), tables=TABLES, push=u, pull=l, count=cn, pls=ps, heights=h)


# ---- the charges (`Parts.lean`), in program order ----
TABLES_P, BUILD_P = 1 << 18, 1 << 22


def rsvc(sz, c, l, n):
    return 0 if n <= max(c - l, 0) else align_size(sz * max(2 * c, l + n, 4))


def nfl(sd, t):
    return len(fls(sd, t))


def nfm(sd, t, j):
    return len(fls(sd, t)[j])


def ntm(sd, t, j, k):
    return len(fls(sd, t)[j][k])


def lens(f, t):
    return sum(VF[f](i) for i in range(t))


C_E0 = align_size(48)
C_CC = align_size(8) + align_size(40) + align_size(24) + align_size(40) + align_size(8)
C_KS, C_KD, C_FR = align_size(40), align_size(32), align_size(96)
C_BI = bufcost(8, NBK)
C_SO = bufcost(8, NBK) + align_size(16 * 158)


def c_ix(c):
    L = nsb(c)
    return align_size(8 * max(2 * pcap(L), L + 1, 4)) if own(c) and L == pcap(L) else 0


def c_pl(c):
    return align_size(24 * max(2 * pcap(c), c + 1, 4)) if c == pcap(c) else 0


def c_b(sd, t, j):
    if j + 1 != nfl(sd, t):
        return 0
    if sd:
        return rsvc(48, vcap('count', t), lens('count', t), len(COUNTS[t]))
    return rsvc(48, vcap('pull', t), lens('pull', t), nfl(True, t))


def charge(src, dst, guard_ok):
    """The charge of the part from cut `src` to cut `dst` (`(name, indices)`)."""
    n, ix = src
    if n == 'E0':
        return C_E0 if guard_ok else 0
    if n == 'CH':
        return TABLES_P
    if n == 'OT':
        t, = ix
        return rsvc(48, vcap('push', t), lens('push', t), nfl(False, t))
    if n in ('UF', 'LF'):
        t, j = ix
        return bufcost(24, nfm(n == 'LF', t, j))
    if n in ('UC', 'LC', 'UT', 'LT'):
        sd = n in ('LC', 'LT')
        t, j, k = ix[:3]
        c = bufcost(40, ntm(sd, t, j, k)) if n in ('UC', 'LC') else bufcost(8, len(fls(sd, t)[j][k][ix[3]][0]))
        return c + (c_b(sd, t, j) if dst[0] in ('UF', 'LF', 'CC') else 0)
    if n == 'CC':
        return C_CC
    if n == 'CX':
        return C_KS
    if n == 'KT':
        t, = ix
        return align_size(8 * WIDTHS[t]) + rsvc(8, cap_after(5, 5, WIDTHS[:t]), 5 + sum(WIDTHS[:t]), WIDTHS[t])
    if n == 'KD':
        return C_KD
    if n == 'FP':
        c, = ix
        return c_ix(c) if c < 66 else 0
    if n == 'FS':
        return c_ix(ix[0])
    if n == 'BI':
        return C_BI
    if n == 'SO':
        return C_SO
    if n == 'FR':
        return C_FR
    if n == 'PL':
        return c_pl(ix[0])
    return 0


def nxt(cur, guard_ok):
    """The goal's successor of the cut `cur` at the Model's counts."""
    n, ix = cur
    if n == 'E0':
        return ('HH', (0,)) if guard_ok else ('CEg', ())
    if n in ('CEg', 'CW'):
        return ('CR', ())
    if n == 'HH':
        return ('HH', (ix[0] + 1,)) if ix[0] + 1 < 6 else ('CH', ())
    if n == 'CH':
        return ('OT', (0,))
    if n == 'OT':
        return ('UF', (ix[0], 0))
    if n in ('UF', 'LF'):
        return ('UC' if n == 'UF' else 'LC', ix + (0,))
    if n in ('UC', 'LC', 'UT', 'LT'):
        sd = n in ('LC', 'LT')
        t, j, k = ix[:3]
        T, C = ('LT', 'LC') if sd else ('UT', 'UC')
        if n == C and ntm(sd, t, j, k):
            return (T, (t, j, k, 0))
        if n == T and ix[3] + 1 < ntm(sd, t, j, k):
            return (T, (t, j, k, ix[3] + 1))
        if k + 1 < nfm(sd, t, j):
            return (C, (t, j, k + 1))
        if j + 1 < nfl(sd, t):
            return ('LF' if sd else 'UF', (t, j + 1))
        return ('CC', (t, 0)) if sd else ('LF', (t, 0))
    if n == 'CC':
        t, c = ix
        if c + 1 < len(COUNTS[t]):
            return ('CC', (t, c + 1))
        return ('OT', (t + 1,)) if t + 1 < 6 else ('CX', ())
    if n == 'CX':
        return ('KT', (0,))
    if n == 'KT':
        return ('KT', (ix[0] + 1,)) if ix[0] + 1 < 6 else ('KD', ())
    if n == 'KD':
        return ('FP', (1,))
    if n == 'FP':
        c, = ix
        return ('FP', (c + 1,)) if c < 66 else ('FS', (c,)) if c < 158 else ('BI', ())
    if n == 'FS':
        c, = ix
        if own(c):
            return ('FP', (c + 1,))
        return ('FS', (c + 1,)) if c + 1 < 158 else ('BI', ())
    if n == 'BI':
        return ('BK', (0,))
    if n == 'BK':
        return ('BK', (ix[0] + 1,)) if ix[0] + 1 < NBK else ('SO', ())
    if n == 'SO':
        return ('OF', (0,))
    if n == 'OF':
        return ('OF', (ix[0] + 1,)) if ix[0] + 1 < NBK else ('FR', ())
    if n == 'FR':
        return ('PL', (1,))
    if n == 'PL':
        return ('PL', (ix[0] + 1,)) if ix[0] + 1 < 158 else ('CW', ())
    raise ValueError(n)


LABEL = {'CEg': 163, 'CR': 166, 'HH': 127, 'CH': 181, 'OT': 235, 'UF': 288, 'UC': 334, 'UT': 373, 'LF': 442,
         'LC': 489, 'LT': 528, 'CC': 606, 'CX': 750, 'KT': 794, 'KD': 1003, 'FP': 929, 'FS': 944, 'BI': 961,
         'BK': 983, 'SO': 993, 'OF': 1059, 'FR': 1076, 'PL': 1333, 'CW': 1376}


# ---- the static data (`Fx.dDB` .. `Fx.dC5`) from the image's link and the template ----
def data_refs():
    link = open(os.path.join(ROOT, 'Rv64mc/GenF/Link/Verifier/Layout.lean')).read()
    tm = open(os.path.join(ROOT, 'Rv64mc/GenF/Tmpl/Verifier/Layout/BuildLayout.lean')).read()
    blk_ = link[:link.index('kernel_eq head : (liftProg fns)[Idx.Verifier.Layout.BuildLayout]')]

    def addr(n):
        m = list(re.finditer(r'  %s := ⟨0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64, 0x([0-9a-f]+)#64⟩' % n, blk_))[-1]
        hi, lo, ad = (int(m.group(k), 16) for k in (1, 2, 3))
        return (hi + lo) & M64, ad
    out = []
    for n in ['d_c8_14ca7de5', 'd_c69_18e75470', 'd_c96_da3654e1', 'd_c48_a47cc263', 'd_c32_26fb1651',
              'd_c16_493630ab', 'd_c32_20f51232', 'd_c32_f1efd351', 'd_c216_55964384']:
        w = re.search(r'def %s_words(?: \(L : Link\))? : List Word := \[([^\]]*)\]' % n, tm).group(1)
        ws = []
        for x in w.split(','):
            x = x.strip()
            m = re.fullmatch(r'L\.(\w+)\.hi \+ L\.\1\.lo', x)
            ws.append(addr(m.group(1))[0] if m else int(x.split('#')[0], 16))
        a, ad = addr(n)
        out.append((n, a, ad, ws))
    return out


DATA = data_refs()
# `KT`'s and `CC`'s pinned bases: the image's `TABLE_WIDTHS` and `COUNT_COLUMNS`.
WA, CCA = 0xa0001258, 0xa00010c0
assert {n: a for n, a, _, _ in DATA}['d_c48_a47cc263'] == WA and {n: a for n, a, _, _ in DATA}['d_c96_da3654e1'] == CCA


def in_data(a, w):
    """`(a, w) ∈ env.data`, over the static data `Fx` names (`DATA`)."""
    return any(a0 <= a < a0 + 8 * len(ws) and (a - a0) % 8 == 0 and ws[(a - a0) // 8] == w for _, a0, _, ws in DATA)
COV = collections.Counter()
FAILS = collections.Counter()
SOFT = []
GUARDS = collections.Counter()   # mode `err`: (guard label, `a1` at `CEg`) over every run
ERRV = 1 if MUTN == 'errword' else blc.ERR_VARIANTS
DEEP = 16     # the deep conjuncts (`Tl`, the vectors' blocks, `FrameW`) at the first visit of each cut and table, then
              # every DEEP-th; the others at every visit


class Fail(Exception):
    pass


class Done(Exception):
    pass


def chk(name, ok, msg='', soft=False):
    COV[name] += 1
    if not ok:
        FAILS[name] += 1
        if soft:
            SOFT.append('%s %s' % (name, msg))
            return
        raise Fail('%s %s' % (name, msg))


def mv(xs):
    """Mutation `model`: a Model value replaced by another (the last element changed, or one added)."""
    if not mut('model'):
        return xs
    if isinstance(xs, int):
        return xs + 1
    xs = list(xs)
    if not xs:
        return [0]
    v = xs[-1]
    if isinstance(v, int):
        xs[-1] = v + 1
    elif v is None:
        xs[-1] = (0, 0)
    elif isinstance(v, tuple) and len(v) == 4 and isinstance(v[0], int):
        xs[-1] = (v[0] + 1,) + v[1:]
    elif isinstance(v, tuple) and len(v) == 2 and isinstance(v[0], int):
        xs[-1] = (v[0] + 1, v[1])
    else:
        xs[-1] = tuple(v)[:-1] if len(v) else (((), (1, 0)),)
    return xs


def capv(v):
    return v + 1 if mut('cap') else v


class BCap(capture.Cap):
    def __init__(self, elf):
        names = []
        for nm, n in [('entry', 0)] + sorted(set((k, v) for k, v in LABEL.items())):
            name = 'bl-%s@%d' % (nm, n)
            capture.CUTS[name] = (MOD, lab(n), self.wrap(nm))
            names.append(name)
        super().__init__(elf, capture.funcs(), [], False, names)
        self.t = None
        self.events = self.aim_X = self.fail_site = self.stopkey = None
        self.calls = []

    def wrap(self, nm):
        def p(cap):
            del SOFT[:]
            try:
                if nm == 'entry':
                    cut_entry(cap)
                else:
                    at_label(cap, nm)
                return '; '.join(SOFT) or None
            except Fail as e:
                return '; '.join(SOFT + [str(e)])
            except Bad as e:
                FAILS['read'] += 1
                return 'read: %s' % e
        return p

    def site(self, f):
        """The label of `build_layout`'s call that the allocation `f` (returning) serves: its return address's label,
        less one, in the frame `build_layout` called."""
        st = self.stack + [f] if not self.stack or self.stack[-1] is not f else self.stack
        for k in range(len(st) - 1, -1, -1):
            if self.mods[st[k].fi] == MOD:
                return (st[k + 1].ra - BASE) // 4 - 1 if k + 1 < len(st) else None
        return None

    def on_alloc(self, f):
        n0 = len(self.live)
        if self.t is not None and self.inside and not self.done:
            res = f.aux[0]
            if self.peek(res + 8) == 0:
                self.fail_site = self.site(f)
            elif self.events is not None:
                ptr, sz = self.peek(res), self.peek(res + 16)
                self.events.append((self.site(f), ptr + sz - self.t['tau'], sz))
        super().on_alloc(f)
        if self.t is not None and len(self.live) > n0:
            self.t['spent'] += self.live[self.order[self.seq - 1]][0]
            self.t['hpk'] = max(self.t['hpk'], self.hi - self.t['tau'])


# ---- the `shape` and `stop` perturbations (`cut_flushes_arith.py`'s heap carving, copied) ----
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


def pick_row(r):
    return r.choice([0, 1, 2, 1 << 30, (1 << 30) - 1, r.randrange(1 << 30), r.randrange(1 << 16), r.randrange(64)])


def perturb(c, r, ok):
    """`log_memory`, the rows and the bytecode's length (guards passing where `ok`), the caller-saved registers that
    are not arguments, the stack the call may use, the result's slot."""
    x = c.x
    rows = [c.peek(x[13] + 8 * k) for k in range(x[14])]
    if ok:
        lm = r.choice([1, 30, r.randrange(1, 31)])
        rows = [pick_row(r) for _ in rows]
        n = 1 << r.choice([4, 34, r.randrange(4, 35)])
    elif MODE == 'err':
        lm, n = x[12], c.peek(x[11] + 24)
        which = r.choice(['pow', 'lm', 'rows', 'lb'])
        if which == 'pow':
            n = r.choice([0, 3, 6, (1 << 64) - 1, r.randrange(1 << 40) | 3, (1 << r.randrange(5, 34)) + (1 << 2)])
        elif which == 'lm':
            lm = r.choice([0, 31, (1 << 64) - 1, r.randrange(31, 1 << 64)])
        elif which == 'rows':
            rows[r.randrange(len(rows))] = r.choice([(1 << 30) + 1, (1 << 64) - 1, r.randrange((1 << 30) + 1, 1 << 64)])
        else:
            n = 1 << r.choice([0, 1, 2, 3, 35, 63, r.randrange(35, 64)])
    else:
        lm, n = x[12], c.peek(x[11] + 24)
        which = r.choice(['lm', 'rows', 'len'])
        if which == 'lm':
            lm = r.choice([0, 31, (1 << 64) - 1, r.randrange(31, 1 << 64)])
        elif which == 'rows' and rows:
            rows[r.randrange(len(rows))] = r.choice([(1 << 30) + 1, (1 << 64) - 1, r.randrange((1 << 30) + 1, 1 << 64)])
        else:
            n = r.choice([0, 3, 1 << 3, 1 << 35, 1 << 63, r.randrange(1 << 40) | 3])
    x[12] = lm
    for k, v in enumerate(rows):
        c.store(x[13] + 8 * k, 8, v, track=False)
    c.store(x[11] + 24, 8, n, track=False)
    for k in [5, 6, 7, 15, 16, 17, 28, 29, 30, 31]:
        x[k] = r.getrandbits(64)
    for a in range((x[2] - NEED) & ~7, x[2], 8):
        c.store(a, 8, r.getrandbits(64), track=False)
    for k in range(0, blc.LAYOUT, 8):
        c.store(x[10] + k, 8, r.getrandbits(64), track=False)
    return 'lm %d rows %s len %x' % (lm, rows, n)


def cut_down(c, r):
    """Mode `stop`: the heap's last hole cut down to `X` bytes above `τ`."""
    h0, hs = c.holes[-1]
    path = c.probe
    note = ''
    if path and r.random() < 0.7:
        cands = [(k, d) for k, (cut, d, ch) in enumerate(path) if ch > 16]
        if cands:
            k, d = r.choice(cands)
            ch = path[k][2]
            X = d + 16 * r.randrange(1, ch // 16)
            note = ' aimed at %s%s (D %d, charge %d)' % (path[k][0][0], path[k][0][1], d, ch)
        else:
            X = 16 * r.randrange(1, 1 << 14)
    else:
        X = 16 * r.randrange(1, max(2, (c.probe_peak + 256) // 16))
    if h0 + hs != TOP or hs <= X + 32 or not carve(c, [('use', hs - X)], slack=X):
        return note + ' last hole not cut'
    return note + ' last hole %d' % X


# ---- the common part (`BaseG` over `lay`, `HeapAt`, `Saved`, `Km`, `Fix`, `Hts`) ----
def mem_snapshot(c):
    return {p: bytes(pg) for p, pg in c.pages.items()}


def frame_ok(c, out=None):
    """`FrameW (StepW env live (sp + 0x240))`: every changed word is in the stack below the entry's `sp + 0x240`, in
    the allocator's static, or in the heap outside the entry's blocks in use (or in `out`, `CR`'s slot)."""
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


def heap_at(c, B, D):
    t = c.t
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


SAVES = [(0x238, 1), (0x230, 8), (0x228, 9), (0x220, 18), (0x218, 19), (0x210, 20), (0x208, 21), (0x200, 22),
         (0x1f8, 23), (0x1f0, 24), (0x1e8, 25), (0x1e0, 26), (0x1d8, 27)]


def saved(c, name):
    t = c.t
    saves = SAVES
    if mut('saved'):
        saves = [(0x230 if r == 1 else 0x238 if r == 8 else o, r) for o, r in saves]
    for o, r in saves:
        chk(name + '.Saved', c.peek(t['sp'] + o) == t['R0'][r], 'slot %x' % o)


def sl(c, o):
    return c.peek(c.t['sp'] + o)


def slot(c, o, v, name, soft=False):
    chk(name, sl(c, o) == v & M64, 'sp+%x = %x, want %x' % (o, sl(c, o), v & M64), soft)


def reg(c, r, v, name):
    k = 8 if mut('regs') else 0
    chk(name, c.x[r] == (v + k) & M64, 'x%d = %x, want %x' % (r, c.x[r], (v + k) & M64), mut('regs'))


def base(c, B, name):
    t, x = c.t, c.x
    chk('Base.hsp', x[2] == t['sp'])
    saved(c, 'Base.km')
    R0 = t['R0']
    chk('Base.km.sret', sl(c, 0x10 if mut('sret') else 0x18) == R0[10])
    chk('Base.km.bc', sl(c, 0x10) == R0[11])
    chk('Base.km.hsz', sl(c, 0x8) == 0x30)
    heap_at(c, B, t['D'])
    if t['deep']:
        f = frame_ok(c)
        chk('Base.frame', f is None, f or '')


def fix(c, name):
    t = c.t
    chk('Fix.Guards', guards(t['nbc'], t['R0'][12], t['rows']))
    chk('Fix.rows', len(t['rows']) == 6)
    for o, v in [(0x20, 6), (0x30, lgb(t['nbc'])), (0x38, t['R0'][12]), (0x48, 6), (0x70, t['R0'][13])]:
        slot(c, o, v, 'Fix.slots')


# ---- buffers (`BufW`) and elements ----
ECACHE = {}   # (element address, value) -> its blocks, from a deep visit


def bufw(c, sz, el, ptr, cap, xs, name, soft=False):
    """`BufW sz El M ptr cap xs bs`: the blocks `bs` (the buffer's, then the elements'). Off the deep visits an
    element of a vector of bus blocks already checked at its address is not read again (its blocks are reused)."""
    chk(name + '.len', len(xs) <= cap and cap < 1 << 64 and ptr + sz * cap < 1 << 64,
        'len %d cap %d ptr %x' % (len(xs), cap, ptr))
    bs = buf(cap, ptr, sz)
    lazy = el is bb_el and not c.t['deep']
    for k, v in enumerate(xs):
        a = ptr + sz * k
        if lazy and (a, v) in ECACHE:
            bs += ECACHE[(a, v)]
            continue
        got, b = el(c, a)
        chk(name, got == v, 'element %d at %x: %r, want %r' % (k, a, got, v), soft)
        if el is bb_el and got == v:
            ECACHE[(a, v)] = b
        bs += b
    return bs


def u_el(c, a):
    return c.peek(a), []


def o_el(c, a):
    tag = c.peek(a)
    if tag == 0:
        return None, []
    return (c.peek(a + 8) if tag == 1 else ('tag', tag)), []


def p_el(c, a):
    return blc.read_opt_pl(c, a)


def bb_el(c, a):
    (lr, rw, ow, co), bs = blc.read_bb(c, a)
    return (lr, rw, ow, tuple(co)), bs


def form_el(c, a):
    return read_form(c, a)


def term_el(c, a):
    return read_term(c, a)


SOFTM = mut('model')


def hts_buf(c, k, name):
    t = c.t
    return bufw(c, 8, u_el, sl(c, 0x68), 6, mv(hts(t['rows'])[:k]), name + '.Hts', SOFTM)


def hd(c, B, name):
    """`Hd`: `BaseG` over the heights' blocks and `B`, `Fix`, the heights' buffer full."""
    bh = hts_buf(c, 6, name)
    fix(c, name)
    base(c, bh + B, name)


def tl(c, name):
    t = c.t
    if t['deep'] or 'bT' not in t:
        tabs, bT = read_vec(c, t['sp'] + 0x100, 80, blc.read_table)
        got = [(op, list(pad), ([tuple(f) for f in pu], [tuple(f) for f in pl])) for op, pad, pu, pl in tabs]
        chk(name + '.Tl.tables', got == TABLES)
        t['bT'] = bT
    bT = t['bT']
    for o in (0x28, 0x40, 0x50):
        slot(c, o, 6, name + '.Tl.six')
    slot(c, 0x60, sl(c, 0x108), name + '.Tl.ptr')
    slot(c, 0xf8, ALLOC, name + '.Tl.static')
    return bT


def vecs(c, cu, cl, cc, u, l, n, name):
    slot(c, 0x118, capv(cu), name + '.Vecs.cap', mut('cap'))
    slot(c, 0x58, capv(cu), name + '.Vecs.cap', mut('cap'))
    slot(c, 0x88, sl(c, 0x120), name + '.Vecs.ptr')
    bu = bufw(c, 48, bb_el, sl(c, 0x120), cu, mv(u), name + '.Vecs.push', SOFTM)
    slot(c, 0x130, capv(cl), name + '.Vecs.cap', mut('cap'))
    bl = bufw(c, 48, bb_el, sl(c, 0x138), cl, l, name + '.Vecs.pull')
    slot(c, 0x148, capv(cc), name + '.Vecs.cap', mut('cap'))
    bc = bufw(c, 48, bb_el, sl(c, 0x150), cc, n, name + '.Vecs.count')
    return bu, bl, bc


def tP(c, t):
    return (sl(c, 0x108) + 80 * t) & M64


def flP(c, sd, t, j):
    return (c.peek((tP(c, t) + (0x38 if sd else 0x20)) & M64) + 24 * j) & M64


def fmP(c, h, k):
    return (c.peek(h + 8) + 24 * k) & M64


def tmP(c, f, q):
    return (c.peek(f + 8) + 40 * q) & M64


def tlp(c, t, cu, cl, cc, u, l, n, Bt, name):
    """`TLp`: `t < 6`, `Hd`, `Tl`, `Vecs`, the `HoleList` slot, table `t`'s rows, height and address."""
    T = c.t
    chk(name + '.t', t < 6)
    bT = tl(c, name)
    bu, bl, bc = vecs(c, cu, cl, cc, u, l, n, name)
    slot(c, 0xf0, HL, name + '.TLp.hl')
    slot(c, 0xc0, T['rows'][t], name + '.TLp.rows')
    slot(c, 0xc8, hts(T['rows'])[t], name + '.TLp.height')
    slot(c, 0xd0, tP(c, t), name + '.TLp.tP')
    hd(c, bT + bu + bl + bc + Bt, name)


# ---- the cuts ----
def cut_entry(c):
    x = c.x
    note = ''
    if MODE in ('shape', 'stop', 'aim'):
        note = perturb(c, c.rng, MODE in ('stop', 'aim') or c.rng.random() < 0.7)
    if MODE == 'err':
        note = perturb(c, c.rng, False)
    if MODE == 'stop' and c.probe_rec is None:
        note += cut_down(c, c.rng)
    if MODE == 'aim' and c.aim_X is not None:
        h0, hs = c.holes[-1]
        if h0 + hs != TOP or hs <= c.aim_X + 32 or not carve(c, [('use', hs - c.aim_X)], slack=c.aim_X):
            note += ' last hole not cut'
    c.inside = True
    R0 = list(x)
    n = c.peek(x[11] + 24)
    rows = [c.peek(x[13] + 8 * k) for k in range(x[14])] if x[14] <= 64 else []
    gok = guards(n, x[12], rows)
    c.t = dict(R0=R0, sp=(x[2] - FRAME) & M64, top=x[2], tau=c.hi, spent=0, spent0=0, hpk=0, snap=mem_snapshot(c),
               live0={p: s for p, (s, _) in c.live.items()}, nbc=n, rows=rows, gok=gok, cur=('E0', ()), D=0,
               path=[], seen={}, deep=True)
    c.calls.append(note or 'lm %d rows %s len %x' % (x[12], rows, n))
    if not gok:
        c.t['guard'] = guard_label(n, x[12], rows)
        c.calls.append('guard %s' % c.t['guard'])
    chk('Fx.stk', STACKLIM + NEED <= x[2])
    chk('Fx.al', x[2] % 16 == 0)
    for nm, a, ad, ws in DATA:
        chk('Fx.data', a == ad and all(c.peek(a + 8 * k) == w for k, w in enumerate(ws)), nm)
    # The open link of the count reserve (747) and `GCC`: `COUNT_COLUMNS` read through `d_c96`'s pairs is
    # `countColumnsRust` (`COUNTS`), entry by entry.
    cc = DATA[2][1]
    chk('Fx.dCC.countColumnsRust', [[c.peek(c.peek(cc + 16 * o) + 8 * k) for k in range(c.peek(cc + 16 * o + 8))]
                                    for o in range(6)] == COUNTS)
    chk('Pre.rows', x[14] == 6, 'a4 %d' % x[14])

    def hdr(a, n):
        return a % 8 == 0 and ((x[2] <= a and a + n <= STACKTOP) or
                               any(b <= a and a + n <= b + s for b, s in c.t['live0'].items()))
    chk('Pre.HdrH', hdr(x[10], blc.LAYOUT) and hdr(x[11], blc.BYTECODE) and hdr(x[13], 48))
    chk('Pre.apart', (x[10] + blc.LAYOUT <= x[11] or x[11] + blc.BYTECODE <= x[10]) and
        (x[10] + blc.LAYOUT <= x[13] or x[13] + 48 <= x[10]))
    chk('HeapPre', c.mem_holes() == c.holes and c.hi <= c.t['tau'])


def at_label(c, nm):
    """A label of a cut: the successor the composition expects, its `D`, the part's charge, then the cut."""
    t = c.t
    if t is None or not c.inside:
        return
    want = nxt(t['cur'], t['gok'])
    chk('path', want[0] == nm, 'at %s (label %d), want %s%s' % (nm, LABEL[nm], want[0], want[1]))
    ch = charge(t['cur'], want, t['gok'])
    d = t['spent'] - t['spent0']
    chk('charge', d <= ch - (16 if mut('charge') else 0), 'part %s%s -> %s%s spent %d > its charge %d' % (
        t['cur'][0], t['cur'][1], want[0], want[1], d, ch))
    if c.probe_rec is not None:
        c.probe_rec.append((t['cur'], t['D'], ch))
    t['spent0'] = t['spent']
    t['D'] += ch
    t['cur'] = want
    t['path'].append(nm)
    key = (nm,) + tuple(want[1][:1])
    seen = t['seen'].get(key, 0)
    t['seen'][key] = seen + 1
    t['deep'] = nm in ('CR', 'CW', 'CEg') or seen % DEEP == 0 or mut('heap') or mut('frame')
    CUTF[nm](c, *want[1])


def cut_ceg(c):
    t, x = c.t, c.x
    chk('CEg.sp', x[2] == t['sp'])
    saved(c, 'CEg')
    reg(c, 10, t['R0'][10], 'CEg.x10')
    chk('CEg.x11', x[11] < ERRV, 'a1 %x' % x[11], MUTN == 'errword')
    GUARDS[(t.get('guard'), x[11])] += 1
    heap_at(c, [], 0)
    f = frame_ok(c)
    chk('CEg.frame', f is None, f or '')
    chk('CEg.none', layout_model(t['nbc'], t['R0'][12], t['rows']) is None)


def cut_hh(c, k):
    t, x = c.t, c.x
    sp, R0 = t['sp'], t['R0']
    chk('HH.k', k < 6)
    bh = hts_buf(c, k, 'HH')
    fix(c, 'HH')
    reg(c, 17, R0[13] + 8 * k, 'HH.x17')
    reg(c, 10, sp + 0x180 + 8 * k, 'HH.x10')
    reg(c, 5, sl(c, 0x68) + 8 * k, 'HH.x5')
    reg(c, 12, sl(c, 0x68) + 0x30, 'HH.x12')
    for r, v in [(11, 64), (13, 0x5555555555555555), (14, 0x3333333333333333), (15, 0x0f0f0f0f0f0f0f0f),
                 (16, 0x0101010101010101), (8, 8), (20, ALLOC)]:
        reg(c, r, v, 'HH.regs')
    for i, v in enumerate(FLOORS):
        slot(c, 0x180 + 8 * i, v, 'HH.floors')
    base(c, bh, 'HH')


def cut_ch(c):
    reg(c, 8, 8, 'CH.x8')
    reg(c, 20, ALLOC, 'CH.x20')
    hd(c, [], 'CH')


def cut_ot(c, t):
    T = c.t
    rows = T['rows']
    u, l, n = blk(rows, t)
    reg(c, 10, t, 'OT.x10')
    reg(c, 14, len(l), 'OT.x14')
    slot(c, 0x140, len(l), 'OT.lens')
    slot(c, 0x128, len(u), 'OT.lens')
    slot(c, 0xb8, len(u), 'OT.lens')
    slot(c, 0x158, len(n), 'OT.lens')
    reg(c, 20, ALLOC, 'OT.x20')
    reg(c, 21, HL, 'OT.x21')
    chk('OT.t', t < 6)
    bT = tl(c, 'OT')
    bu, bl, bc = vecs(c, vcap('push', t), vcap('pull', t), vcap('count', t), u, l, n, 'OT')
    slot(c, 0xf0, HL, 'OT.hl')
    hd(c, bT + bu + bl + bc, 'OT')


def push_pre(c, t, j):
    rows = c.t['rows']
    u, l, n = blk(rows, t)
    return u + [bb(rows, t, f) for f in fls(False, t)[:j]], l, n


def pull_pre(c, t, j):
    rows = c.t['rows']
    u1 = blk(rows, t + 1)[0]
    _, l, n = blk(rows, t)
    return u1, l + [bb(rows, t, f) for f in fls(True, t)[:j]], n


def push_slots(c, t, j, name):
    rows = c.t['rows']
    u, l, n = blk(rows, t)
    slot(c, 0xb8, len(u) + j, name + '.lens')
    slot(c, 0x140, len(l), name + '.lens')
    slot(c, 0x158, len(n), name + '.lens')
    slot(c, 0x98, nfl(False, t), name + '.nfl')
    slot(c, 0xa0, c.peek((tP(c, t) + 0x20) & M64), name + '.flushes')
    slot(c, 0x78, t, name + '.t')


def pull_slots(c, t, name):
    rows = c.t['rows']
    u1 = blk(rows, t + 1)[0]
    n = blk(rows, t)[2]
    slot(c, 0x128, len(u1), name + '.lens')
    slot(c, 0xb8, len(u1), name + '.lens')
    slot(c, 0x90, sl(c, 0x138), name + '.pullptr')
    slot(c, 0x158, len(n), name + '.lens')
    slot(c, 0x80, nfl(True, t), name + '.nfl')
    slot(c, 0x98, c.peek((tP(c, t) + 0x38) & M64), name + '.flushes')
    slot(c, 0x78, t, name + '.t')


def cut_uf(c, t, j):
    chk('UF.j', j < nfl(False, t))
    push_slots(c, t, j, 'UF')
    reg(c, 14, j, 'UF.x14')
    reg(c, 8, nfl(False, t), 'UF.x8')
    reg(c, 20, ALLOC, 'UF.x20')
    reg(c, 21, HL, 'UF.x21')
    u, l, n = push_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t), vcap('count', t), u, l, n, [], 'UF')


def form_loop(c, sd, t, j, k, fptr, name):
    """The form loop's common conjuncts: the clone's forms' buffer at `fptr` with the first `k`, `sp + 0xe0`,
    `s6`, `s0`."""
    cds = list(fls(sd, t)[j])
    chk(name + '.k', k < len(cds))
    bF = bufw(c, 24, form_el, fptr, len(cds), mv(cds[:k]), name + '.forms', SOFTM)
    slot(c, 0xe0, fmP(c, flP(c, sd, t, j), len(cds)), name + '.end')
    reg(c, 22, k, name + '.x22')
    reg(c, 8, len(cds) - k, name + '.x8')
    return bF


def cut_uc(c, t, j, k):
    chk('UC.j', j < nfl(False, t))
    bF = form_loop(c, False, t, j, k, c.x[24], 'UC')
    slot(c, 0xd8, c.x[24], 'UC.d8')
    reg(c, 19, fmP(c, flP(c, False, t, j), k), 'UC.x19')
    slot(c, 0xa8, nfm(False, t, j), 'UC.nf')
    slot(c, 0xb0, j, 'UC.j')
    push_slots(c, t, j, 'UC')
    u, l, n = push_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t), vcap('count', t), u, l, n, bF, 'UC')


def term_loop(c, sd, t, j, k, q, name):
    tms = list(fls(sd, t)[j][k])
    chk(name + '.q', k < nfm(sd, t, j) and q < len(tms))
    return tms, bufw(c, 40, term_el, sl(c, 0xe8), len(tms), mv(tms[:q]), name + '.terms', SOFTM)


def cut_ut(c, t, j, k, q):
    chk('UT.j', j < nfl(False, t))
    tms, bQ = term_loop(c, False, t, j, k, q, 'UT')
    cds = list(fls(False, t)[j])
    bF = bufw(c, 24, form_el, sl(c, 0xd8), len(cds), cds[:k], 'UT.forms')
    f = fmP(c, flP(c, False, t, j), k)
    reg(c, 24, sl(c, 0xe8) + 16 + 40 * q, 'UT.x24')
    reg(c, 18, tmP(c, f, q), 'UT.x18')
    reg(c, 9, len(tms) - q, 'UT.x9')
    reg(c, 23, 40 * (len(tms) - q), 'UT.x23')
    reg(c, 20, len(tms), 'UT.x20')
    reg(c, 19, f, 'UT.x19')
    slot(c, 0xe0, fmP(c, flP(c, False, t, j), len(cds)), 'UT.end')
    reg(c, 22, k, 'UT.x22')
    reg(c, 8, len(cds) - k, 'UT.x8')
    slot(c, 0xa8, len(cds), 'UT.nf')
    slot(c, 0xb0, j, 'UT.j')
    push_slots(c, t, j, 'UT')
    u, l, n = push_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t), vcap('count', t), u, l, n, bF + bQ, 'UT')


def cut_lf(c, t, j):
    chk('LF.j', j < nfl(True, t))
    pull_slots(c, t, 'LF')
    l0 = len(blk(c.t['rows'], t)[1])
    reg(c, 14, l0 + j, 'LF.x14')
    reg(c, 13, j, 'LF.x13')
    reg(c, 8, nfl(True, t), 'LF.x8')
    reg(c, 20, ALLOC, 'LF.x20')
    reg(c, 21, HL, 'LF.x21')
    u, l, n = pull_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t + 1), vcap('count', t), u, l, n, [], 'LF')


def cut_lc(c, t, j, k):
    chk('LC.j', j < nfl(True, t))
    bF = form_loop(c, True, t, j, k, sl(c, 0xd8), 'LC')
    reg(c, 9, fmP(c, flP(c, True, t, j), k), 'LC.x9')
    slot(c, 0xa0, nfm(True, t, j), 'LC.nf')
    slot(c, 0xa8, j, 'LC.j')
    slot(c, 0xb0, len(blk(c.t['rows'], t)[1]) + j, 'LC.pulllen')
    pull_slots(c, t, 'LC')
    u, l, n = pull_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t + 1), vcap('count', t), u, l, n, bF, 'LC')


def cut_lt(c, t, j, k, q):
    chk('LT.j', j < nfl(True, t))
    tms, bQ = term_loop(c, True, t, j, k, q, 'LT')
    cds = list(fls(True, t)[j])
    bF = bufw(c, 24, form_el, sl(c, 0xd8), len(cds), cds[:k], 'LT.forms')
    f = fmP(c, flP(c, True, t, j), k)
    reg(c, 21, sl(c, 0xe8) + 16 + 40 * q, 'LT.x21')
    reg(c, 23, tmP(c, f, q), 'LT.x23')
    reg(c, 20, len(tms) - q, 'LT.x20')
    reg(c, 25, 40 * (len(tms) - q), 'LT.x25')
    reg(c, 19, len(tms), 'LT.x19')
    reg(c, 9, f, 'LT.x9')
    slot(c, 0xe0, fmP(c, flP(c, True, t, j), len(cds)), 'LT.end')
    reg(c, 22, k, 'LT.x22')
    reg(c, 8, len(cds) - k, 'LT.x8')
    slot(c, 0xa0, len(cds), 'LT.nf')
    slot(c, 0xa8, j, 'LT.j')
    slot(c, 0xb0, len(blk(c.t['rows'], t)[1]) + j, 'LT.pulllen')
    pull_slots(c, t, 'LT')
    u, l, n = pull_pre(c, t, j)
    tlp(c, t, vcap('push', t + 1), vcap('pull', t + 1), vcap('count', t), u, l, n, bF + bQ, 'LT')


def cut_cc(c, t, cc):
    rows = c.t['rows']
    chk('CC.c', cc < len(COUNTS[t]))
    u1, l1, _ = blk(rows, t + 1)
    n = blk(rows, t)[2]
    slot(c, 0x128, len(u1), 'CC.lens')
    slot(c, 0xb8, len(u1), 'CC.lens')
    slot(c, 0x140, len(l1), 'CC.lens')
    reg(c, 23, len(l1), 'CC.x23')
    reg(c, 25, len(n) + cc, 'CC.x25')
    reg(c, 8, sl(c, 0x150) + 48 * (len(n) + cc) + 0x18, 'CC.x8')
    reg(c, 24, len(COUNTS[t]) - cc, 'CC.x24')
    ent = CCA + 16 * (TABLES[t][0] + (1 if mut('base') else 0))
    p = c.peek(ent)
    chk('CC.ent', in_data(ent, p), 'entry %x' % ent)
    reg(c, 9, p + 8 * cc, 'CC.x9')
    for i in range(len(COUNTS[t]) - cc):
        chk('CC.cols', in_data(c.x[9] + 8 * i, COUNTS[t][cc + i]), 'column %d' % i)
    slot(c, 0x78, t + 1, 'CC.t')
    reg(c, 20, ALLOC, 'CC.x20')
    reg(c, 21, HL, 'CC.x21')
    n2 = n + [bb(rows, t, (COL(k, 0),)) for k in COUNTS[t][:cc]]
    tlp(c, t, vcap('push', t + 1), vcap('pull', t + 1), vcap('count', t + 1), u1, l1, n2, [], 'CC')


def post0(c, Bt, name):
    """`Post0`: `Hd`, `Tl`, the three vectors complete, `keccak.log_steps` at `sp + 0xf0`."""
    rows = c.t['rows']
    u, l, n = blk(rows, 6)
    slot(c, 0x128, len(u), name + '.Post0.lens')
    slot(c, 0x140, len(l), name + '.Post0.lens')
    slot(c, 0x158, len(n), name + '.Post0.lens')
    slot(c, 0xf0, hts(rows)[5], name + '.Post0.logsteps')
    bT = tl(c, name)
    bu, bl, bc = vecs(c, vcap('push', 6), vcap('pull', 6), vcap('count', 6), u, l, n, name)
    hd(c, bT + bu + bl + bc + Bt, name)


def cut_cx(c):
    rows = c.t['rows']
    u, l, n = blk(rows, 6)
    slot(c, 0x128, len(u), 'CX.lens')
    slot(c, 0x140, len(l), 'CX.lens')
    slot(c, 0x158, len(n), 'CX.lens')
    reg(c, 20, ALLOC, 'CX.x20')
    bT = tl(c, 'CX')
    bu, bl, bc = vecs(c, vcap('push', 6), vcap('pull', 6), vcap('count', 6), u, l, n, 'CX')
    hd(c, bT + bu + bl + bc, 'CX')


def kap_e(c, t):
    T = c.t
    return kap(T['R0'][12], lgb(T['nbc']), T['rows'], t)


KCAP6 = cap_after(5, 5, WIDTHS)


def cut_kt(c, t):
    chk('KT.t', t < 6)
    kc = cap_after(5, 5, WIDTHS[:t])
    slot(c, 0x1c0, capv(kc), 'KT.cap', mut('cap'))
    slot(c, 0x1c8, c.x[21], 'KT.ptr')
    K = kap_e(c, t)
    bK = bufw(c, 8, u_el, c.x[21], kc, mv(K), 'KT.kappas', SOFTM)
    reg(c, 22, len(K), 'KT.x22')
    slot(c, 0x1d0, c.x[22], 'KT.len')
    reg(c, 10, tP(c, t), 'KT.x10')
    reg(c, 8, tP(c, 6), 'KT.x8')
    reg(c, 9, WA + (8 if mut('base') else 0), 'KT.x9')
    for i in range(6):
        chk('KT.widths', in_data(c.x[9] + 8 * i, WIDTHS[i]))
    reg(c, 18, 0x7ffffffffffffff8, 'KT.x18')
    reg(c, 26, HL, 'KT.x26')
    post0(c, bK, 'KT')


def cut_kd(c):
    slot(c, 0x1c0, capv(KCAP6), 'KD.cap', mut('cap'))
    K = kap_e(c, 6)
    bK = bufw(c, 8, u_el, c.x[21], KCAP6, mv(K), 'KD.kappas', SOFTM)
    reg(c, 22, len(K), 'KD.x22')
    reg(c, 20, 6, 'KD.x20')
    reg(c, 26, HL, 'KD.x26')
    post0(c, bK, 'KD')


def post1(c, Bt, name):
    """`Post1`: `Post0` with the kappas complete (pointer `s5`, length `s6`), `s4 = 6`."""
    K = kap_e(c, 6)
    bK = bufw(c, 8, u_el, c.x[21], KCAP6, K, name + '.Post1.kappas')
    reg(c, 22, len(K), name + '.Post1.x22')
    reg(c, 20, 6, name + '.Post1.x20')
    post0(c, bK + Bt, name)


def cut_filter(c, cc, name):
    chk(name + '.c', (1 <= cc <= 158) if name == 'FP' else (66 <= cc < 158))
    L = SB[:nsb(cc)]
    slot(c, 0x1c0, capv(pcap(len(L))), name + '.cap', mut('cap'))
    slot(c, 0x1c8, c.x[10], name + '.ptr')
    bI = bufw(c, 8, u_el, c.x[10], pcap(len(L)), mv(L), name + '.index', SOFTM)
    reg(c, 25, len(L), name + '.x25')
    reg(c, 9, cc, name + '.x9')
    reg(c, 8, 66, name + '.x8')
    reg(c, 11, 158, name + '.x11')
    reg(c, 19, KCAP6, name + '.x19')
    reg(c, 26, HL, name + '.x26')
    post1(c, bI, name)


def cut_bi(c):
    slot(c, 0x1c0, capv(pcap(NBK)), 'BI.cap', mut('cap'))
    bI = bufw(c, 8, u_el, sl(c, 0x1c8), pcap(NBK), mv(SB), 'BI.index', SOFTM)
    reg(c, 25, NBK, 'BI.x25')
    reg(c, 19, KCAP6, 'BI.x19')
    reg(c, 26, HL, 'BI.x26')
    post1(c, bI, 'BI')


def index_kept(c, name):
    chk(name + '.x8', c.x[8] == capv(pcap(NBK)), 'x8 %d' % c.x[8], mut('cap'))
    bI = bufw(c, 8, u_el, c.x[27], pcap(NBK), SB, name + '.index')
    reg(c, 25, NBK, name + '.x25')
    return bI


def cut_bk(c, i):
    chk('BK.i', i < NBK)
    bI = index_kept(c, 'BK')
    reg(c, 18, c.x[27] + 8 * NBK, 'BK.x18')
    bB = bufw(c, 8, u_el, c.x[26], NBK, mv(bks(kap_e(c, 6))[:i]), 'BK.bks', SOFTM)
    reg(c, 11, c.x[27] + 8 * i, 'BK.x11')
    reg(c, 12, c.x[26] + 8 * i, 'BK.x12')
    reg(c, 13, NBK - i, 'BK.x13')
    reg(c, 24, HL, 'BK.x24')
    reg(c, 19, KCAP6, 'BK.x19')
    post1(c, bI + bB, 'BK')


def cut_so(c):
    bI = index_kept(c, 'SO')
    reg(c, 18, c.x[27] + 8 * NBK, 'SO.x18')
    bB = bufw(c, 8, u_el, c.x[26], NBK, mv(bks(kap_e(c, 6))), 'SO.bks', SOFTM)
    reg(c, 24, HL, 'SO.x24')
    reg(c, 19, KCAP6, 'SO.x19')
    post1(c, bI + bB, 'SO')


def offsets_kept(c, i, name):
    K = kap_e(c, 6)
    bI = index_kept(c, name)
    bB = bufw(c, 8, u_el, c.x[26], NBK, bks(K), name + '.bks')
    reg(c, 24, HL, name + '.x24')
    cs = c.x[9]
    chk(name + '.cs', NBK + (8 if mut('regs') else 0) <= cs < 1 << 64, 'x9 = %x, want at least %x' % (cs, NBK),
        mut('regs'))
    so = stack_offsets(bks(K))
    bS = bufw(c, 8, u_el, sl(c, 0xc8), cs, so[0], name + '.so')
    slot(c, 0xe0, so[1], name + '.total')
    slot(c, 0xd0, capv(KCAP6), name + '.kcap', mut('cap'))
    reg(c, 23, 16 * 158, name + '.x23')
    slot(c, 0xd8, c.x[23], name + '.osize')
    bO = bufw(c, 16, o_el, c.x[19], 158, mv(ofs(K, i)), name + '.offsets', SOFTM)
    slot(c, 0xe8, 0, name + '.flag')
    return bI + bB + bS + bO


def cut_of(c, i):
    chk('OF.i', i < NBK)
    reg(c, 18, c.x[27] + 8 * NBK, 'OF.x18')
    B = offsets_kept(c, i, 'OF')
    reg(c, 11, c.x[27] + 8 + 8 * i, 'OF.x11')
    reg(c, 13, sl(c, 0xc8) + 8 * i, 'OF.x13')
    reg(c, 15, 8 * (NBK - i) - 8, 'OF.x15')
    reg(c, 12, 1, 'OF.x12')
    post1(c, B, 'OF')


def cut_fr(c):
    post1(c, offsets_kept(c, NBK, 'FR'), 'FR')


def pl0(c, Bt, name):
    """`Pl0`: `Post0` with the kappas (capacity at `sp + 0xd0`) and the offsets (`stackRust`) kept."""
    K = kap_e(c, 6)
    slot(c, 0xd0, capv(KCAP6), name + '.Pl0.kcap', mut('cap'))
    bK = bufw(c, 8, u_el, c.x[21], KCAP6, K, name + '.Pl0.kappas')
    reg(c, 22, 158, name + '.Pl0.x22')
    slot(c, 0xd8, 16 * 158, name + '.Pl0.osize')
    st = stack(K)
    bO = bufw(c, 16, o_el, c.x[19], 158, st[0], name + '.Pl0.offsets')
    slot(c, 0xe0, st[1], name + '.Pl0.stacklog')
    slot(c, 0xc8, HL, name + '.Pl0.hl')
    reg(c, 6, c.t['R0'][10], name + '.Pl0.x6')
    slot(c, 0xe8, 0, name + '.Pl0.flag')
    post0(c, bK + bO + Bt, name)


def cut_pl(c, cc):
    chk('PL.c', 1 <= cc < 158)
    ps = pls(kap_e(c, 6), cc)
    chk('PL.pls', ps is not None)
    slot(c, 0x160, capv(pcap(cc)), 'PL.cap', mut('cap'))
    slot(c, 0x168, c.x[10], 'PL.ptr')
    slot(c, 0x170, cc, 'PL.len')
    bP = bufw(c, 24, p_el, c.x[10], pcap(cc), mv(ps), 'PL.placements', SOFTM)
    for r, v in [(23, cc + 1), (26, cc - 1), (18, 24 * (cc - 1)), (9, 8 * (158 - cc)), (27, c.x[21] + 8 * cc),
                 (24, c.x[19] + 16 * cc + 8), (14, 0x41), (15, 0x18), (16, 0x4e), (17, 0x19), (5, 4), (20, 6)]:
        reg(c, r, v, 'PL.x%d' % r)
    pl0(c, bP, 'PL')


def cut_cw(c):
    ps = pls(kap_e(c, 6), 158)
    chk('CW.pls', ps is not None)
    slot(c, 0x160, capv(pcap(158)), 'CW.cap', mut('cap'))
    bP = bufw(c, 24, p_el, sl(c, 0x168), pcap(158), mv(ps), 'CW.placements', SOFTM)
    reg(c, 23, 159, 'CW.x23')
    pl0(c, bP, 'CW')


def cut_cr(c):
    try:
        check_cr(c)
    finally:
        c.inside = False
        c.done = True


def check_cr(c):
    t, x = c.t, c.x
    R0 = t['R0']
    chk('CR.sp', x[2] == t['sp'])
    saved(c, 'CR')
    L = layout_model(t['nbc'], R0[12], t['rows'])
    a = R0[10]
    if L is None:
        chk('CR.Err.tag', c.peek(a) == blc.ERR_TAG, 'tag %x' % c.peek(a))
        chk('CR.Err.word', c.peek(a + 8) < ERRV, 'word %x' % c.peek(a + 8), MUTN == 'errword')
        B = []
    else:
        chk('CR.Ok.tag', c.peek(a) != blc.ERR_TAG)
        got, B = blc.read_layout(c, a)
        chk('CR.Ok.bc', got['bc'] == R0[11])
        got['push'] = [b[:3] + (tuple(b[3]),) for b in got['push']]
        got['pull'] = [b[:3] + (tuple(b[3]),) for b in got['pull']]
        got['count'] = [b[:3] + (tuple(b[3]),) for b in got['count']]
        got['tables'] = [(op, list(pad), ([tuple(f) for f in pu], [tuple(f) for f in pl]))
                         for op, pad, pu, pl in got['tables']]
        for k in ('words', 'tables', 'push', 'pull', 'count', 'pls', 'heights'):
            want = L[k]
            if k == 'words' and mut('model'):
                want = (want[0] + 1,) + want[1:]
            chk('CR.Ok.LayoutAtH', list(got[k]) == list(want), k, SOFTM)
    heap_at(c, B, t['D'])
    f = frame_ok(c, (a, a + blc.LAYOUT))
    chk('CR.frame', f is None, f or '')


CUTF = {'CEg': cut_ceg, 'HH': cut_hh, 'CH': cut_ch, 'OT': cut_ot, 'UF': cut_uf, 'UC': cut_uc, 'UT': cut_ut,
        'LF': cut_lf, 'LC': cut_lc, 'LT': cut_lt, 'CC': cut_cc, 'CX': cut_cx, 'KT': cut_kt, 'KD': cut_kd,
        'FP': lambda c, cc: cut_filter(c, cc, 'FP'), 'FS': lambda c, cc: cut_filter(c, cc, 'FS'), 'BI': cut_bi,
        'BK': cut_bk, 'SO': cut_so, 'OF': cut_of, 'FR': cut_fr, 'PL': cut_pl, 'CW': cut_cw, 'CR': cut_cr}


# ---- the `stop` mode's halt ----
STOPS = collections.Counter()


def on_halt(c):
    """A halt inside `build_layout`: `Stops V D` for the next cut's `D`."""
    t = c.t
    want = nxt(t['cur'], t['gok'])
    D = t['D'] + charge(t['cur'], want, t['gok'])
    key = '%s%s->%s' % (t['cur'][0], ''.join('.%d' % i for i in t['cur'][1][:1]), want[0])
    STOPS[key] += 1
    c.stopkey = key
    room = t['tau'] + D + 16 <= TOP
    chk('Stops', c.x[10] == 2 and not room, 'in part %s: a0 %d, %d bytes above tau, D %d' % (
        key, c.x[10], TOP - t['tau'], D))


def run_one(label, words, elf, probe=None, peak=0, record=False, aim=None):
    c = BCap(elf)
    c.aim_X = aim
    if record:
        c.events = []
    c.probe, c.probe_peak = probe, peak
    c.probe_rec = [] if record else None
    c.load_input(words)
    c.inside = c.done = False
    ECACHE.clear()
    c.rng = random.Random('%d/%s' % (SEED, label))
    orig = c.hooks[lab(166)]

    def stop(e):
        orig(e)
        if c.done or (c.inside and c.stack and c.mods[c.stack[-1].fi] == MOD):
            if not c.done:
                c.errs.append('label 166 reached off the path')
            raise Done()
    c.hooks[lab(166)] = stop
    t0 = time.time()
    try:
        c.run(c.start, 0x7ffffff0, 3_000_000_000)
        outcome = 'returned'
    except Done:
        outcome = 'stopped after CR'
    except emu.Halt:
        outcome = 'halt %d' % c.x[10]
        if c.inside:
            try:
                on_halt(c)
                outcome = 'stop inside build_layout (%s)' % outcome
            except Fail as e:
                c.errs.append(str(e))
    except emu.Fault as e:
        outcome = 'fault: %s' % e
    hpk = c.t['hpk'] if c.t else 0
    return dict(label=label, outcome=outcome, wall=time.time() - t0, cutres=c.cutres, cutfail=c.cutfail,
                errs=c.errs, calls=c.calls, cov=dict(COV), fails=dict(FAILS), rec=c.probe_rec, peak=hpk,
                events=c.events, fail_site=c.fail_site, tau=c.t and c.t['tau'], stopkey=c.stopkey,
                path=(c.t or {}).get('path', []))


AIMS = collections.defaultdict(list)


def aim_input(label, words, elf, out):
    """Mode `aim`: a probe of the run (the heap left large) records every allocation `build_layout` makes, by the
    label of its call; for each aimed site, its first allocation above every earlier block's end (the high-water mark)
    is made to fail by cutting the heap's last hole to end 8 bytes below that block's end. The run must halt there,
    at that site, with `Stops` holding for the part's next cut, and every cut before it holding."""
    fails = 0
    pr = run_one(label, words, elf, record=True)
    if not pr['calls']:
        out('probe %s: never reached build_layout (%s)' % (label, pr['outcome']))
        return 0, False
    ev = pr['events'] or []
    out('probe %s: %s, %.0fs; %s; %d allocations in build_layout at sites %s' % (
        label, pr['outcome'], pr['wall'], '; '.join(pr['calls']), len(ev),
        ', '.join('%s x%d' % kv for kv in sorted(collections.Counter(e[0] for e in ev).items(), key=str))))
    if pr['errs'] or pr['outcome'] != 'stopped after CR':
        out('  ERROR the probe did not reach CR cleanly: %s' % '; '.join(pr['errs'][:3]))
        return 1, True
    front, mx = [], 0
    for i, (site, end, sz) in enumerate(ev):
        if end > mx:
            front.append((i, site, end, sz))
        mx = max(mx, end)
    for N in AIM_SITES:
        occ = [e for e in ev if e[0] == N]
        fr = [f for f in front if f[1] == N]
        if not occ:
            out('  site %d: not reached on this input' % N)
            AIMS[N].append('absent')
            continue
        if not fr:
            hw = 0
            where = []
            for j, e in enumerate(ev):
                if e[0] == N:
                    where.append('%d (end %d, high-water %d)' % (j, e[1], hw))
                hw = max(hw, e[1])
            out('  site %d: reached %d times, every block below the high-water mark, in a hole %s: not aimable by the '
                'heap\'s top on this input; allocations %s' % (
                    N, len(occ), 'freed earlier in build_layout' if all(e[1] > 0 for e in occ) else
                    'present at the entry', ', '.join(where[:3])))
            AIMS[N].append('below')
            continue
        i, _, end, sz = fr[0]
        # The hole's end 8 bytes below the block's; where that leaves the allocation before it a remainder the
        # allocator cannot split, the hole ending at the block's start, then 8 bytes above it.
        tried = []
        for X in sorted({end - 8, end - sz, end - sz + 8}, reverse=True):
            if X <= 0:
                continue
            COV.clear()
            FAILS.clear()
            STOPS.clear()
            r = run_one(label, words, elf, aim=X)
            tried.append((X, r))
            if r['fail_site'] == N:
                break
        X, r = tried[-1]
        for X0, r0 in tried[:-1]:
            out('  site %d: hole cut to %d failed earlier, at site %s (part %s): Stops %s' % (
                N, X0, r0['fail_site'], r0['stopkey'], 'held' if not r0['errs'] and not r0['cutfail'] else 'FAILED'))
            if r0['errs'] or r0['cutfail']:
                fails += 1
        bad = list(r['errs']) + ['cut %s FAILED: %s' % (n, m[:300]) for n, m in r['cutfail'][:5]]
        bad += ['cut %s FAILED %d' % (n, k) for (n, ok), k in r['cutres'].items() if not ok]
        stopped = r['outcome'].startswith('stop inside')
        ok = stopped and r['fail_site'] == N and not bad
        out('  site %d: allocation %d of the run (%d bytes, end %d above tau), hole cut to %d: %s at site %s, part %s'
            ', %s' % (N, i, sz, end, X, r['outcome'], r['fail_site'], r['stopkey'],
                      'Stops held, every cut before it held' if ok else 'FAILED'))
        for b in bad:
            out('    ERROR ' + b)
        if not ok:
            fails += 1
        AIMS[N].append('stopped %s' % r['stopkey'] if ok else 'FAILED')
    return fails, True


def main():
    elf = os.path.join(ROOT, 'out/genF.elf')
    out = lambda s: print(s, flush=True)
    out('cut_build_layout.py %s' % ' '.join(sys.argv[1:4] + [os.path.basename(p) for p in sys.argv[4:]]))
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
        probe, peak = None, 0
        if MODE == 'aim':
            f, reached = aim_input(label, words, elf, out)
            fails += f
            unreached += not reached
            continue
        if MODE == 'stop':
            # The probe: the same perturbation (the same draws) with the heap left large, recording the path.
            pr = run_one(label, words, elf, record=True)
            probe, peak = pr['rec'], pr['peak']
            STOPS.clear()
        COV.clear()
        FAILS.clear()
        r = run_one(label, words, elf, probe, peak)
        out('run %s: %s, %.0fs; calls: %s; %d cuts on the path' % (label, r['outcome'], r['wall'],
                                                                   '; '.join(r['calls']), len(r['path'])))
        for e in r['errs']:
            out('  ERROR ' + e)
            fails += 1
        for (name, ok), k in sorted(r['cutres'].items()):
            if not ok:
                out('  cut %s: FAILED %d' % (name, k))
                fails += k
            tot[(name, ok)] += k
        for name, msg in r['cutfail'][:5]:
            out('  cut %s FAILED: %s' % (name, msg[:400]))
        if not r['calls']:
            if r['outcome'].startswith('halt'):
                out('  never reached build_layout (%s before its entry)' % r['outcome'])
                unreached += 1
            else:
                out('  ERROR the run neither reached build_layout nor halted')
                fails += 1
        elif MODE == 'stop' and r['outcome'].startswith(('stop inside', 'halt')):
            out('  stopped: %s' % r['outcome'])
        elif r['outcome'] != 'stopped after CR':
            out('  ERROR the run did not reach CR')
            fails += 1
        cov.update(r['cov'])
        failed.update(r['fails'])
        if MODE == 'stop':
            for k, v in STOPS.items():
                tot[('stop ' + k, True)] += v
    if MODE == 'aim':
        for N in AIM_SITES:
            out('site %d: %s' % (N, ', '.join('%s %d' % kv for kv in sorted(collections.Counter(AIMS[N]).items()))))
        out('summary: %d inputs (%d never reach build_layout), sites %s, %d failures, %.0fs' % (
            len(sys.argv) - 4, unreached, ','.join(map(str, AIM_SITES)), fails, time.time() - t0))
        return 1 if fails else 0
    out('conjuncts evaluated: ' + ', '.join('%s %d' % kv for kv in sorted(cov.items())))
    out('conjuncts failed: ' + (', '.join('%s %d' % kv for kv in sorted(failed.items())) or 'none'))
    if GUARDS:
        out('guards\' Err exits (guard label, a1 at CEg): ' + ', '.join(
            '%s a1 %d: %d' % (g, a1, k) for (g, a1), k in sorted(GUARDS.items(), key=str)))
    if MODE == 'stop':
        st = collections.Counter({n[5:]: k for (n, ok), k in tot.items() if n.startswith('stop ')})
        out('stops inside build_layout, by part: ' + (', '.join('%s %d' % kv for kv in sorted(st.items())) or 'none'))
    out('summary: %d runs (%d never reach build_layout), cuts %s, %d failures, %.0fs' % (
        len(sys.argv) - 4, unreached, ', '.join('%s %s %d' % (n[3:], 'held' if ok else 'FAILED', k)
                                                for (n, ok), k in sorted(tot.items()) if not n.startswith('stop ')),
        fails, time.time() - t0))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
