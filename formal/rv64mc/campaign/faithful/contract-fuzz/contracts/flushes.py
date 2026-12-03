# Wave L2's contracts (`ProofF/Layout/Flushes/Defs.lean`): `StateDerivedC`, `CountedC`, `BytecodeFC`, `MemoryC`,
# `MemoryColsC`, `Closure3C`, `FlushesArithC`, the seven functions `tables()` calls to build its `Flushes`. Each
# conjunct of the Lean `…Pre` and `…Post` is checked here (`pre`, `post`, with the capture's heap check for the
# returned and freed blocks); the value is the Model's (`FlushesRust.stateDerived`, `counted`, `bytecode`, `memory`,
# `memoryCols`, `layoutLimbRust`, `flushesArithRust`) through the Model route: the call's arguments encoded as Nats,
# decoded by `MODEL_SRC`, the result rendered as the image's is. `P` is a port of the Lean peak (`countedP`, ...),
# which `fuzz_flushes.py` also holds the call's charge (every allocation `alignSize`d, frees not credited) to. `MUT`
# names a deliberate mutation (`MUTATIONS`). Standard library only.
from llff import align_size
from contracts.common import Contract, MUT, STATIC, ALLOC, stop_exact
from contracts.layout import Bad, buf, read_vec, read_form, read_forms, read_slice, live_blocks, hdr_h, apart

FL, FORM, TERM = 48, 24, 40      # `GenF.Layouts.Flushes`, `Form` (= `Vec`), `VecUsizeE` byte sizes
MUTATIONS = {
    'fl-value': 'the Model\'s value expected with the first pushed side\'s first coefficient flipped: the value',
    'fl-bufs-drop': 'the last new block left out of bufs: the heap post (returned blocks are bufs)',
    'fl-live-keep': 'the Lean live set read as bufs ++ live (own not removed): the live-set conjunct',
    'fl-own-noconsume': 'own without the consumed argument\'s blocks: the heap post (frees a block not owned)',
    'fl-kept-own': 'the kept elements\' blocks expected among the new or recycled ones: the kept conjunct',
    'fl-hdr-heap': 'the Pre asks the Flushes header (or slot) inside a heap block: the HdrH conjunct',
    'fl-P-nogrow': 'the peaks without the pushes\' regrowths (pairP): the peak and charge checks',
    'fl-P-noclone': 'counted\'s peak without its second concat: the charge check',
    'fl-stop-loose': 'the stop accepted only with Room: every allocator stop fails',
    'fl-out-short': 'Out is the header\'s first 40 bytes: the frame (pull\'s length is at +40)',
    'fl-c3-payload': 'closure 3\'s Pre asks a None\'s payload to be zero: fails where it is not (m3)',
    'fl-cols-stack': 'memory_cols\' Pre asks the columns on the caller\'s stack: the DataWords conjunct',
}


# ---- the Lean peaks (`Flushes/Defs.lean`, `Layout/Defs.lean`); a Form is a sequence of terms `(mono, c)` ----
def bufcost(sz, n):
    return align_size(sz * n) if n else 0


COLP = align_size(8) + align_size(TERM)
PRODP = align_size(16) + align_size(TERM)
CONST = (((), (1, 0)),)


def col(i):
    return (((i,), None),)


def clone_cost(f):
    return bufcost(TERM, len(f)) + sum(bufcost(8, len(t[0])) for t in f)


def concat_p(ss):
    fl = [f for s in ss for f in s]
    return bufcost(FORM, len(fl)) + sum(clone_cost(f) for f in fl)


def push_p(n):
    return align_size(FORM * max(2 * n, 4))


def pair_p(lp, lq):
    return 0 if 'fl-P-nogrow' in MUT else push_p(lp) + push_p(lq)


def counted_p(lp, lq, pre, counter, suffix):
    second = 0 if 'fl-P-noclone' in MUT else concat_p([pre, [col(0)], suffix])
    return concat_p([pre, [counter], suffix]) + COLP + second + pair_p(lp, lq)


def state_derived_p(lp, lq):
    return 2 * (align_size(FORM * 3) + align_size(TERM)) + 2 * COLP + pair_p(lp, lq)


def memory_p(lp, lq, address, values):
    return align_size(TERM) + COLP + counted_p(lp, lq, [CONST, address], col(0), values)


def mem_cols_values(cols):
    return [col(cols[k]) if k < len(cols) else CONST for k in range(2)]


def memory_cols_p(lp, lq, address, cols):
    return COLP + (COLP if len(cols) >= 2 else align_size(TERM)) + memory_p(lp, lq, address, mem_cols_values(cols))


def bytecode_p(lp, lq, operands):
    head = [CONST]
    return (align_size(FORM) + align_size(TERM) + concat_p([head, operands]) + align_size(TERM) + 2 * COLP +
            counted_p(lp, lq, [CONST, col(0)], col(0), head + list(operands)))


def closure3_p(a, b):
    if a == b:
        return COLP if a is not None else align_size(TERM)
    return ((COLP + PRODP + bufcost(8, 1) + bufcost(8, 2) if a is not None else 0) +
            (PRODP + bufcost(8, 2) if b is not None else 0) + align_size(TERM * 4))


def prod(a, b):
    return (((min(a, b), max(a, b)), None),)


ARITH_OPS = [col(2), col(3), col(4), CONST, CONST]


def arith_result(mul):
    if mul:
        return [tuple((min(5 + j, 7 + k), max(5 + j, 7 + k)) for j, k, _ in lane)
                for lane in ([(0, 0, 0), (1, 1, 0)], [(0, 1, 0), (1, 0, 0), (1, 1, 1)])]
    return [((5 + i,), (7 + i,)) for i in range(2)]


def arith_result_p(mul):
    if mul:
        return 5 * PRODP + 2 * align_size(TERM * 4) + 5 * bufcost(8, 2)
    return 2 * (2 * COLP + align_size(TERM * 4) + bufcost(8, 1))


def flushes_arith_p(mul):
    res = [tuple((m, None) for m in f) for f in arith_result(mul)]
    return (2 * COLP + state_derived_p(0, 0) + align_size(FORM * 5) + 3 * COLP + 2 * align_size(TERM) +
            bytecode_p(1, 1, ARITH_OPS) + PRODP + memory_cols_p(2, 2, prod(1, 2), [5, 6]) + PRODP +
            memory_cols_p(3, 3, prod(1, 3), [7, 8]) + arith_result_p(mul) + PRODP + memory_p(4, 4, prod(1, 4), res))


# ---- reading and encoding values ----
def read_flushes(e, a):
    """`FlushesAtH`: (push, pull), the blocks push's then pull's (`VecAtH`'s order)."""
    push, b1 = read_vec(e, a, 24, read_forms)
    pull, b2 = read_vec(e, a + 24, 24, read_forms)
    return (push, pull), b1 + b2


def flushes_bufs(e, a):
    return buf(e.peek(a), e.peek(a + 8), 24) + buf(e.peek(a + 24), e.peek(a + 32), 24)


def msub(xs, ys):
    """The multiset difference `xs.diff ys`, or None if `ys` is not contained in `xs`."""
    rest = list(xs)
    for y in ys:
        if y not in rest:
            return None
        rest.remove(y)
    return rest


def enc_form(f):
    out = [len(f)]
    for m, c in f:
        out += [len(m)] + list(m) + [c[0], c[1]]
    return out


def enc_forms(fs):
    return [len(fs)] + [x for f in fs for x in enc_form(f)]


def enc_flushes(fl):
    out = []
    for side in fl:
        out += [len(side)] + [x for fs in side for x in enc_forms(fs)]
    return out


def enc_opt(o):
    return [0] if o is None else [1, o]


def r_form(f):
    return '[' + ','.join('(' + ','.join(str(x) for x in m) + ';%d,%d)' % c for m, c in f) + ']'


def r_forms(fs):
    return '{' + ','.join(r_form(f) for f in fs) + '}'


def r_flushes(fl):
    push, pull = fl
    if 'fl-value' in MUT and push and push[-1] and push[-1][0]:
        f0 = push[-1][0]
        m, c = f0[0]
        push = push[:-1] + [[((m, (c[0] ^ 1, c[1])),) + tuple(f0[1:])] + list(push[-1][1:])]
    return ','.join(r_forms(x) for x in push) + '|' + ','.join(r_forms(x) for x in pull)


MODEL_SRC = r'''
open Rv64mc.Model LeanVM.Protocol.Verifier

def rE (e : LeanVM.Parameters.E) : String := let l := limbs e; s!"{l.1.toNat},{l.2.toNat}"
def rForm (f : Form) : String :=
  "[" ++ ",".intercalate (f.terms.map fun t => "(" ++ ",".intercalate (t.1.map toString) ++ ";" ++ rE t.2 ++ ")") ++
    "]"
def rForms (fs : List Form) : String := "{" ++ ",".intercalate (fs.map rForm) ++ "}"
def rFlushes (f : Flushes) : String :=
  ",".intercalate (f.push.map rForms) ++ "|" ++ ",".intercalate (f.pull.map rForms)

def dNat : List Nat → Nat × List Nat
  | x :: r => (x, r)
  | [] => (0, [])
partial def dMany {α : Type} [Inhabited α] (d : List Nat → α × List Nat) : Nat → List Nat → Array α →
    Array α × List Nat
  | 0, l, acc => (acc, l)
  | n + 1, l, acc => let (x, r) := d l; dMany d n r (acc.push x)
def dVec {α : Type} [Inhabited α] (d : List Nat → α × List Nat) (l : List Nat) : List α × List Nat :=
  let (n, r) := dNat l; let (a, r) := dMany d n r #[]; (a.toList, r)
def dTerm (l : List Nat) : (List Nat × LeanVM.Parameters.E) × List Nat :=
  let (mono, r) := dVec dNat l; let (c0, r) := dNat r; let (c1, r) := dNat r
  ((mono, ofLimbsW (BitVec.ofNat 64 c0, BitVec.ofNat 64 c1)), r)
instance : Inhabited Form := ⟨{}⟩
def dForm (l : List Nat) : Form × List Nat := let (ts, r) := dVec dTerm l; (⟨ts⟩, r)
def dForms (l : List Nat) : List Form × List Nat := dVec dForm l
def dFlushes (l : List Nat) : Flushes × List Nat :=
  let (p, r) := dVec dForms l; let (q, r) := dVec dForms r; (⟨p, q⟩, r)
def dOpt (l : List Nat) : Option Nat × List Nat :=
  match l with
  | 1 :: x :: r => (some x, r)
  | _ :: r => (none, r)
  | [] => (none, [])

def f (l : List Nat) : String :=
  match l with
  | 1 :: r =>
    let (fl, r) := dFlushes r; let (npc, r) := dForm r; let (nfp, _) := dForm r
    rFlushes (FlushesRust.stateDerived fl 0 1 npc nfp)
  | 2 :: r =>
    let (fl, r) := dFlushes r; let (pre, r) := dForms r; let (counter, r) := dForm r; let (count, r) := dNat r
    let (suffix, _) := dForms r
    rFlushes (FlushesRust.counted fl pre counter count suffix)
  | 3 :: r =>
    let (fl, r) := dFlushes r; let (count, r) := dNat r; let (opcode, r) := dNat r; let (ops, _) := dForms r
    rFlushes (FlushesRust.bytecode fl 0 count opcode ops)
  | 4 :: r =>
    let (fl, r) := dFlushes r; let (address, r) := dForm r; let (count, r) := dNat r; let (values, _) := dForms r
    rFlushes (FlushesRust.memory fl address count values)
  | 5 :: r =>
    let (fl, r) := dFlushes r; let (address, r) := dForm r; let (count, r) := dNat r; let (cols, _) := dVec dNat r
    rFlushes (FlushesRust.memoryCols fl address count cols)
  | 6 :: r =>
    let (lanes, r) := dNat r; let (flag, r) := dNat r; let (missing, r) := dOpt r; let (e, r) := dOpt r
    let (o, _) := dOpt r
    rForm (layoutLimbRust (e.map (lanes + ·)) (o.map (lanes + ·)) flag missing)
  | 7 :: op :: mul :: _ => rFlushes (flushesArithRust op (mul != 0))
  | _ => "bad"
'''


class FlushesBase(Contract):
    """The methods: `a0` the `&mut Flushes`, owned buffers (`flushesBufs`) and consumed blocks; post `FlushesPost`."""
    shape = 'alloc'
    stops = True
    model_imports = ('Rv64mc.Model.Layout',)
    model_src = MODEL_SRC
    sel = 0

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak (mutation `fl-stop-loose`: never)."""
        r = stop_exact(c, x, self.P(c), False)
        if r is None and 'fl-stop-loose' in MUT:
            return 'stop (mutation fl-stop-loose)'
        return r

    def args(self, c, live, own_pre):
        """The arguments beside the `Flushes`: (consumed blocks, kept blocks beside `ebs`, encoded arguments,
        peak's shape) or a failure string. `own_pre` is the `Flushes`' buffers, the part of `own` known so far."""
        raise NotImplementedError

    def pre(self, c):
        e, x = c.emu, c.regs
        live = live_blocks(c)
        a = x[10]
        if 'fl-hdr-heap' in MUT and not any(b[0] <= a and a + FL <= b[0] + b[1] for b in live):
            return 'Flushes header not in a heap block (mutation fl-hdr-heap)'
        try:
            fl, bs = read_flushes(e, a)
        except Bad as b:
            return 'FlushesAtH: %s' % b
        fb = flushes_bufs(e, a)
        ebs = msub(bs, fb)
        if ebs is None:
            return 'the buffers are not among the Flushes\' blocks'
        r = self.args(c, live, fb)
        if isinstance(r, str):
            return r
        consumed, moved, enc, shape, hdrs = r
        own = fb + consumed
        if len(set(own)) != len(own):
            return 'own not Nodup'
        if any(b not in live for b in own):
            return 'own not in use (HeapPre)'
        for p, n, what in [(a, FL, 'Flushes')] + hdrs:  # `HdrH` (`SrcH` for an empty suffix: no window)
            if n and not hdr_h(c, live, own, p, n):
                return 'HdrH %s' % what
        for b in ebs + moved:  # `KeptB`
            if b not in live or b in own or not apart(a, FL, b):
                return 'kept block %x+%d not in use, owned or on the header' % b
        c.pre_data = dict(fl=fl, own=own, kept=ebs + moved, live=live, enc=enc, shape=shape, consumed=consumed)
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        """`FlushesPost`: the `Flushes` read at `a0` (the value by the Model route), its blocks `bufs ++ kept` up to
        order, `bufs` new or recycled, the live set `bufs ++ live.diff own` up to order."""
        d = c.data
        try:
            fl, bs = read_flushes(c.emu, c.regs[10])
        except Bad as b:
            return 'FlushesAtH: %s' % b
        kept = d['kept']
        if 'fl-kept-own' in MUT:
            kept = []
        bufs = msub(bs, kept)
        if bufs is None:
            return 'a kept block is not the Flushes\''
        if 'fl-kept-own' in MUT and any(b in d['live'] and b not in d['own'] for b in bufs):
            return 'bufs not new or recycled (mutation fl-kept-own)'
        if any(b in d['live'] and b not in d['own'] for b in bufs):
            return 'bufs not new or recycled'
        rest = d['live'] if 'fl-live-keep' in MUT else [b for b in d['live'] if b not in d['own']]
        now = live_blocks(c)
        if sorted(now) != sorted(bufs + list(rest)):
            return 'live set is not bufs ++ live.diff own'
        c.result = (fl, bs)
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + (40 if 'fl-out-short' in MUT else FL)

    def own(self, c):
        if not c.data:
            return []
        if 'fl-own-noconsume' in MUT:
            return [b for b in c.data['own'] if b not in c.data['consumed']]
        return c.data['own']

    def bufs(self, c, r):
        # The Flushes' blocks allocated during the call (an owned block freed, then reallocated at its address and
        # size, is new although it was in `live`: the Lean post's `b ∉ live ∨ b ∈ own`).
        out = [b for b in read_flushes(c.emu, c.regs[10])[1] if c.cap.live[b[0]][1] >= c.f.seq0]
        return out[:-1] if 'fl-bufs-drop' in MUT and out else out

    def P(self, c):
        fl = c.data['fl']
        return self.peak(len(fl[0]), len(fl[1]), c.data['shape'])

    D = P

    def site(self, c):
        return 'flushes %s' % c.region(c.regs[10], FL)

    def model_args(self, c, r):
        return tuple([self.sel] + enc_flushes(c.data['fl']) + c.data['enc'])

    def model_want(self, c, r):
        res = getattr(c, 'result', None)
        return 'unchecked' if res is None else r_flushes(res[0])


def form_arg(c, reg):
    """The `Form` at `reg`: its value and blocks (its header's `HdrH` is checked with the whole `own`)."""
    a = c.regs[reg]
    try:
        g, gbs = read_form(c.emu, a)
    except Bad as b:
        return 'FormAtH a%d: %s' % (reg - 10, b)
    return g, gbs


class StateDerivedC(FlushesBase):
    name = 'StateDerivedC'
    modules = ('Verifier.Layout.Flushes.StateDerived',)
    sel = 1

    def args(self, c, live, fb):
        out, blocks = [], []
        for reg in (11, 12):
            r = form_arg(c, reg)
            if isinstance(r, str):
                return r
            out.append(r[0])
            blocks += r[1]
        hdrs = [(c.regs[11], FORM, 'npc'), (c.regs[12], FORM, 'nfp')]
        return [], blocks, enc_form(out[0]) + enc_form(out[1]), None, hdrs

    def peak(self, lp, lq, shape):
        return state_derived_p(lp, lq)


class CountedC(FlushesBase):
    name = 'CountedC'
    modules = ('Verifier.Layout.Flushes.Counted',)
    sel = 2

    def args(self, c, live, fb):
        e, x = c.emu, c.regs
        r = form_arg(c, 12)
        if isinstance(r, str):
            return r
        counter, cbs = r
        own = fb + cbs
        n = x[15]
        if n > 1 << 16:
            return 'suffix length %d' % n
        try:
            pre, pbs = read_slice(e, x[11], 2)
            suffix, sbs = read_slice(e, x[14], n)
        except Bad as b:
            return 'FormSliceAtH: %s' % b
        if any(b not in live or b in own for b in pbs + sbs):
            return 'prefix or suffix blocks not in use or owned'
        hdrs = [(x[11], 2 * FORM, 'prefix'), (x[12], FORM, 'counter'), (x[14], FORM * n, 'suffix')]
        enc = enc_forms(pre) + enc_form(counter) + [x[13]] + enc_forms(suffix)
        return cbs, [], enc, (pre, counter, suffix), hdrs

    def peak(self, lp, lq, shape):
        pre, counter, suffix = shape
        return counted_p(lp, lq, pre, counter, suffix)


class BytecodeFC(FlushesBase):
    name = 'BytecodeFC'
    modules = ('Verifier.Layout.Flushes.Bytecode',)
    sel = 3

    def args(self, c, live, fb):
        x = c.regs
        try:
            ops, obs = read_forms(c.emu, x[13])
        except Bad as b:
            return 'FormsAtH operands: %s' % b
        return obs, [], [x[11], x[12]] + enc_forms(ops), ops, [(x[13], FORM, 'operands')]

    def peak(self, lp, lq, ops):
        return bytecode_p(lp, lq, ops)


class MemoryC(FlushesBase):
    name = 'MemoryC'
    modules = ('Verifier.Layout.Flushes.Memory',)
    sel = 4

    def args(self, c, live, fb):
        e, x = c.emu, c.regs
        r = form_arg(c, 11)
        if isinstance(r, str):
            return r
        address, abs_ = r
        own = fb + abs_
        try:
            values, vbs = read_slice(e, x[13], 2)
        except Bad as b:
            return 'FormSliceAtH values: %s' % b
        if any(b not in live or b in own for b in vbs):
            return 'values blocks not in use or owned'
        hdrs = [(x[11], FORM, 'address'), (x[13], 2 * FORM, 'values')]
        return abs_, [], enc_form(address) + [x[12]] + enc_forms(values), (address, values), hdrs

    def peak(self, lp, lq, shape):
        return memory_p(lp, lq, *shape)


class MemoryColsC(FlushesBase):
    name = 'MemoryColsC'
    modules = ('Verifier.Layout.Flushes.MemoryCols',)
    sel = 5

    def args(self, c, live, fb):
        e, x = c.emu, c.regs
        r = form_arg(c, 11)
        if isinstance(r, str):
            return r
        address, abs_ = r
        n, p = x[14], x[13]
        if not 1 <= n <= 1 << 16:
            return 'columns length %d' % n
        if 'fl-cols-stack' in MUT:
            if not c.sp <= p:
                return 'columns not on the caller stack (mutation fl-cols-stack)'
        elif not (STATIC <= p and p + 8 * n <= ALLOC and p % 8 == 0):  # `DataWords`: the image's static data
            return 'columns not in the static data'
        cols = [e.peek(p + 8 * k) for k in range(n)]
        return abs_, [], enc_form(address) + [x[12]] + [n] + cols, (address, cols), [(x[11], FORM, 'address')]

    def peak(self, lp, lq, shape):
        return memory_cols_p(lp, lq, *shape)


class Closure3C(Contract):
    """`flushes_keccak::{closure#3}`: `a0` the slot, `a1` the environment, `e` in `a2`, `a3`, `o` in `a4`, `a5`."""
    name = 'Closure3C'
    modules = ('Verifier.Layout.FlushesKeccak.Closure3',)
    shape = 'alloc'
    stops = True
    model_imports = ('Rv64mc.Model.Layout',)
    model_src = MODEL_SRC

    def stop(self, c, x, mem):
        r = stop_exact(c, x, self.P(c), False)
        if r is None and 'fl-stop-loose' in MUT:
            return 'stop (mutation fl-stop-loose)'
        return r

    def pre(self, c):
        """`Closure3Pre`: `own = []`, `HdrH` slot, `LimbEnvH` (each pointer under `HdrH`, the words), `OptRegH` of
        `e` and `o` (tag 0 or 1, a `None`'s payload free), the bounds."""
        e, x = c.emu, c.regs
        live = live_blocks(c)
        if 'fl-hdr-heap' in MUT and not any(b[0] <= x[10] and x[10] + FORM <= b[0] + b[1] for b in live):
            return 'slot not in a heap block (mutation fl-hdr-heap)'
        if not hdr_h(c, live, [], x[10], FORM):
            return 'HdrH slot'
        env = x[11]
        if not hdr_h(c, live, [], env, 24):
            return 'HdrH env'
        pl, pf, pm = e.peek(env), e.peek(env + 8), e.peek(env + 16)
        if not hdr_h(c, live, [], pl, 8) or not hdr_h(c, live, [], pf, 8) or not hdr_h(c, live, [], pm, 16):
            return 'HdrH env pointers'
        pv = e.peek(pl)
        if not hdr_h(c, live, [], pv, 8):
            return 'HdrH lanes'
        lanes, flag, mt, mv = e.peek(pv), e.peek(pf), e.peek(pm), e.peek(pm + 8)
        if mt not in (0, 1) or x[12] not in (0, 1) or x[14] not in (0, 1):
            return 'an Option tag is not 0 or 1'
        if 'fl-c3-payload' in MUT and ((mt == 0 and mv) or (x[12] == 0 and x[13]) or (x[14] == 0 and x[15])):
            return 'a None payload is not zero (mutation fl-c3-payload)'
        missing = mv if mt else None
        ev = x[13] if x[12] else None
        ov = x[15] if x[14] else None
        if any(v is not None and lanes + v >= 1 << 64 for v in (ev, ov)):
            return 'lane bound'
        lane = lambda v: None if v is None else lanes + v
        a = lane(ev) if ev is not None else missing
        b = lane(ov) if ov is not None else missing
        c.pre_data = dict(live=live, enc=[6, lanes, flag] + enc_opt(missing) + enc_opt(ev) + enc_opt(ov), ab=(a, b))
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        """`FreshForm`: the `Form` read at the slot (the value by the Model route), its blocks fresh."""
        try:
            g, bs = read_form(c.emu, c.regs[10])
        except Bad as b:
            return 'FormAtH: %s' % b
        if len(set(bs)) != len(bs) or any(b in c.data['live'] for b in bs):
            return 'bufs not fresh'
        if sorted(live_blocks(c)) != sorted(bs + list(c.data['live'])):
            return 'live set is not bufs ++ live'
        c.result = (g, bs)
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + FORM

    def bufs(self, c, r):
        out = read_form(c.emu, c.regs[10])[1]
        return out[:-1] if 'fl-bufs-drop' in MUT and out else out

    def P(self, c):
        return closure3_p(*c.data['ab'])

    D = P

    def site(self, c):
        return 'slot %s env %s' % (c.region(c.regs[10], FORM), c.region(c.regs[11], 24))

    def model_args(self, c, r):
        return tuple(c.data['enc'])

    def model_want(self, c, r):
        res = getattr(c, 'result', None)
        if res is None:
            return 'unchecked'
        g = res[0]
        if 'fl-value' in MUT and g:
            (m, cc), rest = g[0], g[1:]
            g = ((m, (cc[0] ^ 1, cc[1])),) + tuple(rest)
        return r_form(g)


class FlushesArithC(Contract):
    """`flushes_arith(opcode, multiply)`: `a0` the slot (48 bytes), `a1` the opcode, `a2` multiply."""
    name = 'FlushesArithC'
    modules = ('Verifier.Layout.FlushesArith',)
    shape = 'alloc'
    stops = True
    model_imports = ('Rv64mc.Model.Layout',)
    model_src = MODEL_SRC

    def stop(self, c, x, mem):
        r = stop_exact(c, x, self.P(c), False)
        if r is None and 'fl-stop-loose' in MUT:
            return 'stop (mutation fl-stop-loose)'
        return r

    def pre(self, c):
        live = live_blocks(c)
        a = c.regs[10]
        if 'fl-hdr-heap' in MUT and not any(b[0] <= a and a + FL <= b[0] + b[1] for b in live):
            return 'slot not in a heap block (mutation fl-hdr-heap)'
        if not hdr_h(c, live, [], a, FL):
            return 'HdrH slot'
        c.pre_data = dict(live=live)
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        try:
            fl, bs = read_flushes(c.emu, c.regs[10])
        except Bad as b:
            return 'FlushesAtH: %s' % b
        if len(set(bs)) != len(bs) or any(b in c.data['live'] for b in bs):
            return 'bufs not fresh'
        if sorted(live_blocks(c)) != sorted(bs + list(c.data['live'])):
            return 'live set is not bufs ++ live'
        c.result = (fl, bs)
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + (40 if 'fl-out-short' in MUT else FL)

    def bufs(self, c, r):
        out = read_flushes(c.emu, c.regs[10])[1]
        return out[:-1] if 'fl-bufs-drop' in MUT and out else out

    def P(self, c):
        return flushes_arith_p(c.regs[12] != 0)

    D = P

    def site(self, c):
        return 'slot %s op %d mul %d' % (c.region(c.regs[10], FL), c.regs[11], c.regs[12])

    def model_args(self, c, r):
        return (7, c.regs[11], 1 if c.regs[12] else 0)

    def model_want(self, c, r):
        res = getattr(c, 'result', None)
        return 'unchecked' if res is None else r_flushes(res[0])


ALL = [StateDerivedC(), CountedC(), BytecodeFC(), MemoryC(), MemoryColsC(), Closure3C(), FlushesArithC()]
