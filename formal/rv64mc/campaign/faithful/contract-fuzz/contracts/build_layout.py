# Wave L1b's `BuildLayoutC` (`ProofF/Shared/Contracts/Layout.lean`): `verifier::layout::build_layout(bytecode,
# log_memory, table_rows) -> Result<Layout, VerifierError>`, the slot in `a0`, the `&Bytecode` in `a1`, `log_memory`
# in `a2`, the rows' slice in `a3`, `a4`. Each conjunct of the Lean `BuildLayoutPre` and `BuildLayoutPost` is checked
# here (`pre`, `post`); the value is the Model's, `buildLayoutRust`, through the Model route (`model_src`, the layout
# read from memory rendered as the Lean `f` renders the Model's), and its `none` case also by `model_none`, a port of
# `buildLayoutRust`'s guards. `MUT` names a deliberate mutation (`MUTATIONS`). An `Err` past the guards is accepted
# only at a call where `fuzz_build_layout.py`'s mode `errpast` cleared an offset's tag (`c.inj`): the placements'
# exits, off the Model, so that mode skips the Model route. Standard library only.
from llff import align_size
from contracts.common import Contract, MUT, STACKTOP, stop_exact
from contracts.layout import Bad, read_vec, read_forms, read_usizes, live_blocks, hdr_h, apart

ERR_TAG = (1 << 64) - 1          # `buildLayoutErrTag`: `Err`'s niche in the first word (`Layout.tables`' capacity)
ERR_PLACEMENT = 0x1c             # `VerifierError::CommittedSize`: the placements' `Err` code (`0x80026804`)
ERR_VARIANTS = 31                # `errVariants`: `ErrWordOk`'s bound on the word after `Err`'s tag
LAYOUT, BYTECODE, ROWS = 192, 64, 6
P_CONST = 1 << 22                # `buildLayoutP`
MUTATIONS = {
    'bl-P-low': 'the peak and drift lowered to 2^17, below what the call allocates: the peak and drift checks',
    'bl-P-net': 'the peak and drift lowered to 129792, the net growth of a call: the peak check',
    'bl-logmem': 'the layout\'s log_memory read one higher: the value (Model route)',
    'bl-heights': 'the last table height read one higher: the value (Model route)',
    'bl-placement': 'the first placement\'s index read one higher: the value (Model route)',
    'bl-coord': 'a term of the first push block\'s first coordinate read with its coefficient flipped: the value',
    'bl-bc': 'the bytecode pointer expected one word further: the LayoutAtH bytecode conjunct',
    'bl-bufs-drop': 'the layout\'s last owned block left out of bs: the heap post (returned blocks are bs)',
    'bl-bufs-dup': 'the layout\'s first owned block listed twice in bs: the Nodup of the live set\'s Perm',
    'bl-errtag': 'Err\'s tag expected to be 2^64 - 2: the Err branch',
    'bl-errword': 'ErrWordOk\'s bound lowered to 1, below both guard codes (1, 0xf): the Err word conjunct',
    'bl-none-flip': 'the Model\'s guards read with log_memory\'s bound 29: the two-sidedness',
    'bl-rows7': 'the Pre asks seven rows: every call fails Pre',
    'bl-apart': 'the Pre asks the rows above the slot: the apartness conjunct',
    'bl-stop-loose': 'the stop accepted only with Room: every allocator stop fails',
    'bl-errpast-code': 'mode errpast: word 1 expected to be the guards\' code 0xf: the placements\' Err code',
    'bl-errpast-strict': 'mode errpast: the injected Err refused as in the honest modes: the Err branch\'s gate',
    'bl-frame-below': 'the write set loses the stack below the entry sp (callees\' writes into the frame): the frame',
    'bl-frame-caller': 'a write into the caller\'s frame just above the slot, outside Out, at the entry: the frame',
    'bl-saves': 'the saved s1 (sp + 0x228) flipped in the frame at 0x800267b0: the callee-saved registers',
    'bl-sret': 'the saved sret (sp + 0x18) moved 8 bytes up at 0x800267b0: the frame and the post',
}


def model_none(n, lm, rows):
    """`buildLayoutRust n lm rows = none` by its guards (`log2StrictRust`, the size checks). Past the guards the
    Model is `some` (every column but a q_keccak slot and an output lane has an offset), so `post` refuses an `Err`
    there, but for mode `errpast`'s injected one (`c.inj`); the Model route checks the placements' `mapM` too."""
    if n == 0 or n & (n - 1) or n >= 1 << 64:
        return True
    log = n.bit_length() - 1
    top = 29 if 'bl-none-flip' in MUT else 30
    return not (1 <= lm <= top and all(r <= 1 << 30 for r in rows) and 4 <= log <= 34)


# ---- reading a `Layout` (`Shared/Repr/Layout.lean`'s `LayoutAtH`) ----
def read_e(e, a):
    return (e.peek(a), e.peek(a + 8)), []


def read_table(e, a):
    """`TableAtH`: opcode at 72, the padding `Vec<E>` at 0, the flushes at 24 (push at +0, pull at +24)."""
    pad, b1 = read_vec(e, a, 16, read_e)
    push, bp = read_vec(e, a + 24, 24, read_forms)
    pull, bl = read_vec(e, a + 48, 24, read_forms)
    return (e.peek(a + 72), pad, push, pull), b1 + bp + bl


def read_bb(e, a):
    """`BusBlockAtH`: log_rows at 24, rows at 32, owner at 40, the coordinates' `Vec<Form>` at 0."""
    co, bs = read_forms(e, a)
    return (e.peek(a + 24), e.peek(a + 32), e.peek(a + 40), co), bs


def read_opt_pl(e, a):
    """`OptPlacementAtH`: tag 0 `None`, tag 1 `Some` with variables at 8, index at 16; any other tag fails."""
    t = e.peek(a)
    if t == 0:
        return None, []
    if t == 1:
        return (e.peek(a + 8), e.peek(a + 16)), []
    raise Bad('placement tag %d at %x' % (t, a))


def read_layout(e, a):
    """The layout's value and its blocks `bs = bt ++ bp ++ bl ++ bc' ++ bpl ++ bh` (`LayoutAtH`)."""
    tabs, bt = read_vec(e, a + 0, 80, read_table)
    push, bp = read_vec(e, a + 24, 48, read_bb)
    pull, bl = read_vec(e, a + 48, 48, read_bb)
    cnt, bc = read_vec(e, a + 72, 48, read_bb)
    pls, bpl = read_vec(e, a + 96, 24, read_opt_pl)
    hs, bh = read_usizes(e, a + 120)
    words = tuple(e.peek(a + o) for o in (152, 160, 168, 176, 184))
    return dict(words=words, bc=e.peek(a + 144), tables=tabs, push=push, pull=pull, count=cnt, pls=pls,
                heights=hs), bt + bp + bl + bc + bpl + bh


# ---- rendering, as the Lean `f` of `model_src` renders the Model's `LayoutRust` ----
def r_e(c):
    return '%d,%d' % c


def r_form(f):
    return '[' + ','.join('(' + ','.join(str(x) for x in m) + ';' + r_e(c) + ')' for m, c in f) + ']'


def r_forms(fs):
    return '{' + ','.join(r_form(f) for f in fs) + '}'


def r_table(t):
    op, pad, push, pull = t
    return ('T%d|' % op + ','.join(r_e(c) for c in pad) + '|' + ','.join(r_forms(x) for x in push) + '|' +
            ','.join(r_forms(x) for x in pull))


def r_bb(b):
    return 'B%d,%d,%d' % b[:3] + r_forms(b[3])


def r_pl(p):
    return 'N' if p is None else 'P%d,%d' % p


def render(L):
    w = L['words']
    return ('L%d,%d,%d,%d,%d#' % w + ';'.join(r_table(t) for t in L['tables']) + '#' +
            ';'.join(r_bb(b) for b in L['push']) + '#' + ';'.join(r_bb(b) for b in L['pull']) + '#' +
            ';'.join(r_bb(b) for b in L['count']) + '#' + ','.join(r_pl(p) for p in L['pls']) + '#' +
            ','.join(str(h) for h in L['heights']))


def mutate_value(L):
    if 'bl-logmem' in MUT:
        L['words'] = (L['words'][0] + 1,) + L['words'][1:]
    if 'bl-heights' in MUT and L['heights']:
        L['heights'] = L['heights'][:-1] + [L['heights'][-1] + 1]
    if 'bl-placement' in MUT:
        k = next((i for i, p in enumerate(L['pls']) if p is not None), None)
        if k is not None:
            L['pls'] = L['pls'][:k] + [(L['pls'][k][0], L['pls'][k][1] + 1)] + L['pls'][k + 1:]
    if 'bl-coord' in MUT and L['push'] and L['push'][0][3] and L['push'][0][3][0]:
        b = L['push'][0]
        co = list(b[3])
        f0 = list(co[0])
        m, cc = f0[0]
        f0[0] = (m, (cc[0] ^ 1, cc[1]))
        co[0] = tuple(f0)
        L['push'] = [b[:3] + (co,)] + L['push'][1:]

MODEL_SRC = r'''
open Rv64mc.Model LeanVM.Protocol.Verifier

def rE (e : LeanVM.Parameters.E) : String := let l := limbs e; s!"{l.1.toNat},{l.2.toNat}"
def rForm (f : Form) : String :=
  "[" ++ ",".intercalate (f.terms.map fun t => "(" ++ ",".intercalate (t.1.map toString) ++ ";" ++ rE t.2 ++ ")") ++
    "]"
def rForms (fs : List Form) : String := "{" ++ ",".intercalate (fs.map rForm) ++ "}"
def rTable (t : TableRust) : String :=
  s!"T{t.opcode}|" ++ ",".intercalate (t.padding.map rE) ++ "|" ++ ",".intercalate (t.flushes.push.map rForms) ++
    "|" ++ ",".intercalate (t.flushes.pull.map rForms)
def rBB (b : BusBlock) : String := s!"B{b.logRows},{b.rows},{b.owner}" ++ rForms b.coordinates
def rPl : Option PlacementRust → String
  | none => "N"
  | some p => s!"P{p.variableCount},{p.index.toNat}"
def rLayout (l : LayoutRust) : String :=
  s!"L{l.logMemory},{l.logBytecode},{l.stackLog},{l.keccak.logSteps},{l.keccak.depth}#" ++
    ";".intercalate (l.tables.map rTable) ++ "#" ++ ";".intercalate (l.push.map rBB) ++ "#" ++
    ";".intercalate (l.pull.map rBB) ++ "#" ++ ";".intercalate (l.count.map rBB) ++ "#" ++
    ",".intercalate (l.placements.map rPl) ++ "#" ++ ",".intercalate (l.tableLogHeights.map toString)

def f (xs : List Nat) : String :=
  match xs with
  | n :: lm :: rows => match buildLayoutRust n (BitVec.ofNat 64 lm) (rows.map (BitVec.ofNat 64)) with
    | some l => rLayout l
    | none => "none"
  | _ => "bad"
'''


class BuildLayoutC(Contract):
    """`BuildLayoutC`: Pre `BuildLayoutPre`, Post `BuildLayoutPost`, Out the slot, peak and drift `buildLayoutP`,
    stop `HeapStop`."""
    name = 'BuildLayoutC'
    modules = ('Verifier.Layout.BuildLayout',)
    shape = 'alloc'
    stops = True
    model_imports = ('Rv64mc.Model.Layout',)
    model_src = MODEL_SRC

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak (mutation `bl-stop-loose`: never)."""
        r = stop_exact(c, x, self.P(c), False)
        if r is None and 'bl-stop-loose' in MUT:
            return 'stop (mutation bl-stop-loose)'
        return r

    def pre(self, c):
        """`BuildLayoutPre`: `own = []` (`own` below), `HdrH` of the slot (192 bytes), the bytecode (64) and the rows
        (`8 |rows|`), `a4 = |rows|`, `|rows| = 6`, `WordsAt` of the rows (read here), the slot apart from the
        bytecode and from the rows."""
        e, x = c.emu, c.regs
        live = live_blocks(c)
        n = x[14]
        if n != (7 if 'bl-rows7' in MUT else ROWS):
            return 'rows.length %d' % n
        if not hdr_h(c, live, [], x[10], LAYOUT):
            return 'HdrH slot'
        if not hdr_h(c, live, [], x[11], BYTECODE):
            return 'HdrH bytecode'
        if not hdr_h(c, live, [], x[13], 8 * n):
            return 'HdrH rows'
        if not apart(x[10], LAYOUT, (x[11], BYTECODE)):
            return 'slot meets bytecode'
        if 'bl-apart' in MUT:
            if not x[10] + LAYOUT <= x[13]:
                return 'rows not above the slot (mutation bl-apart)'
        elif not apart(x[10], LAYOUT, (x[13], 8 * n)):
            return 'slot meets rows'
        rows = [e.peek(x[13] + 8 * k) for k in range(n)]
        c.pre_data = (e.peek(x[11] + 24), x[12], rows, live)
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        """`BuildLayoutPost`: either the Model gives `l` and the slot holds `LayoutAtH … l a1 bs` with `bs` fresh,
        `live' ~ bs ++ live` (with the capture's heap check: the returned blocks are `bs`, no entry block freed),
        or the Model is `none`, the first word is `Err`'s tag, word 1 names a `VerifierError` variant (`ErrWordOk`)
        and `live' ~ live` (no block returned). At a call of mode `errpast` (`c.inj`): the tag and word 1 `= 0x1c`
        (the heap check gives `live' ~ live`), no Model."""
        nbc, lm, rows, live = c.data
        e, a = c.emu, c.regs[10]
        tag = e.peek(a)
        none = model_none(nbc, lm, rows)
        want_err = (ERR_TAG - 1) if 'bl-errtag' in MUT else ERR_TAG
        if getattr(c, 'inj', None) is not None:
            # Mode `errpast`: an offset's tag was cleared past the guards, so the code must take a placements' exit.
            c.result = None
            if none:
                return 'offset cleared at a call the guards refuse'
            if tag != want_err:
                return 'tag %x after clearing offsets[%d], want Err %x' % (tag, c.inj[1], want_err)
            code, want_code = e.peek(a + 8), 0xf if 'bl-errpast-code' in MUT else ERR_PLACEMENT
            if code != want_code:
                return 'Err code %x after clearing offsets[%d], want %x' % (code, c.inj[1], want_code)
            if 'bl-errpast-strict' in MUT:
                return 'Err where the Model guards pass (mutation bl-errpast-strict)'
            return None
        if tag == ERR_TAG:
            c.result = None
            if not none:
                return 'Err where the Model guards pass'
            if tag != want_err:
                return 'Err tag %x' % tag
            code = e.peek(a + 8)
            if code >= (1 if 'bl-errword' in MUT else ERR_VARIANTS):
                return 'Err word %d: ErrWordOk' % code
            return None
        if none:
            return 'Ok (tag %x) where the Model fails' % tag
        try:
            L, bs = read_layout(e, a)
        except Bad as b:
            return 'LayoutAtH: %s' % b
        mutate_value(L)
        want_bc = c.regs[11] + (8 if 'bl-bc' in MUT else 0)
        if L['bc'] != want_bc:
            return 'bytecode word %x, want %x' % (L['bc'], want_bc)
        if L['words'][4] != 12:
            return 'keccak depth %d' % L['words'][4]
        bs = self.mutate_bs(bs)
        if len(set(bs)) != len(bs):
            return 'bs not Nodup'
        if any(b in live for b in bs):
            return 'bs not fresh'
        c.result = (L, bs)
        return None

    def mutate_bs(self, bs):
        if 'bl-bufs-drop' in MUT and bs:
            return bs[:-1]
        if 'bl-bufs-dup' in MUT and bs:
            return bs + bs[:1]
        return bs

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + LAYOUT

    def own(self, c):
        return []

    def bufs(self, c, r):
        res = getattr(c, 'result', None)
        return [] if res is None else res[1]

    def P(self, c):
        if 'bl-P-low' in MUT:
            return 1 << 17
        if 'bl-P-net' in MUT:
            return 129792
        return P_CONST

    D = P

    def site(self, c):
        x = c.regs
        return 'slot %s bytecode %s rows %s' % (c.region(x[10], LAYOUT), c.region(x[11], BYTECODE),
                                                c.region(x[13], 8 * ROWS))

    def model_args(self, c, r):
        nbc, lm, rows, _ = c.data
        return tuple([nbc, lm] + rows)

    def model_want(self, c, r):
        res = getattr(c, 'result', 'unset')
        if res == 'unset':
            return 'unchecked'
        return 'none' if res is None else render(res[0])
