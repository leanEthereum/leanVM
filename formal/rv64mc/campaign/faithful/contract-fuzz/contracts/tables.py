# Wave L3's `TablesC` (`ProofF/Shared/Contracts/Layout.lean`): `verifier::layout::tables() -> Vec<Table>`, the slot
# in `a0`, no other argument. Each conjunct of the Lean `TablesPre` and `TablesPost` is checked here (`pre`, `post`,
# with the capture's heap check for the live set); the value is the Model's constant `tablesRust`, through the Model
# route (`MODEL_SRC`, the `Vec<Table>` read from memory rendered as the Lean `f` renders the Model's, with
# `contracts/build_layout.py`'s renderers). `MUT` names a deliberate mutation (`MUTATIONS`). Standard library only.
from contracts.common import Contract, MUT, stop_exact
from contracts.layout import Bad, read_vec, live_blocks, hdr_h
from contracts.build_layout import read_table, r_table

VEC = 24                         # `GenF.Layouts.Vec.byteSize`, the slot (`Out`)
TABLE = 80                       # `GenF.Layouts.Table.byteSize`
P_CONST = 1 << 18                # `tablesP`
MUTATIONS = {
    'tb-P-low': 'the peak and drift lowered to 2^15, below what the call allocates: the peak and drift checks',
    'tb-P-charge': 'the peak and drift lowered to 2^16, above the peak but below the charge: the charge check only',
    'tb-value': 'the second table\'s opcode read one higher: the value (Model route)',
    'tb-pad': 'the KECCAK padding\'s last element read with its low limb flipped: the value (Model route)',
    'tb-bufs-drop': 'the result\'s last owned block left out of bs: the heap post (returned blocks are bs)',
    'tb-bs-stale': 'a block in use at entry added to bs: bs fresh (and the returned blocks)',
    'tb-pre-heap': 'the Pre asks the slot inside a heap block: every call fails Pre (the slot is on the caller stack)',
    'tb-out-short': 'Out is the slot\'s first 16 bytes: the frame (the code writes the length at +16)',
    'tb-stop-loose': 'the stop accepted only with Room: every allocator stop fails',
}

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

def f (_ : List Nat) : String := ";".intercalate (tablesRust.map rTable)
'''


def mutate_value(ts):
    ts = list(ts)
    if 'tb-value' in MUT and len(ts) > 1:
        op, pad, push, pull = ts[1]
        ts[1] = (op + 1, pad, push, pull)
    if 'tb-pad' in MUT and ts and ts[-1][1]:
        op, pad, push, pull = ts[-1]
        ts[-1] = (op, pad[:-1] + [(pad[-1][0] ^ 1, pad[-1][1])], push, pull)
    return ts


class TablesC(Contract):
    """`TablesC`: Pre `TablesPre`, Post `TablesPost`, Out the slot's 24 bytes, peak and drift `tablesP`, stop
    `HeapStop`."""
    name = 'TablesC'
    modules = ('Verifier.Layout.Tables',)
    shape = 'alloc'
    stops = True
    model_imports = ('Rv64mc.Model.Layout',)
    model_src = MODEL_SRC

    def stop(self, c, x, mem):
        """`HeapStop`: `a0 = 2` only without `Room` at the peak (mutation `tb-stop-loose`: never)."""
        r = stop_exact(c, x, self.P(c), False)
        if r is None and 'tb-stop-loose' in MUT:
            return 'stop (mutation tb-stop-loose)'
        return r

    def pre(self, c):
        """`TablesPre`: `own = []` (`own` below) and `HdrH live [] sp a0 24`."""
        live = live_blocks(c)
        a = c.regs[10]
        if 'tb-pre-heap' in MUT:
            if not any(b[0] <= a and a + VEC <= b[0] + b[1] for b in live):
                return 'slot not in a heap block (mutation tb-pre-heap)'
        if not hdr_h(c, live, [], a, VEC):
            return 'HdrH slot'
        c.pre_data = live
        return None

    def snap(self, c):
        return c.pre_data

    def post(self, c, r):
        """`TablesPost`: `VecAtH 80 TableAtH m' a0 tablesRust bs` (every header word and every element read here,
        the value by the Model route, the blocks `bs` in `VecAtH`'s order), `bs` fresh, and with the capture's heap
        check (the returned blocks are `bs`, no entry block freed) `live' ~ bs ++ live`."""
        live = c.data
        try:
            ts, bs = read_vec(c.emu, c.regs[10], TABLE, read_table)
        except Bad as b:
            return 'VecAtH: %s' % b
        ts = mutate_value(ts)
        if 'tb-bufs-drop' in MUT and bs:
            bs = bs[:-1]
        if 'tb-bs-stale' in MUT and live:
            bs = bs + [sorted(live)[0]]
        if len(set(bs)) != len(bs):
            return 'bs not Nodup'
        if any(b in live for b in bs):
            return 'bs not fresh'
        c.result = (ts, bs)
        return None

    def out(self, c, a):
        return c.regs[10] <= a < c.regs[10] + (16 if 'tb-out-short' in MUT else VEC)

    def own(self, c):
        return []

    def bufs(self, c, r):
        res = getattr(c, 'result', None)
        return [] if res is None else res[1]

    def P(self, c):
        return 1 << 15 if 'tb-P-low' in MUT else 1 << 16 if 'tb-P-charge' in MUT else P_CONST

    D = P

    def site(self, c):
        return 'slot %s' % c.region(c.regs[10], VEC)

    def model_args(self, c, r):
        return (0,)

    def model_want(self, c, r):
        res = getattr(c, 'result', None)
        if res is None:
            return 'unchecked'
        return ';'.join(r_table(t) for t in res[0])
