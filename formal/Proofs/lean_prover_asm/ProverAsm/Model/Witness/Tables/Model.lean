module

public import Spec.Prover.Witness

/-!
# The instruction tables' fill, as the Rust fills

`crates/prover/lean_vm_core/src/tables.rs`: each opcode table (`Table`, in the order of `tables()`)
writes its committed columns from the trace (`cpu::trace`'s rows, which carry a step's `pc` and
`fp` as indices and its access counts as exponents), the final memory image, the program and, for
`KECCAK`, the committed input lanes (`q_keccak`'s first slots).

`FillCtx::runs` (`runs`) walks the table's height in blocks of `RUN = 32` rows: each block starts
from the padding row repeated, the table's closure writes the block's trace rows into it, column
by column, and the block is streamed into each column's window; a column with no window (a
`KECCAK` input lane, which `q_keccak` holds) is not written. `FillCtx::cols` (`colsBlock`) is the
closure of one row at a time; `JUMP` inverts its conditions in one batched inversion per block
(`jumpBlock`), `KECCAK` permutes the block's inputs together (`keccakBlock`).

Modeling choices:
* A `u32` field is a `Nat`; `fp + o` wraps at `2^32` (`addU32`), as the release build's `+` does.
* `Rows::get` is array indexing (its chunks are `cpu::trace`'s); the memory is `Memory::word`, a
  function of the cell index.
* `FillCtx::g_at` reads `gpow` or computes `g^i` (`isa::g_pow`, here `g ^ i`).
* An `unreachable!` (a row whose `pc` holds another opcode) gives zero operands; an `assert!` of
  `runs` is a hypothesis of the theorems.
* `keccak_f_many` is `keccakF1600` on each of the block's inputs; `verifier::keccak::output_words`
  and `input_words` are the specification's `outputWords` and `inputWords`, and
  `KeccakFlags::word` is `keccakFlagWord`'s lane.

`parallel::for_each_chunk` over the blocks is the sequential loop over them in order (`runs`):
block `b` writes rows `32 b` to `32 b + 31` of each window, disjoint from every other block's, and
reads only the shared context.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Prover
open LeanVM.Protocol.Verifier

/-! ## The trace and the program -/

/-- `Xrow`: an `XOR` or `MUL` row, its counts `ra`, `rb`, `rc` and its pc's `bytecode_read`. -/
structure Xrow where
  pc : Nat
  fp : Nat
  ra : Nat
  rb : Nat
  rc : Nat
  bytecodeRead : Nat
  deriving Inhabited

/-- `Srow`: a `SET` row. -/
structure Srow where
  pc : Nat
  fp : Nat
  r : Nat
  bytecodeRead : Nat
  deriving Inhabited

/-- `Drow`: a `DEREF` row. -/
structure Drow where
  pc : Nat
  fp : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  bytecodeRead : Nat
  deriving Inhabited

/-- `Jrow`: a `JUMP` row. -/
structure Jrow where
  pc : Nat
  fp : Nat
  rc : Nat
  rd : Nat
  rf : Nat
  bytecodeRead : Nat
  deriving Inhabited

/-- `Krow`: a `KECCAK` row, its counts in flush order (`ROW_CELLS`, `keccakCounts`), the read limb
with no lane `fill`, and a placed write's `[fill_b, part_b, part_a, fill_a]`. -/
structure Krow where
  pc : Nat
  fp : Nat
  r : Array Nat
  bytecodeRead : Nat
  fill : UInt64
  placed : Array UInt64
  deriving Inhabited

/-- `Trace`: the rows of each table, in order. -/
structure Trace where
  xor : Array Xrow
  mul : Array Xrow
  set : Array Srow
  deref : Array Drow
  jump : Array Jrow
  keccak : Array Krow

/-- `isa::Op`: an instruction, its operands as offsets (`o = g^offset`). -/
inductive Op where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (k : E)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode)
  | jump (oc od of : Nat)
  | keccak (m : Fin 4 → Nat) (tail b8 cap out : Nat) (x : Fin 2 → Nat) (flags : KeccakFlags)
  deriving Inhabited

/-- The instruction an `Op` is: each offset `o` the operand `g^o`. -/
def Op.toIns : Op → LeanIsaInstruction
  | .xor a b c => .xor (g ^ a) (g ^ b) (g ^ c)
  | .mul a b c => .mulNative (g ^ a) (g ^ b) (g ^ c)
  | .set o k => .setConstant (g ^ o) k
  | .deref o1 o2 o3 mode => .deref (g ^ o1) (g ^ o2) (g ^ o3) mode
  | .jump oc od of => .jump (g ^ oc) (g ^ od) (g ^ of)
  | .keccak m tail b8 cap out x flags =>
    .keccak (fun i ↦ g ^ m i) (g ^ tail) (g ^ b8) (g ^ cap) (g ^ out) (fun i ↦ g ^ x i) flags

/-- `a + b` on `u32`, wrapping. -/
def addU32 (a b : Nat) : Nat := (a + b) % 2 ^ 32

/-! ## The fill context -/

/-- `FillCtx`: the trace, the memory (`Memory::word`), `g^0, g^1, …`, the program, the `KECCAK`
rows' input lanes (lane `l` of row `j` at `l·2^τ + j`), the table's height `2^τ` and its padding
row. -/
structure FillCtx where
  trace : Trace
  mem : Nat → E
  gpow : Array K
  prog : Array Op
  keccakInputs : Array K
  height : Nat
  padding : Array K

/-- `FillCtx::g_at`: `g^i`, from `gpow` or computed past it. -/
def FillCtx.gAt (ctx : FillCtx) (i : Nat) : K := ctx.gpow.getD i (g ^ i)

/-- `FillCtx::limbs`: the three limbs of the word in cell `addr`. -/
def FillCtx.limbs (ctx : FillCtx) (addr : Nat) : Array K :=
  let w := ctx.mem addr
  #[w.limb 0, w.limb 1, w.limb 2]

/-- `FillCtx::ternary_operands`: the offsets of an `XOR` or `MUL`. -/
def ternaryOperands : Op → Nat × Nat × Nat
  | .xor a b c | .mul a b c => (a, b, c)
  | _ => (0, 0, 0)

/-! ## The blocks of rows -/

/-- `RUN`: the rows a fill gathers before streaming them out. -/
def runRows : Nat := 32

/-- A block's buffer, `[[F64; RUN]; N]`: column `c`'s `RUN` cells. -/
abbrev Buf (N : Nat) : Type := Vector (Vector K runRows) N

/-- Row `j` of a buffer set to `row` (`column[j] = v` for each column and its value). -/
def setRow {N : Nat} (buf : Buf N) (j : Nat) (row : Array K) : Buf N :=
  Vector.ofFn fun c ↦ buf[c].setIfInBounds j (row.getD c 0)

/-- `FillCtx::cols`' closure: rows `start` to `start + len - 1`, each `row` of its index, written
into the block's buffer. -/
def colsBlock {N : Nat} (row : Nat → Array K) (start len : Nat) (buf : Buf N) : Buf N :=
  (List.range len).foldl (fun buf j ↦ setRow buf j (row (start + j))) buf

/-- `stream.copy_uninit(p.add(start), &column[..len])`: a column's first `len` cells into its
window from row `start`. -/
def writeWindow (w : Array K) (start len : Nat) (col : Vector K runRows) : Array K :=
  (List.range len).foldl (fun w j ↦ w.setIfInBounds (start + j) (col[j]?.getD 0)) w

/-- One block of `runs`: block `b`'s rows, the padding row's but for the trace rows it holds, which
`f start len` writes, streamed into every window. -/
def fillBlock {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) (b : Nat) : Array (Array K) :=
  let start := b * runRows
  let len := min runRows (n - start)
  let buf := if start < nRows then f start (min len (nRows - start)) padding else padding
  out.mapFinIdx fun c w _ ↦
    if w.isEmpty then w else writeWindow w start len (buf[c]?.getD (Vector.replicate _ 0))

/-- **`FillCtx::runs`**: the `n.div_ceil(RUN)` blocks of the table's height in order, each from
the padding row repeated, its trace rows written by `f`, then streamed into the windows `out`
(`parallel::for_each_chunk`: block `b` writes rows `32 b … 32 b + 31` of each window alone). -/
def FillCtx.runs (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) : Array (Array K) :=
  let padding : Buf N := Vector.ofFn fun c ↦ Vector.replicate runRows (ctx.padding.getD c 0)
  (List.range ((ctx.height + runRows - 1) / runRows)).foldl
    (fillBlock padding ctx.height nRows f) out

/-! ## The tables' rows -/

/-- `Arith`'s row (`XOR`, `MUL`): `pc`, `fp`, the three offsets, the two read words' limbs, the
counts. -/
def arithRow (ctx : FillCtx) (r : Xrow) : Array K :=
  let (a, b, c) := ternaryOperands (ctx.prog.getD r.pc default)
  let va := ctx.limbs (addU32 r.fp a)
  let vb := ctx.limbs (addU32 r.fp b)
  #[ctx.gAt r.pc, ctx.gAt r.fp, ctx.gAt a, ctx.gAt b, ctx.gAt c, va.getD 0 0, va.getD 1 0,
    va.getD 2 0, vb.getD 0 0, vb.getD 1 0, vb.getD 2 0, ctx.gAt r.ra, ctx.gAt r.rb,
    ctx.gAt r.rc, ctx.gAt r.bytecodeRead]

/-- `SetTable`'s row: `pc`, `fp`, the offset, the immediate's limbs, the counts. -/
def setRowOf (ctx : FillCtx) (r : Srow) : Array K :=
  let (o, k) := match ctx.prog.getD r.pc default with
    | .set o k => (o, k)
    | _ => (0, 0)
  #[ctx.gAt r.pc, ctx.gAt r.fp, ctx.gAt o, k.limb 0, k.limb 1, k.limb 2, ctx.gAt r.r,
    ctx.gAt r.bytecodeRead]

/-- `0` or `1` (`F64(u64::from(b))`). -/
def bitK (b : Bool) : K := K.ofLane (if b then 1 else 0)

/-- `DerefTable`'s row: `pc`, `fp`, the offsets, the mode's flags, the pointer's low limb, the
local cell's limbs, the counts. -/
def derefRow (ctx : FillCtx) (r : Drow) : Array K :=
  let (o1, o2, o3, mode) := match ctx.prog.getD r.pc default with
    | .deref o1 o2 o3 mode => (o1, o2, o3, mode)
    | _ => (0, 0, 0, DerefMode.cell)
  let p := ctx.mem (addU32 r.fp o1)
  let v3 := ctx.limbs (addU32 r.fp o3)
  #[ctx.gAt r.pc, ctx.gAt r.fp, ctx.gAt o1, ctx.gAt o2, ctx.gAt o3, bitK (mode == .pc),
    bitK (mode == .fp), p.limb 0, v3.getD 0 0, v3.getD 1 0, v3.getD 2 0, ctx.gAt r.r1,
    ctx.gAt r.r2, ctx.gAt r.r3, ctx.gAt r.bytecodeRead]

/-- `jump::V_COND`, `jump::W`: the condition's column and the inverse hint's. -/
def jumpVCond : Nat := 5
def jumpW : Nat := 12

/-- `JumpTable`'s row before the inversion: `pc`, `fp`, the offsets, the three cells' low limbs,
the counts, `acc` in the inverse hint's column `W`, then the taken indicator. -/
def jumpRow (ctx : FillCtx) (r : Jrow) (acc : K) : Array K :=
  let (oc, od, of) := match ctx.prog.getD r.pc default with
    | .jump oc od of => (oc, od, of)
    | _ => (0, 0, 0)
  let c := (ctx.mem (addU32 r.fp oc)).limb 0
  #[ctx.gAt r.pc, ctx.gAt r.fp, ctx.gAt oc, ctx.gAt od, ctx.gAt of, c,
    (ctx.mem (addU32 r.fp od)).limb 0, (ctx.mem (addU32 r.fp of)).limb 0, ctx.gAt r.rc,
    ctx.gAt r.rd, ctx.gAt r.rf, ctx.gAt r.bytecodeRead, acc, bitK (c != 0)]

/-- The batched inversion's backward pass over rows `j - 1` down to `0`: a zero condition's hint
is `0`; another's is `W · inv`, and `inv` takes in the condition. -/
def jumpBack : Nat → K → Buf 14 → Buf 14
  | 0, _, buf => buf
  | j + 1, inv, buf =>
    let c := buf[jumpVCond][j]?.getD 0
    if c = 0 then jumpBack j inv (buf.set jumpW (buf[jumpW].setIfInBounds j 0))
    else jumpBack j (inv * c) (buf.set jumpW (buf[jumpW].setIfInBounds j
      ((buf[jumpW][j]?.getD 0) * inv)))

/-- `JumpTable::fill`'s closure: the block's rows, column `W` the running product `acc` of the
nonzero conditions before each row, then one inversion of the full product and the backward pass
(`jumpBack`). -/
def jumpBlock (ctx : FillCtx) (start len : Nat) (buf : Buf 14) : Buf 14 :=
  let (acc, buf) := (List.range len).foldl (fun (acc, buf) j ↦
      let r := ctx.trace.jump.getD (start + j) default
      let row := jumpRow ctx r acc
      let c := row.getD jumpVCond 0
      (if c = 0 then acc else acc * c, setRow buf j row))
    ((1 : K), buf)
  jumpBack len acc⁻¹ buf

/-! ## `KECCAK` -/

/-- `keccakt::N`: the head, the input lanes, the output words, the input words, the counts and
`cnt_bc`. -/
def keccakN : Nat := keccakCnt + keccakCounts + 1

/-- `isa::KeccakOp::of`: the ten offsets in operand order, and the flags. -/
def keccakOp : Op → (List Nat) × KeccakFlags
  | .keccak m tail b8 cap out x flags => ([m 0, m 1, m 2, m 3, tail, b8, cap, out, x 0, x 1], flags)
  | _ => ([], { state := true })

/-- `KeccakTable`'s row `v` from its trace row, its input lanes and their permutation: the head
(`pc`, `fp`, the flag word, `part_b`, `part_a`, the offsets, `fill`, `fill_b`, `fill_a`), the input
lanes left zero (they are `q_keccak`'s), the output words, the input words, the counts,
`cnt_bc`. -/
def keccakRow (ctx : FillCtx) (r : Krow) (input output : KeccakState) : Array K :=
  let (offsets, flags) := keccakOp (ctx.prog.getD r.pc default)
  let word := (keccakFlagWord flags).lane
  let fillB := r.placed.getD 0 0
  let partB := r.placed.getD 1 0
  let partA := r.placed.getD 2 0
  let fillA := r.placed.getD 3 0
  #[ctx.gAt r.pc, ctx.gAt r.fp, K.ofLane word, K.ofLane partB, K.ofLane partA] ++
    (offsets.map ctx.gAt).toArray ++ #[K.ofLane r.fill, K.ofLane fillB, K.ofLane fillA] ++
    Array.replicate 25 0 ++ (outputWords output).toArray.map K.ofLane ++
    (inputWords input word partB partA).toArray.map K.ofLane ++
    (r.r.map ctx.gAt) ++ #[ctx.gAt r.bytecodeRead]

/-- The input lanes of `KECCAK` row `x` in `q_keccak`. -/
def FillCtx.keccakInput (ctx : FillCtx) (x : Nat) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ (ctx.keccakInputs.getD (l.val * ctx.height + x) 0).lane

/-- `KeccakTable::fill`'s closure: the block's input lanes gathered, permuted together
(`keccak_f_many`), and each row written. -/
def keccakBlock (ctx : FillCtx) (start len : Nat) (buf : Buf keccakN) : Buf keccakN :=
  let inputs : Array KeccakState := (Array.range len).map fun j ↦ ctx.keccakInput (start + j)
  let outputs := inputs.map keccakF1600
  (List.range len).foldl (fun buf j ↦
    setRow buf j (keccakRow ctx (ctx.trace.keccak.getD (start + j) default)
      (inputs.getD j default) (outputs.getD j default))) buf

/-! ## The tables -/

/-- The `Table` impls, in the order of `tables()`: `Arith { is_xor }`, `SetTable`,
`DerefTable`, `JumpTable`, `KeccakTable`. -/
inductive TableKind where
  | arith (isXor : Bool)
  | set
  | deref
  | jump
  | keccak
  deriving DecidableEq

/-- `tables()`: `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`. -/
def tables : List TableKind := [.arith true, .arith false, .set, .deref, .jump, .keccak]

/-- `Table::n_committed_columns`. -/
def TableKind.nCommittedColumns : TableKind → Nat
  | .arith _ => 15
  | .set => 8
  | .deref => 15
  | .jump => 14
  | .keccak => keccakN

/-- `Table::count_columns`: the read-count columns, local. -/
def TableKind.countColumns : TableKind → List Nat
  | .arith _ => [11, 12, 13, 14]
  | .set => [6, 7]
  | .deref => [11, 12, 13, 14]
  | .jump => [8, 9, 10, 11]
  | .keccak => (List.range (keccakCounts + 1)).map (keccakCnt + ·)

/-- `Table::padding`: zero, but for `KECCAK`'s output words, those of the zero state's
permutation. -/
def TableKind.padding : TableKind → Array K
  | .keccak =>
    let out := outputWords (keccakF1600 (Vector.replicate 25 0))
    Array.ofFn (n := keccakN) fun i ↦
      if keccakOut ≤ i.val ∧ i.val < keccakInw then K.ofLane (out.getD (i.val - keccakOut) 0)
      else 0
  | t => Array.replicate t.nCommittedColumns 0

/-- **`Table::fill`**: the table's columns written into the windows `out`, by one `runs`. -/
def TableKind.fill (t : TableKind) (ctx : FillCtx) (out : Array (Array K)) : Array (Array K) :=
  match t with
  | .arith isXor =>
    let rows := if isXor then ctx.trace.xor else ctx.trace.mul
    ctx.runs 15 rows.size (colsBlock fun x ↦ arithRow ctx (rows.getD x default)) out
  | .set =>
    ctx.runs 8 ctx.trace.set.size
      (colsBlock fun x ↦ setRowOf ctx (ctx.trace.set.getD x default)) out
  | .deref =>
    ctx.runs 15 ctx.trace.deref.size
      (colsBlock fun x ↦ derefRow ctx (ctx.trace.deref.getD x default)) out
  | .jump => ctx.runs 14 ctx.trace.jump.size (jumpBlock ctx) out
  | .keccak => ctx.runs keccakN ctx.trace.keccak.size (keccakBlock ctx) out

end ProverAsm.Model.Witness.Tables

end
