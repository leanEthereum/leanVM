/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Defs

  **Wave L2's track-internal contracts** (`maps/tables.md` sections 5 and 12): the seven functions `tables()`
  calls that build its `Flushes`, each a total `ContractTH` whose value is the Model's (`Rv64mc.Model.Layout`) and
  whose only stop is the allocator's (`HeapStop`): none of the Model functions fails, and the Rust panics only on an
  allocation failing, on `grow_one`'s capacity overflow (a buffer in the heap is far too small for it) or on
  `bytecode`'s concatenation overflowing (`len + 1` elements of an operands vector in the heap cannot).

  * `StateDerivedC`: `Flushes::state_derived(&mut self, npc, nfp)` with `pc = PC = 0`, `fp = FP = 1` folded into
    the code (every caller passes them); `state_step` inlines into its callers as two `col`s and this call.
  * `CountedC`: `Flushes::counted(&mut self, prefix: &[Form; 2], counter, count, suffix: &[Form])`; `memory_if`
    and the keccak cells' `memory` inline into `tables` as calls to it.
  * `BytecodeFC`: `Flushes::bytecode(&mut self, count, opcode, operands)` with `pc = 0` folded.
  * `MemoryC`: `Flushes::memory(&mut self, address, count, values: &[Form; 2])`.
  * `MemoryColsC`: `Flushes::memory_cols(&mut self, address, count, columns)`, `columns` a constant slice of the
    image's static data, at least one long (the code reads its first word unconditionally).
  * `Closure3C`: `flushes_keccak`'s closure 3, `|e, o| layout_limb(lane(e), lane(o), flag, missing)`, the result's
    slot in `a0`, the closure's environment in `a1` (`&&lanes`, `&flag`, `&missing`), `e` and `o` in `a2`..`a5`.
  * `FlushesArithC`: `flushes_arith(opcode, multiply)`, the result's slot in `a0`.

  **Heap.** A method owns the `Flushes`' two buffers (`flushesBufs`: it writes the pushed element into each and may
  regrow it) and the blocks of the arguments it consumes (`counted`'s `counter`, `bytecode`'s `operands`,
  `memory`'s and `memory_cols`' `address`); it keeps the old elements' blocks `ebs` and, for `state_derived`, the
  blocks of `npc` and `nfp`, which move into the pushed element. The post names the `Flushes`' blocks `bs` as the
  new or recycled `bufs` and the kept ones, and the live set `bufs ++ live.diff own` up to order.

  **Peaks and drifts** are what the call allocates (`alignSize`-charged, its callees' peaks included, the frees not
  credited), as functions of the lengths of the `Flushes` and of the arguments' term counts and degrees, never of a
  capacity: each push's regrowth is charged as if the capacity equalled the length (`pushP`), the one case in which
  `grow_one` runs. The drift is stated equal to the peak.

  ## Main definitions

  * `FlushesOut`, `flushesBufs`, `FlushesArgH`, `KeptB`, `FlushesPost`, `OptRegH`, `OptMemH`, `LimbEnvH`
  * `pushP`, `pairP`, `countedP`, `stateDerivedP`, `memoryP`, `memColsValues`, `memoryColsP`, `bytecodeP`,
    `closure3P`, `arithOperands`, `arithResult`, `arithResultP`, `flushesArithP`
  * the contracts `StateDerivedC`, `CountedC`, `BytecodeFC`, `MemoryC`, `MemoryColsC`, `Closure3C`, `FlushesArithC`
    with their `…Pre` and `…Post`
  * `TablesFlushesBudget`, the budget obligation (`WFcommon` rule 18)

  ## Main results

  * `memoryCols_eq`, `flushesArith_eq`: the Model's `memory_cols` and `flushes_arith` through the values named here
-/

import Rv64mcFaithful.ProofF.Layout.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-! ## The `&mut Flushes` argument and the methods' post -/

/-- The `Flushes` header at `a0`: its 48 bytes (each push stores a length, a regrowth a capacity and a pointer). -/
def FlushesOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Flushes.byteSize

/-- **The buffers of the `Flushes` at `a`**: `push`'s, then `pull`'s (`oldBlocks`: none for a capacity of zero), the
blocks a method writes the pushed element into and may free on a regrowth. -/
def flushesBufs (m : MachineState) (a : Nat) : List Hole :=
  oldBlocks (memNat m (a + GenF.Layouts.Flushes.push + GenF.Layouts.Vec.cap))
      (memNat m (a + GenF.Layouts.Flushes.push + GenF.Layouts.Vec.ptr)) GenF.Layouts.Vec.byteSize ++
    oldBlocks (memNat m (a + GenF.Layouts.Flushes.pull + GenF.Layouts.Vec.cap))
      (memNat m (a + GenF.Layouts.Flushes.pull + GenF.Layouts.Vec.ptr)) GenF.Layouts.Vec.byteSize

/-- **Blocks a call keeps beside the `Flushes` at `fa`**: in use, not owned, apart from its header (which the call
writes). -/
def KeptB (live own : List Hole) (fa : Nat) (bs : List Hole) : Prop :=
  ∀ b ∈ bs, b ∈ live ∧ b ∉ own ∧ (fa + GenF.Layouts.Flushes.byteSize ≤ b.addr ∨ b.stop ≤ fa)

/-- **The `&mut Flushes` at `a` holding `f`**: its header where `HdrH` says; its blocks its two buffers
(`flushesBufs`) and the elements' blocks `ebs`, which the call keeps (`KeptB`). -/
def FlushesArgH (live own : List Hole) (sp : Word) (m : MachineState) (a : Word) (f : Flushes) (ebs : List Hole) :
    Prop :=
  HdrH live own sp a.toNat GenF.Layouts.Flushes.byteSize ∧
    (∃ bs, FlushesAtH m a f bs ∧ bs.Perm (flushesBufs m a.toNat ++ ebs)) ∧ KeptB live own a.toNat ebs

/-- **A method's postcondition, exact**: the `Flushes` at `a0` is `f'`, its blocks `bs` the new or recycled `bufs`
(`b ∉ live ∨ b ∈ own`) and the kept `kept`, up to order; the live set is `bufs` and the entry's without `own`, up
to order. -/
def FlushesPost (f' : Flushes) (kept : List Hole) (live own : List Hole) (regs : Reg → Word) (m' : MachineState)
    (live' : List Hole) : Prop :=
  ∃ bufs bs, FlushesAtH m' (regs .x10) f' bs ∧ bs.Perm (bufs ++ kept) ∧ live'.Perm (bufs ++ live.diff own) ∧
    ∀ b ∈ bufs, b ∉ live ∨ b ∈ own

/-! ## Peaks -/

/-- **A push's regrowth** on a `Vec<Vec<Form>>` of length `len`, charged as if the capacity were `len`: `grow_one`
to `max (2 len) 4` elements; with a larger capacity nothing is allocated. -/
def pushP (len : Nat) : Nat := alignSize (GenF.Layouts.Vec.byteSize * max (2 * len) 4)

/-- `pair`'s two pushes, on a `push` of `lp` and a `pull` of `lq` elements. -/
def pairP (lp lq : Nat) : Nat := pushP lp + pushP lq

/-- **`counted`'s peak and drift**: the two sides' `concat`s (`concatP`: the buffer, then a clone of each `Form`),
`col(count, 0)`, and the two pushes. -/
def countedP (lp lq : Nat) (pre : List Form) (counter : Form) (count : Nat) (suffix : List Form) : Nat :=
  concatP [pre, [counter], suffix] + colP + concatP [pre, [Model.colRust count 0], suffix] + pairP lp lq

/-- **`state_derived`'s peak and drift**: each side's buffer of three `Form`s and its `constant`'s one-term
buffer, the pull's two `col`s, and the two pushes. -/
def stateDerivedP (lp lq : Nat) : Nat :=
  2 * (alignSize (GenF.Layouts.Form.byteSize * 3) + alignSize GenF.Layouts.VecUsizeE.byteSize) + 2 * colP +
    pairP lp lq

/-- **`memory`'s peak and drift**: `constant(SEP_MEM)`'s one-term buffer, `col(count, 1)`, then `counted`'s. -/
def memoryP (lp lq : Nat) (address : Form) (count : Nat) (values : List Form) : Nat :=
  alignSize GenF.Layouts.VecUsizeE.byteSize + colP +
    countedP lp lq [Model.constantRust gen, address] (Model.colRust count 1) count values

/-- **`memory_cols`' two limbs**, as `FlushesRust.memoryCols` builds them: `col(columns[l], 0)`, or `constant(ZERO)`
past the end. -/
def memColsValues (cols : List Nat) : List Form :=
  (List.range 2).map fun limb =>
    match cols[limb]? with
    | some column => Model.colRust column 0
    | none => Model.constantRust 0

/-- **The Model's `memory_cols` is `memory` on `memColsValues`.** -/
theorem memoryCols_eq (f : Flushes) (address : Form) (count : Nat) (cols : List Nat) :
    Model.FlushesRust.memoryCols f address count cols =
      Model.FlushesRust.memory f address count (memColsValues cols) := rfl

/-- **`memory_cols`' peak and drift**: the first limb's `col`, the second's `col` or `constant(ZERO)`'s one-term
buffer, then `memory`'s. -/
def memoryColsP (lp lq : Nat) (address : Form) (count : Nat) (cols : List Nat) : Nat :=
  colP + (if 2 ≤ cols.length then colP else alignSize GenF.Layouts.VecUsizeE.byteSize) +
    memoryP lp lq address count (memColsValues cols)

/-- **`bytecode`'s peak and drift**: `vec![constant(gpow(opcode))]` (its buffer and the constant's one-term
buffer), the suffix's `concat` with the operands, `constant(SEP_BYTECODE)`'s one-term buffer, `col(pc, 0)`,
`col(count, 1)`, then `counted`'s. -/
def bytecodeP (lp lq count opcode : Nat) (operands : List Form) : Nat :=
  let head := Model.constantRust (Model.gpowRust (BitVec.ofNat 64 opcode))
  alignSize GenF.Layouts.Form.byteSize + alignSize GenF.Layouts.VecUsizeE.byteSize + concatP [[head], operands] +
    alignSize GenF.Layouts.VecUsizeE.byteSize + 2 * colP +
    countedP lp lq [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0] (Model.colRust count 1) count
      ([head] ++ operands)

/-- **Closure 3's peak and drift**, `a` and `b` the limb's two lanes (`lane(e).or(missing)`, `lane(o).or(missing)`):
where they are equal, `col(a, 0)` or `constant(ZERO)`'s one-term buffer; else the summands (`col(a, 0)` and
`prod(flag, a, 0)` where `a` is some, `prod(flag, b, 0)` where `b` is), the sum's terms' buffer (one regrowth from
capacity zero, which holds the three) and one monomial's clone per summand. -/
def closure3P (a b : Option Nat) : Nat :=
  if a = b then (if a.isSome then colP else alignSize GenF.Layouts.VecUsizeE.byteSize)
  else (if a.isSome then colP + prodP + bufCost 8 1 + bufCost 8 2 else 0) +
    (if b.isSome then prodP + bufCost 8 2 else 0) + alignSize (GenF.Layouts.VecUsizeE.byteSize * 4)

/-- `flushes_arith`'s operands, `vec![col(O_A, 0), col(O_B, 0), col(O_C, 0), constant(ZERO), constant(ZERO)]`. -/
def arithOperands : List Form :=
  open Model.ArithCol in
  [Model.colRust oA 0, Model.colRust oB 0, Model.colRust oC 0, Model.constantRust 0, Model.constantRust 0]

/-- `flushes_arith`'s `result`, as `flushesArithRust` builds it: the tower lanes' sums of products, or the lanes'
sums `col(VA[i], 0) + col(VB[i], 0)`. -/
def arithResult (multiply : Bool) : List Form :=
  open Model.ArithCol in
  if multiply then
    Model.towerLanesRust.map fun lane =>
      Model.formSumRust (lane.map fun (j, k, e) => Model.prodRust (va.getD j 0) (vb.getD k 0) e)
  else (List.range 2).map fun i => Model.addRust (Model.colRust (va.getD i 0) 0) (Model.colRust (vb.getD i 0) 0)

/-- **The Model's `flushes_arith` through `arithOperands` and `arithResult`.** -/
theorem flushesArith_eq (opcode : Nat) (multiply : Bool) :
    Model.flushesArithRust opcode multiply =
      open Model.ArithCol in
      Model.FlushesRust.memory
        (Model.FlushesRust.memoryCols
          (Model.FlushesRust.memoryCols
            (Model.FlushesRust.bytecode (Model.FlushesRust.stateStep {} pc fp) pc cntBc opcode arithOperands)
            (Model.prodRust fp oA 0) cntA va)
          (Model.prodRust fp oB 0) cntB vb)
        (Model.prodRust fp oC 0) cntC (arithResult multiply) := rfl

/-- **Building `result`** inline: multiplying, five products (the monomial, then the one-term buffer) summed into two
`Form`s, each sum's terms' buffer one regrowth from capacity zero and a monomial's clone per product; adding, two
`col`s per lane and the sum's regrowth from capacity one and the second monomial's clone. -/
def arithResultP (multiply : Bool) : Nat :=
  if multiply then 5 * prodP + 2 * alignSize (GenF.Layouts.VecUsizeE.byteSize * 4) + 5 * bufCost 8 2
  else 2 * (2 * colP + alignSize (GenF.Layouts.VecUsizeE.byteSize * 4) + bufCost 8 1)

/-- **`flushes_arith`'s peak and drift**, in program order: `state_step` (two `col`s, `state_derived` on the empty
`Flushes`), the operands (their buffer, three `col`s, two `constant`s), `bytecode` (one pair so far), the two
`memory_cols` with their addresses (`prod`), `result`, and `memory` with its address. -/
def flushesArithP (opcode : Nat) (multiply : Bool) : Nat :=
  open Model.ArithCol in
  2 * colP + stateDerivedP 0 0 + alignSize (GenF.Layouts.Form.byteSize * 5) + 3 * colP +
    2 * alignSize GenF.Layouts.VecUsizeE.byteSize + bytecodeP 1 1 cntBc opcode arithOperands +
    prodP + memoryColsP 2 2 (Model.prodRust fp oA 0) cntA va +
    prodP + memoryColsP 3 3 (Model.prodRust fp oB 0) cntB vb +
    arithResultP multiply + prodP + memoryP 4 4 (Model.prodRust fp oC 0) cntC (arithResult multiply)

/-! ## `state_derived` -/

/-- **`state_derived`'s precondition**: owning exactly the `Flushes`' buffers, distinct; the `Flushes` `f` at `a0`
(`FlushesArgH`, its elements' blocks `ebs` kept); the moved `npc` at `a1` and `nfp` at `a2`, each header where
`HdrH` says, their blocks `nbs`, `fbs` kept (`KeptB`: they move into the pushed element). -/
def StateDerivedPre (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) npc nbs ∧
    KeptB live own (regs .x10).toNat nbs ∧
    HdrH live own (regs .x2) (regs .x12).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x12) nfp fbs ∧
    KeptB live own (regs .x10).toNat fbs

/-- **`state_derived`'s postcondition, exact**: `FlushesRust.stateDerived f 0 1 npc nfp`, keeping `ebs`, `nbs`,
`fbs`. -/
def StateDerivedPost (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  FlushesPost (Model.FlushesRust.stateDerived f 0 1 npc nfp) (ebs ++ nbs ++ fbs) live own regs m' live'

/-- **`Flushes::state_derived`** (track L, wave L2): for every `f`, `npc`, `nfp` and kept blocks, the total contract
with `StateDerivedPre`, `StateDerivedPost`, the header as `Out`, peak and drift `stateDerivedP` at `f`'s lengths. -/
def StateDerivedC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (f : Flushes) (npc nfp : Form) (ebs nbs fbs : List Hole),
    ContractTH env p i need (StateDerivedPre f npc nfp ebs nbs fbs) (StateDerivedPost f npc nfp ebs nbs fbs)
      FlushesOut (fun _ _ => stateDerivedP f.push.length f.pull.length)
      (fun _ _ => stateDerivedP f.push.length f.pull.length)

/-! ## `counted` -/

/-- **`counted`'s precondition**: owning exactly the `Flushes`' buffers and `counter`'s blocks `cbs`, distinct; the
`Flushes` `f` at `a0`; the borrowed `prefix` (two `Form`s) at `a1` and `suffix` (`a4`, its length in `a5`) where
`HdrH` and `SrcH` say, their blocks in use and not owned; the consumed `counter` at `a2`, its header where `HdrH`
says. -/
def CountedPre (f : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (ebs pbs cbs sbs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ cbs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    pre.length = 2 ∧ HdrH live own (regs .x2) (regs .x11).toNat (GenF.Layouts.Form.byteSize * 2) ∧
    FormSliceAtH m (regs .x11) pre pbs ∧ (∀ b ∈ pbs, b ∈ live ∧ b ∉ own) ∧
    HdrH live own (regs .x2) (regs .x12).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x12) counter cbs ∧
    regs .x15 = BitVec.ofNat 64 suffix.length ∧
    SrcH live own (regs .x2) (regs .x14).toNat (GenF.Layouts.Form.byteSize * suffix.length) ∧
    FormSliceAtH m (regs .x14) suffix sbs ∧ ∀ b ∈ sbs, b ∈ live ∧ b ∉ own

/-- **`counted`'s postcondition, exact**: `FlushesRust.counted f pre counter count suffix` (`count` in `a3`),
keeping `ebs`; `counter`'s blocks are freed (in `own`, not in `bufs`). -/
def CountedPost (f : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (ebs _pbs _cbs _sbs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  FlushesPost (Model.FlushesRust.counted f pre counter (regs .x13).toNat suffix) ebs live own regs m' live'

/-- **`Flushes::counted`** (track L, wave L2): for every `f`, `prefix`, `counter`, `suffix` and blocks, the total
contract with `CountedPre`, `CountedPost`, the header as `Out`, peak and drift `countedP`. -/
def CountedC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (f : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) (ebs pbs cbs sbs : List Hole),
    ContractTH env p i need (CountedPre f pre counter suffix ebs pbs cbs sbs)
      (CountedPost f pre counter suffix ebs pbs cbs sbs) FlushesOut
      (fun regs _ => countedP f.push.length f.pull.length pre counter (regs .x13).toNat suffix)
      (fun regs _ => countedP f.push.length f.pull.length pre counter (regs .x13).toNat suffix)

/-! ## `bytecode` -/

/-- **`bytecode`'s precondition**: owning exactly the `Flushes`' buffers and the moved `operands`' blocks `obs` (its
buffer, then its `Form`s'), distinct; the `Flushes` `f` at `a0`; the `Vec<Form>` `operands` at `a3`, its header
where `HdrH` says. -/
def BytecodePre (f : Flushes) (operands : List Form) (ebs obs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ obs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x13).toNat GenF.Layouts.Vec.byteSize ∧ FormsAtH m (regs .x13) operands obs

/-- **`bytecode`'s postcondition, exact**: `FlushesRust.bytecode f 0 count opcode operands` (`count` in `a1`,
`opcode` in `a2`), keeping `ebs`; the operands' blocks are freed. -/
def BytecodePost (f : Flushes) (operands : List Form) (ebs _obs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  FlushesPost (Model.FlushesRust.bytecode f 0 (regs .x11).toNat (regs .x12).toNat operands) ebs live own regs m'
    live'

/-- **`Flushes::bytecode`** (track L, wave L2): for every `f`, `operands` and blocks, the total contract with
`BytecodePre`, `BytecodePost`, the header as `Out`, peak and drift `bytecodeP`. -/
def BytecodeFC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (f : Flushes) (operands : List Form) (ebs obs : List Hole),
    ContractTH env p i need (BytecodePre f operands ebs obs) (BytecodePost f operands ebs obs) FlushesOut
      (fun regs _ => bytecodeP f.push.length f.pull.length (regs .x11).toNat (regs .x12).toNat operands)
      (fun regs _ => bytecodeP f.push.length f.pull.length (regs .x11).toNat (regs .x12).toNat operands)

/-! ## `memory` -/

/-- **`memory`'s precondition**: owning exactly the `Flushes`' buffers and the moved `address`' blocks `abs`,
distinct; the `Flushes` `f` at `a0`; `address` at `a1`, its header where `HdrH` says; the borrowed `values` (two
`Form`s) at `a3` where `HdrH` says, their blocks in use and not owned. -/
def MemoryPre (f : Flushes) (address : Form) (values : List Form) (ebs abs vbs : List Hole) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ abs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) address abs ∧
    values.length = 2 ∧ HdrH live own (regs .x2) (regs .x13).toNat (GenF.Layouts.Form.byteSize * 2) ∧
    FormSliceAtH m (regs .x13) values vbs ∧ ∀ b ∈ vbs, b ∈ live ∧ b ∉ own

/-- **`memory`'s postcondition, exact**: `FlushesRust.memory f address count values` (`count` in `a2`), keeping
`ebs`; `address`' blocks are freed. -/
def MemoryPost (f : Flushes) (address : Form) (values : List Form) (ebs _abs _vbs : List Hole) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) :
    Prop :=
  FlushesPost (Model.FlushesRust.memory f address (regs .x12).toNat values) ebs live own regs m' live'

/-- **`Flushes::memory`** (track L, wave L2): for every `f`, `address`, `values` and blocks, the total contract with
`MemoryPre`, `MemoryPost`, the header as `Out`, peak and drift `memoryP`. -/
def MemoryC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (f : Flushes) (address : Form) (values : List Form) (ebs abs vbs : List Hole),
    ContractTH env p i need (MemoryPre f address values ebs abs vbs) (MemoryPost f address values ebs abs vbs)
      FlushesOut (fun regs _ => memoryP f.push.length f.pull.length address (regs .x12).toNat values)
      (fun regs _ => memoryP f.push.length f.pull.length address (regs .x12).toNat values)

/-! ## `memory_cols` -/

/-- **`memory_cols`' precondition**: owning exactly the `Flushes`' buffers and the moved `address`' blocks `abs`,
distinct; the `Flushes` `f` at `a0`; `address` at `a1`, its header where `HdrH` says; the columns `cols`, at least
one, as the slice `a3`, `a4` of the image's static data. -/
def MemoryColsPre (env : EnvH) (f : Flushes) (address : Form) (cols : List Word) (ebs abs : List Hole)
    (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = flushesBufs m (regs .x10).toNat ++ abs ∧ own.Nodup ∧ FlushesArgH live own (regs .x2) m (regs .x10) f ebs ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x11) address abs ∧
    1 ≤ cols.length ∧ cols.length < 2 ^ 64 ∧ regs .x14 = BitVec.ofNat 64 cols.length ∧
    DataWords env (regs .x13) cols

/-- **`memory_cols`' postcondition, exact**: `FlushesRust.memoryCols f address count cols` (`count` in `a2`),
keeping `ebs`; `address`' blocks are freed. -/
def MemoryColsPost (f : Flushes) (address : Form) (cols : List Word) (ebs _abs : List Hole) (live own : List Hole)
    (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) :
    Prop :=
  FlushesPost (Model.FlushesRust.memoryCols f address (regs .x12).toNat (cols.map BitVec.toNat)) ebs live own regs m'
    live'

/-- **`Flushes::memory_cols`** (track L, wave L2): for every `f`, `address`, `cols` and blocks, the total contract
with `MemoryColsPre`, `MemoryColsPost`, the header as `Out`, peak and drift `memoryColsP`. -/
def MemoryColsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (f : Flushes) (address : Form) (cols : List Word) (ebs abs : List Hole),
    ContractTH env p i need (MemoryColsPre env f address cols ebs abs) (MemoryColsPost f address cols ebs abs)
      FlushesOut
      (fun regs _ => memoryColsP f.push.length f.pull.length address (regs .x12).toNat (cols.map BitVec.toNat))
      (fun regs _ => memoryColsP f.push.length f.pull.length address (regs .x12).toNat (cols.map BitVec.toNat))

/-! ## `flushes_keccak`'s closure 3 -/

/-- **An `Option<usize>` in registers** (tag `t`, payload `v`): tag `0` for `none`, the payload then unconstrained;
tag `1` and the payload for `some`. -/
def OptRegH (t v : Word) : Option Nat → Prop
  | none => t = 0#64
  | some x => t = 1#64 ∧ v = BitVec.ofNat 64 x

/-- **An `Option<usize>` at `a`** (tag word, then payload word): the shape of `Tables/Cut.lean`'s `OptUsizeAtH`; the
payload unconstrained for `none`. -/
def OptMemH (m : MachineState) (a : Word) : Option Nat → Prop
  | none => m.getMem a = 0#64
  | some x => m.getMem a = 1#64 ∧ m.getMem (a + 8#64) = BitVec.ofNat 64 x

/-- **Closure 3's environment at `e`**: three pointers where `HdrH` says, to the `lane` closure's environment (a
pointer to `lanes`), to `flag` and to `missing`, each where `HdrH` says, holding `lanes`, `flag` and `missing`. -/
def LimbEnvH (live own : List Hole) (sp : Word) (m : MachineState) (e : Word) (lanes flag : Nat)
    (missing : Option Nat) : Prop :=
  HdrH live own sp e.toNat 24 ∧ HdrH live own sp (m.getMem e).toNat 8 ∧
    HdrH live own sp (m.getMem (m.getMem e)).toNat 8 ∧ m.getMem (m.getMem (m.getMem e)) = BitVec.ofNat 64 lanes ∧
    HdrH live own sp (m.getMem (e + 8#64)).toNat 8 ∧ m.getMem (m.getMem (e + 8#64)) = BitVec.ofNat 64 flag ∧
    HdrH live own sp (m.getMem (e + 16#64)).toNat 16 ∧ OptMemH m (m.getMem (e + 16#64)) missing

/-- **Closure 3's precondition**: owning nothing; the result's slot `a0` where `HdrH` says; the environment at `a1`
(`LimbEnvH`); `e` in `a2`, `a3` and `o` in `a4`, `a5` (`OptRegH`: a `none`'s payload unconstrained); `flag`,
`missing`'s value and `lanes` plus each lane present below `2^64`. -/
def Closure3Pre (lanes flag : Nat) (missing e o : Option Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize ∧
    LimbEnvH live own (regs .x2) m (regs .x11) lanes flag missing ∧ OptRegH (regs .x12) (regs .x13) e ∧
    OptRegH (regs .x14) (regs .x15) o ∧ flag < 2 ^ 64 ∧ (∀ x, missing = some x → x < 2 ^ 64) ∧
    (∀ x, e = some x → lanes + x < 2 ^ 64) ∧ ∀ x, o = some x → lanes + x < 2 ^ 64

/-- **Closure 3's postcondition, exact**: `layoutLimbRust (lane e) (lane o) flag missing` at the slot, fresh. -/
def Closure3Post (lanes flag : Nat) (missing e o : Option Nat) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  FreshForm (Model.layoutLimbRust (e.map (lanes + ·)) (o.map (lanes + ·)) flag missing) live regs m' live'

/-- **`flushes_keccak::{closure#3}`** (track L, wave L2): for every `lanes`, `flag`, `missing`, `e`, `o`, the total
contract with `Closure3Pre`, `Closure3Post`, the slot as `Out`, peak and drift `closure3P` at the limb's lanes. -/
def Closure3C (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (lanes flag : Nat) (missing e o : Option Nat),
    ContractTH env p i need (Closure3Pre lanes flag missing e o) (Closure3Post lanes flag missing e o) FormOut
      (fun _ _ => closure3P ((e.map (lanes + ·)).or missing) ((o.map (lanes + ·)).or missing))
      (fun _ _ => closure3P ((e.map (lanes + ·)).or missing) ((o.map (lanes + ·)).or missing))

/-! ## `flushes_arith` -/

/-- **`flushes_arith`'s precondition**: owning nothing; the result's slot `a0` where `HdrH` says. -/
def FlushesArithPre (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Flushes.byteSize

/-- **`flushes_arith`'s postcondition, exact**: `flushesArithRust opcode multiply` at the slot (`opcode` in `a1`,
`multiply` true where `a2` is not zero), owning `bufs`, fresh; the live set `bufs` and the entry's up to order. -/
def FlushesArithPost (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FlushesAtH m' (regs .x10) (Model.flushesArithRust (regs .x11).toNat (decide (regs .x12 ≠ 0#64))) bufs ∧
    live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live

/-- **`verifier::layout::flushes_arith`** (track L, wave L3): the total contract with `FlushesArithPre`,
`FlushesArithPost`, the slot (48 bytes) as `Out`, peak and drift `flushesArithP`. -/
def FlushesArithC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need FlushesArithPre FlushesArithPost FlushesOut
    (fun regs _ => flushesArithP (regs .x11).toNat (decide (regs .x12 ≠ 0#64)))
    (fun regs _ => flushesArithP (regs .x11).toNat (decide (regs .x12 ≠ 0#64)))

/-! ## m1: the budget, a separate obligation -/

/-- **`tables`' budget obligation for the seven contracts** (review m1; `WFcommon` rule 18: it serves `BoolVerdict`
alone, so no contract here states it and the soundness path does not use it). `inline` is what `tables` allocates
itself (`alignSize`-charged) and `charges` the peaks of its calls, at the arguments its cuts give: the seven
contracts' `P` (`countedP`, `closure3P`, `flushesArithP`, ...) and L1's (`colP`, `prodP`, `addScaledP`). `tables`'
proof discharges it at its own call list; `sim_tables_budget.py` computes that sum. -/
def TablesFlushesBudget (inline : Nat) (charges : List Nat) : Prop := inline + charges.sum ≤ tablesP

end Rv64mc.ProofF.Layout
