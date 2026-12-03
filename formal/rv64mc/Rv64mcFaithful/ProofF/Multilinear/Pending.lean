/-
  Rv64mcFaithful.ProofF.Multilinear.Pending

  **Statements track L owns, copied verbatim for wave F3 (flagged for reconciliation).** `extend_desugared`'s
  contract reads the `Layout` the claims' closure borrows and pins its vector's capacity; neither is in this base yet.
  Each is copied here word for word, in namespace `Rv64mc.ProofF.Multilinear.Pending` instead of its owner's; the
  lead re-points every use at the owner's module when L merges and deletes this module.

  * Track L, `Shared/Repr/Layout.lean` at `d8db14c30f` (branch `formal/rv64mc-faithful-wl1b`, stable by L's word):
    `TermAtH`, `FormAtH`, `FormsAtH`, `FormVecsAtH`, `FormSliceAtH`, `FlushesAtH`, `TableAtH`, `BusBlockAtH`,
    `OptPlacementAtH`, `LayoutAtH`.
  * Track L, `Shared/Contracts/Layout.lean` at `d8db14c30f`: `HdrH`, `growsP`, `capTo`.
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Model.Layout

namespace Rv64mc.ProofF.Multilinear.Pending

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.GenF (Layouts.Vec.cap Layouts.Vec.ptr Layouts.Vec.len)

/-- **A term `(monomial, coefficient)` at `a`**, owning `bs`: the monomial's `Vec<usize>` at `VecUsizeE.f0` (owning
its buffer), the coefficient's limbs at `VecUsizeE.f1`. -/
def TermAtH (M : MachineState) (a : Word) (t : List Nat × LeanVM.Parameters.E) (bs : List Hole) : Prop :=
  UsizeVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0) t.1 bs ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f1) (Model.limbs t.2)

/-- **A `Form` at `a`**, owning `bs`: its `terms` vector, the terms' buffer first, then each monomial's. -/
def FormAtH (M : MachineState) (a : Word) (f : Form) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.VecUsizeE.byteSize TermAtH M (a + BitVec.ofNat 64 GenF.Layouts.Form.terms) f.terms bs

/-- **A `Vec<Form>` at `a`**, owning `bs`. -/
def FormsAtH (M : MachineState) (a : Word) (fs : List Form) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.Form.byteSize FormAtH M a fs bs

/-- **A `Vec<Vec<Form>>` at `a`**, owning `bs`. -/
def FormVecsAtH (M : MachineState) (a : Word) (fss : List (List Form)) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.Vec.byteSize FormsAtH M a fss bs

/-- **A slice `&[Form]` from `p`**: `fs.length` `Form`s of 24 bytes, owning only their own blocks `bs` (the slice
borrows its buffer). -/
def FormSliceAtH (M : MachineState) (p : Word) (fs : List Form) (bs : List Hole) : Prop :=
  ∃ ebs : List (List Hole), p.toNat + GenF.Layouts.Form.byteSize * fs.length < 2 ^ 64 ∧ ebs.length = fs.length ∧
    (∀ k (h : k < fs.length) (h' : k < ebs.length),
      FormAtH M (p + BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * k)) fs[k] ebs[k]) ∧
    bs = ebs.flatten

/-- **A `Flushes` at `a`**, owning `bs`: its `push`, then its `pull`. -/
def FlushesAtH (M : MachineState) (a : Word) (f : Flushes) (bs : List Hole) : Prop :=
  ∃ b1 b2, FormVecsAtH M (a + BitVec.ofNat 64 GenF.Layouts.Flushes.push) f.push b1 ∧
    FormVecsAtH M (a + BitVec.ofNat 64 GenF.Layouts.Flushes.pull) f.pull b2 ∧ bs = b1 ++ b2

/-- **A `Table` at `a`**, owning `bs`: its `opcode`, its `padding` row (`Vec<E>`), then its `flushes`. -/
def TableAtH (M : MachineState) (a : Word) (t : Model.TableRust) (bs : List Hole) : Prop :=
  t.opcode < 2 ^ 64 ∧ M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Table.opcode) = BitVec.ofNat 64 t.opcode ∧
    ∃ b1 b2, EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Table.padding) (t.padding.map Model.limbs) b1 ∧
      FlushesAtH M (a + BitVec.ofNat 64 GenF.Layouts.Table.flushes) t.flushes b2 ∧ bs = b1 ++ b2

/-- **A `BusBlock` at `a`**, owning its `coordinates`' blocks `bs`: `log_rows`, `rows`, `owner` as words. -/
def BusBlockAtH (M : MachineState) (a : Word) (b : BusBlock) (bs : List Hole) : Prop :=
  b.logRows < 2 ^ 64 ∧ b.rows < 2 ^ 64 ∧ b.owner < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusBlock.log_rows) = BitVec.ofNat 64 b.logRows ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusBlock.rows) = BitVec.ofNat 64 b.rows ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.BusBlock.owner) = BitVec.ofNat 64 b.owner ∧
    FormsAtH M (a + BitVec.ofNat 64 GenF.Layouts.BusBlock.coordinates) b.coordinates bs

/-- **An `Option<Placement>` at `a`** (`GenF.Layouts.OptionPlacement`): tag `None` for `none`; else tag `Some` and
the placement at the payload, its `variables` below `2^64` and its `index` (the shape of track F's `PlacementAtH`,
inline until that is in the base). -/
def OptPlacementAtH (M : MachineState) (a : Word) : Option Model.PlacementRust → Prop
  | none => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionPlacement.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionPlacement.None.tag
  | some p => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionPlacement.tagOffset) =
        BitVec.ofNat 64 GenF.Layouts.OptionPlacement.Some.tag ∧ p.variableCount < 2 ^ 64 ∧
      M.getMem (a + BitVec.ofNat 64 (GenF.Layouts.OptionPlacement.Some.f0 + GenF.Layouts.Placement.variables)) =
        BitVec.ofNat 64 p.variableCount ∧
      M.getMem (a + BitVec.ofNat 64 (GenF.Layouts.OptionPlacement.Some.f0 + GenF.Layouts.Placement.index)) = p.index

/-- **A `Layout` at `a`**, borrowing the bytecode at `bc`, owning `bs`: its tables', then its push, pull and count
blocks', then its placements' and table heights' buffers. -/
def LayoutAtH (M : MachineState) (a : Word) (l : Model.LayoutRust) (bc : Word) (bs : List Hole) : Prop :=
  l.logMemory < 2 ^ 64 ∧ l.logBytecode < 2 ^ 64 ∧ l.stackLog < 2 ^ 64 ∧ l.keccak.logSteps < 2 ^ 64 ∧
    l.keccak.depth < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.log_memory) = BitVec.ofNat 64 l.logMemory ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.log_bytecode) = BitVec.ofNat 64 l.logBytecode ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.bytecode) = bc ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Layout.stack_log) = BitVec.ofNat 64 l.stackLog ∧
    M.getMem (a + BitVec.ofNat 64 (GenF.Layouts.Layout.keccak + GenF.Layouts.KeccakShape.log_steps)) =
      BitVec.ofNat 64 l.keccak.logSteps ∧
    M.getMem (a + BitVec.ofNat 64 (GenF.Layouts.Layout.keccak + GenF.Layouts.KeccakShape.depth)) =
      BitVec.ofNat 64 l.keccak.depth ∧
    ∃ bt bp bl bc' bpl bh,
      VecAtH GenF.Layouts.Table.byteSize TableAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.tables) l.tables bt ∧
      VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.push) l.push bp ∧
      VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.pull) l.pull bl ∧
      VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.count) l.count
        bc' ∧
      PVecAtH GenF.Layouts.OptionPlacement.byteSize OptPlacementAtH M
        (a + BitVec.ofNat 64 GenF.Layouts.Layout.placements) l.placements bpl ∧
      UsizeVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Layout.table_log_heights) l.tableLogHeights bh ∧
      bs = bt ++ bp ++ bl ++ bc' ++ bpl ++ bh

/-- **Where `n` bytes of a header at `a` may lie**: 8-aligned, on the caller's stack (at or above `sp`) or inside a
block in use that the call does not own. -/
def HdrH (live own : List Hole) (sp : Word) (a n : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a ∧ a + n ≤ b.stop)

/-- **The allocations of `grow_one`'s chain** for elements of `sz` bytes, from capacity `c` until it holds `n`: each
step `max (2 c) 4`, charged `alignSize`. -/
def growsP (sz c n : Nat) : Nat :=
  if n ≤ c then 0 else alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

/-- **The capacity `grow_one`'s chain reaches from `c` for `n` elements**: `c` if it holds them, else the chain's
next, `max (2 c) 4`. -/
def capTo (c n : Nat) : Nat := if n ≤ c then c else capTo (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

end Rv64mc.ProofF.Multilinear.Pending
