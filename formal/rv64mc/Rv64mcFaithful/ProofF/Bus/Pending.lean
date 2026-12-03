/-
  Rv64mcFaithful.ProofF.Bus.Pending

  **Statements other tracks own, copied verbatim for wave B2 (flagged for reconciliation).** Wave B2's contracts
  read representations and callee contracts that are not yet in this base. Each is copied here word for word, in
  namespace `Rv64mc.ProofF.Bus.Pending` instead of its owner's, from the commit named in its section; the lead
  re-points every use at the owner's module at the merge and deletes this module.

  * Track L, `Shared/Repr/Layout.lean` at `bbac9f0243` (branch `formal/rv64mc-faithful-wl1`, head `83adc4b346`):
    `TermAtH`, `FormAtH`, `FormsAtH`, `FormVecsAtH`, `FormSliceAtH`, `FlushesAtH`, `TableAtH`, `BusBlockAtH`,
    `LayoutAtH`; `OptPlacementAtH` re-copied from `1dca852de3` (branch `formal/rv64mc-faithful-wl1b`: over
    `GenF.Layouts`, bounded, review of L1 R1-5). Track L, `Shared/Contracts/Layout.lean` at `38d1d2d2d4` (branch
    `formal/rv64mc-faithful-wl1b`, `AddScaledPost` pinning the capacity, review of L1 round 3 cleared): `HdrH`,
    `growsP`, `capTo`, `bufCost`, `monoCost`, `addScaledP`, `AddScaledPre`, `AddScaledPost`, `AddScaledC`.
  * Track F (wave F3), `Shared/Repr/Multilinear.lean` and `Shared/Contracts/Multilinear.lean` at `0cd273a88b`, and
    `StackOffsetsPre` at `3c23e7f477` (its fifth conjunct, the slot apart from the sizes)
    (branch `formal/rv64mc-faithful-wf3`, head `d76389af93`): `PlacementAtH`, `UsizeSliceH`, `KeptH`, `SlotH`,
    `SlotOut`, `FreshBufs`; `stackOffsetsP`, `StackOffsetsPre`, `StackOffsetsPost`, `StackOffsetsC`, `eqAboveP`,
    `EqAbovePre`, `EqAbovePost`, `EqAboveC`, `eqKernelD`, `eqKernelP`, `EqKernelPre`, `EqKernelPost`, `EqKernelC`.
  * Track T (wave T2), at `d1befeef4f` (branch `formal/rv64mc-faithful-wt2`, every statement cleared by T2's
    round-2 review): `Shared/Repr/Transcript.lean` (`InHeapB`, `DigestAtH`, `PathAtH`, `PhaseAtH`, `ProofAtH`,
    `proofAddr`, `TranscriptAtH`), `Shared/Contracts/Mem.lean`'s `OffFree`, `Shared/Contracts/Transcript.lean`
    (`TranscPre`, `nextScalarFail`, `NextScalarC`, `grindFail`, `GrindCheckC`, `TranscSlotPre`, `nextScalarsFail`,
    `collectCaps`, `collectP`, `ResultVecEAt`, `NextScalarsC`; `collectCap` and `NextScalarsC`'s capacity at
    `4cffacd71e`, branch `formal/rv64mc-faithful-wt3`, cleared), `Shared/Contracts/Runtime.lean`'s `allocP`,
    `Shared/Contracts/Merkle.lean`'s `InputOk`, `Shared/Contracts/Sumcheck.lean` (`roundPolyFail`, `sumcheckFail`,
    `sumcheckP`, `SumcheckC`). Proofs that chain transcript calls use T's `OffFree.mono` and `TranscSlotPre`
    re-establishment lemmas when they land, not copies here.
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mc.Spec.Layout.Repr
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Whir
import Rv64mc.Model.Layout
import Rv64mc.Heap.Frame
import Rv64mc.EndStatement
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Bus.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-! ## Track L: `Shared/Repr/Layout.lean` at `bbac9f0243` -/

section L

open LeanVM.Protocol.Verifier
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

end L

/-! ## Track L (wave L1): `Shared/Contracts/Layout.lean` at `38d1d2d2d4` -/

section LC

open LeanVM.Protocol.Verifier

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

/-- **A buffer of `n` elements of `sz` bytes**: none when `n = 0`, else `alignSize (sz n)`. -/
def bufCost (sz n : Nat) : Nat := if n = 0 then 0 else alignSize (sz * n)

/-- **The monomials `add_scaled` may clone**: one per term of `other`. -/
def monoCost (g : Form) : Nat := (g.terms.map fun t => bufCost 8 t.1.length).sum

/-- **`add_scaled`'s peak and drift**: the regrowths from capacity `cap` to `f`'s and `g`'s lengths together, and
the clones. -/
def addScaledP (f g : Form) (cap : Nat) : Nat :=
  growsP GenF.Layouts.VecUsizeE.byteSize cap (f.terms.length + g.terms.length) + monoCost g

/-- **`add_scaled`'s precondition**: `self` the `Form` `f` at `a0`, owning exactly `own`, its header where `HdrH`
says, its blocks distinct; `other` the `Form` `g` at `a1`, its header where `HdrH` says, its blocks in use, not
owned, and apart from `self`'s header. -/
def AddScaledPre (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x10) f own ∧ own.Nodup ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧
    ∃ gbs, FormAtH m (regs .x11) g gbs ∧ ∀ b ∈ gbs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Form.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)

/-- **`add_scaled`'s postcondition, exact**: `self` is `addScaledRust f g w` (`w` the weight, `a2`, `a3`), owning
`bufs`, fresh or recycled; the live set is `bufs` and the entry's without `own`, up to order; the capacity is
`capTo`'s from the entry's for the result's length. -/
def AddScaledPost (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FormAtH m' (regs .x10) (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))) bufs ∧
    live'.Perm (bufs ++ live.diff own) ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
    memNat m' (regs .x10).toNat = capTo (memNat m (regs .x10).toNat)
      (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))).terms.length

/-- **The frozen contract of `Form::add_scaled`** (track L, wave L1), function `i` of `p` with `need` bytes of
stack: for every `f`, `g`, the total contract with `AddScaledPre`, `AddScaledPost`, `self`'s header (`a0`, 24
bytes) as `Out`, and peak and drift `addScaledP f g cap`, `cap` `self`'s capacity at entry. Owner's theorem:
`Layout.AddScaled.total_image : AddScaledC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Form.AddScaled need`
for `need ≥ GenF.Needs.Verifier.Layout.Form.AddScaled`. -/
def AddScaledC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g : Form, ContractTH env p i need (AddScaledPre f g) (AddScaledPost f g)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize)
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))

end LC


/-! ## Track F (wave F3): `Shared/Repr/Multilinear.lean`, `Shared/Contracts/Multilinear.lean` at `0cd273a88b`
(`StackOffsetsPre` at `3c23e7f477`) -/

section F

open LeanVM.Parameters

/-- **A `Placement` at `a` is `pl`**: `variables` (below `2^64`) and `index` at `GenF.Layouts.Placement`'s offsets. -/
def PlacementAtH (M : MachineState) (a : Word) (pl : Model.PlacementRust) : Prop :=
  pl.variableCount < 2 ^ 64 ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.variables) = BitVec.ofNat 64 pl.variableCount ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Placement.index) = pl.index

/-- **A slice `&[usize]` at `(ptr, len)`** for a callee whose stack pointer is `sp`: `len` the length of `ns`, each
below `2^64` at `ptr + usizeBytes k`, the end below `2^64`, and a nonempty slice's pointer 8-aligned and its bytes in
a window and outside the callee's stack (`ESliceH`'s shape). -/
def UsizeSliceH (env : EnvH) (sp ptr len : Word) (ns : List Nat) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 ns.length ∧ ptr.toNat + usizeBytes * ns.length < 2 ^ 64 ∧
    (∀ k (h : k < ns.length), ns[k] < 2 ^ 64 ∧
      m.getMem (ptr + BitVec.ofNat 64 (usizeBytes * k)) = BitVec.ofNat 64 ns[k]) ∧
    (ns = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (usizeBytes * ns.length) = true ∧
      (ptr.toNat + usizeBytes * ns.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **The `n` bytes from `a` are kept by an allocating callee** entered at `sp` with the blocks in use `live`, owning
`own`: none is in its write set without `Out` (`MayWriteH`: its stack, the allocator's static, the heap outside the
blocks in use it does not own). A slice the callee reads after an allocation lies there: in the caller's stack, the
static data or the input, or inside a block in use the call does not own. -/
def KeptH (env : EnvH) (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n →
    ¬ MayWriteH env.stackLimit env.alloc live own sp (fun _ => False) x

/-- **An allocating callee's `sret` slot** of `n` bytes at `a`: 8-aligned, in a window, in the caller's stack (at or
above `sp`) or inside a block in use the call does not own, so that no allocation of the call overlaps it. -/
def SlotH (live own : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a n = true ∧
    ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.stop)

/-- **The `n` bytes of the slot at `a0`**, a contract's `Out`. -/
def SlotOut (n : Nat) (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + n

/-- **The `alloc` shape's live set on return**: the blocks `bufs` the call returns, then the entry's blocks it did not
own (`live' ~ bufs ++ live.diff own`), each returned block new at the call or owned by it. -/
def FreshBufs (live own bufs live' : List Hole) : Prop :=
  live'.Perm (bufs ++ live.diff own) ∧ ∀ b ∈ bufs, b ∉ live ∨ b ∈ own

/-- **`stack_offsets`' peak and drift** for `n` sizes: the offsets' buffer, `alignSize`-charged; none when `n = 0`
(`vec![0; 0]` allocates nothing). -/
def stackOffsetsP (n : Nat) : Nat := if n = 0 then 0 else alignSize (GenF.Layouts.K.byteSize * n)

/-- **`stack_offsets`' arguments**: it owns nothing; the result's `32` bytes at `a0` (`SlotH`); the sizes' slice at
`(a1, a2)` (`UsizeSliceH`), kept by the call (`KeptH`: it reads them after allocating the offsets), and apart from
the slot when nonempty (the code stores the result's header after its last read of the sizes, and the post restates
the slice). -/
def StackOffsetsPre (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) (GenF.Layouts.Vec.byteSize + usizeBytes) ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * ns.length) ∧
    (ns = [] ∨ (regs .x10).toNat + (GenF.Layouts.Vec.byteSize + usizeBytes) ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + usizeBytes * ns.length ≤ (regs .x10).toNat)

/-- **`stack_offsets`' result** `(Vec<u64>, usize)` at `a0`: `Model.stackOffsetsRust`'s offsets as a `Vec<u64>`
(`U64VecAtH`) owning the returned blocks `bufs` (`FreshBufs`), and its `log2` after the header; the sizes' slice
unchanged, for the caller's next call. The tuple's layout is not among `GenF.Layouts`'; the code stores the `Vec`'s
header first and the `usize` at `Vec.byteSize`. -/
def StackOffsetsPost (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FreshBufs live own bufs live' ∧ U64VecAtH m' (regs .x10) (Model.stackOffsetsRust ns).1 bufs ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize) =
      BitVec.ofNat 64 (Model.stackOffsetsRust ns).2 ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m'

/-- **`stack_offsets(sizes)`**, total, for every list of sizes: `Model.stackOffsetsRust`, `ContractTH` in the `alloc`
shape at peak and drift `stackOffsetsP`; it writes its stack, the slot, the allocator's static and the heap outside
the blocks in use, and stops only without `Room`. The owner's theorem: `Multilinear.StackOffsets.total_image`. -/
def StackOffsetsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ns, ContractTH env p i need (StackOffsetsPre env ns) (StackOffsetsPost env ns)
    (SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes)) (fun _ _ => stackOffsetsP ns.length)
    (fun _ _ => stackOffsetsP ns.length)

/-- **`eq_above`'s peak** for `d = point.len() - variables` selector coordinates: the selector point's buffer, none
when `d = 0`. -/
def eqAboveP (d : Nat) : Nat := if d = 0 then 0 else alignSize (GenF.Layouts.E.byteSize * d)

/-- **`eq_above`'s arguments**: `&self` at `a0` (`PlacementAtH`, 8-aligned and readable, kept by the call so that
the caller can pass it again);
the point's slice at `(a1, a2)` (`ESliceH`), kept by the call (`KeptH`); at most as many variables as coordinates.
The Rust panics (`slice_index_fail`, or `capacity_overflow` on the wrapped length) where `variables` exceeds the
point's length, where `Model.PlacementRust.eqAbove` returns `some 1`: the caller excludes it. -/
def EqAbovePre (env : EnvH) (pl : Model.PlacementRust) (pt : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PlacementAtH m (regs .x10) pl ∧ (regs .x10).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x10) GenF.Layouts.Placement.byteSize ∧
    KeptH env live [] (regs .x2) (regs .x10) GenF.Layouts.Placement.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length) ∧ pl.variableCount ≤ pt.length

/-- **`eq_above`'s result, two-sided**: a return implies the Model's value, its limbs in `a0`, `a1`; the placement
and the point's slice unchanged, for the caller's next call. -/
def EqAbovePost (env : EnvH) (pl : Model.PlacementRust) (pt : List E) (_live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  (∃ v, pl.eqAbove pt = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2) ∧
    PlacementAtH m' (regs .x10) pl ∧ ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m'

/-- **`Placement::eq_above(&self, point)`**, total, for every placement and point: `Model.PlacementRust.eqAbove`,
`ScopedTH` at peak `eqAboveP (point.len() - variables)` (the selector point, freed before it returns); it writes its
stack, the allocator's static and the heap outside the blocks in use, and stops only without `Room`. The owner's
theorem: `Multilinear.EqAbove.total_image`. -/
def EqAboveC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pl pt, ScopedTH env p i need (EqAbovePre env pl pt) (EqAbovePost env pl pt) (fun _ _ _ => False)
    (fun _ _ => eqAboveP (pt.length - pl.variableCount))

/-- **`eq_kernel`'s drift** for `n` coordinates: the result's buffer of `2^n` elements. -/
def eqKernelD (n : Nat) : Nat := alignSize (GenF.Layouts.E.byteSize * 2 ^ n)

/-- **`eq_kernel`'s peak** for `n` coordinates: the result's buffer and, from the pass where `1 << k` reaches `256`
(`n ≥ 9`), one `Scaler` table at a time (`Scaled`'s `1408` elements, freed after its pass). -/
def eqKernelP (n : Nat) : Nat :=
  eqKernelD n + if 9 ≤ n then alignSize (GenF.Layouts.E.byteSize * 1408) else 0

/-- **`eq_kernel`'s arguments**: it owns nothing; the result's `Vec` header at `a0` (`SlotH`); the point's slice at
`(a1, a2)` (`ESliceH`), kept by the call (`KeptH`) and apart from the slot (the header is stored before the point is
read); fewer than `64` coordinates (from `64` on, `1 << len` is masked and the Rust panics where the Model does not). -/
def EqKernelPre (env : EnvH) (pt : List E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m ∧
    KeptH env live own (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * pt.length) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat) ∧
    pt.length < 64

/-- **`eq_kernel`'s result**: `Model.eqKernelRust`'s `Vec<E>` at `a0` (`EVecAtH`), owning the returned blocks
`bufs` (`FreshBufs`); the point's slice unchanged, for the caller's next call. -/
def EqKernelPost (env : EnvH) (pt : List E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  (∃ bufs, FreshBufs live own bufs live' ∧ EVecAtH m' (regs .x10) ((Model.eqKernelRust pt).map Model.limbs) bufs) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) pt m'

/-- **`eq_kernel(point)`**, total, for every point: `Model.eqKernelRust`, `ContractTH` in the `alloc` shape at peak
`eqKernelP` and drift `eqKernelD` of the point's length; it writes its stack, the slot, the allocator's static and
the heap outside the blocks in use, and stops only without `Room`. The owner's theorem:
`Multilinear.EqKernel.total_image`. -/
def EqKernelC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, ContractTH env p i need (EqKernelPre env pt) (EqKernelPost env pt) (SlotOut GenF.Layouts.Vec.byteSize)
    (fun _ _ => eqKernelP pt.length) (fun _ _ => eqKernelD pt.length)

end F

/-! ## Track T (wave T2): transcript representations and contracts at `d1befeef4f` -/

section T

open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript (SpongeAt boolByte ResultEAt Apart)

/-- **A block inside the heap, 8-aligned** (as every block the allocator hands out is): the code reads a buffer's
words with aligned doubleword loads. -/
def InHeapB (env : EnvH) (b : Hole) : Prop :=
  env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0

/-- **A `Digest` at `a`**: its 32 bytes. -/
def DigestAtH (M : MachineState) (a : Word) (d : List (BitVec 8)) : Prop := DigestAt M a d

/-- **The `MerklePath` at `a` is the opening `o`'s**, owning `bs`: the leaf's buffer, then the siblings'. -/
def PathAtH (M : MachineState) (a : Word) (o : Opening) (bs : List Hole) : Prop :=
  ∃ bl bsib, KVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf) (Model.MerklePathRust.ofOpening o).leaf bl ∧
    PVecAtH GenF.Layouts.Digest.byteSize DigestAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings)
      (Model.MerklePathRust.ofOpening o).siblings bsib ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf_index) =
      (Model.MerklePathRust.ofOpening o).leafIndex ∧
    bs = bl ++ bsib

/-- **A phase of openings at `a`**: a `Vec<MerklePath>`, owning its buffer and its paths' blocks. -/
def PhaseAtH (M : MachineState) (a : Word) (phase : List Opening) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.MerklePath.byteSize PathAtH M a phase bs

/-- **The `Proof` at `q` is `pf`**, owning `bs` (the stream's buffer, then the openings'), each block in the heap. -/
structure ProofAtH (env : EnvH) (M : MachineState) (q : Word) (pf : Proof) (bs : List Hole) : Prop where
  nowrap : q.toNat + GenF.Layouts.Proof.byteSize < 2 ^ 64
  aligned : q.toNat % 8 = 0
  parts : ∃ bst bop, EVecAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.stream) (pf.stream.map Model.limbs) bst ∧
    VecAtH GenF.Layouts.Vec.byteSize PhaseAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings)
      pf.openings bop ∧ bs = bst ++ bop
  heap : ∀ b ∈ bs, InHeapB env b
  nodup : bs.Nodup

/-- The address of the `Proof` the transcript at `a` reads. -/
def proofAddr (M : MachineState) (a : Word) : Word := M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof)

/-- **The transcript at `a` is `t`**, its proof owning `bs`: the sponge, the proof (through the reference at
`proof`, its 48 bytes apart from the transcript's 360), the stream and opening offsets within the proof, and
`checked`. -/
structure TranscriptAtH (env : EnvH) (M : MachineState) (a : Word) (t : Model.TState) (bs : List Hole) :
    Prop where
  aligned : a.toNat % 8 = 0
  nowrap : a.toNat + GenF.Layouts.Transcript.byteSize < 2 ^ 64
  stream_le : t.streamOffset ≤ t.proof.stream.length
  opening_le : t.openingOffset ≤ t.proof.openings.length
  sponge : SpongeAt M (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) t.sponge
  proof : ProofAtH env M (proofAddr M a) t.proof bs
  proof_apart : (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize ≤ a.toNat ∨
    a.toNat + GenF.Layouts.Transcript.byteSize ≤ (proofAddr M a).toNat
  streamOffset : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) =
    BitVec.ofNat 64 t.streamOffset
  openingOffset : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset) =
    BitVec.ofNat 64 t.openingOffset
  checked : M.getByte (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) = boolByte t.checked

/-- **`[a, a + n)` safe from an allocating callee's allocations**: empty; or outside the heap and outside the
allocator's static (which every allocation writes); or inside a block in use (which the callee's `HeapW` keeps but
for its `Out`). A free hole may be handed out and overwritten. -/
def OffFree (env : EnvH) (live : List Hole) (a : Word) (n : Nat) : Prop :=
  n = 0 ∨
    ((a.toNat + n ≤ env.alloc.bottom ∨ env.alloc.top ≤ a.toNat) ∧
      (a.toNat + n ≤ env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat)) ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.addr + b.size

/-- **Where a transcript method's transcript lies**, for a callee whose stack pointer is `sp`: the transcript `t` at
`a` owning `bs` through its proof, writable; the `Proof`'s 48 bytes readable; each proof block apart from the
transcript. -/
def TranscPre (env : EnvH) (sp a : Word) (t : Model.TState) (bs : List Hole) (m : MachineState) : Prop :=
  TranscriptAtH env m a t bs ∧ DstOk env sp a GenF.Layouts.Transcript.byteSize ∧
    ReadOk env sp (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size a GenF.Layouts.Transcript.byteSize

/-- `next_scalar`'s panic: a scalar is left and the sponge holds a ground challenge (`absorb`'s assertion). -/
def nextScalarFail (t : Model.TState) : Prop :=
  (t.proof.stream[t.streamOffset]?).isSome ∧ t.sponge.ground.isSome

/-- **`Transcript::next_scalar(&mut self) -> Result<E, VerifierError>`** (`sret` slot in `a0`, transcript in `a1`):
for every transcript `t` owning `bs`, where `Model.TM.nextScalar` gives `(v, t')`, `Ok(v)` in the slot and the
transcript `t'`; where it is `none` and the stream is exhausted, an `Err` in the slot; where it fails at `absorb`'s
assertion (`nextScalarFail`), the call stops with `a0 = 2`, and only there. It writes its stack, the slot and the
transcript. -/
def NextScalarC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x11) t bs m ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x10) GenF.Layouts.ResultE.byteSize (proofAddr m (regs .x11)) GenF.Layouts.Proof.byteSize ∧
      ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.ResultE.byteSize)
    (fun regs m _ m' => match Model.TM.nextScalar.run t with
      | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => ResultEAt m' (regs .x10) none ∧ ¬ nextScalarFail t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a)
    (fun _ _ r' _ => r' .x10 = 2 ∧ nextScalarFail t)

/-- `grind_check`'s panic: a nonzero grind, a nonce left in the stream, and a ground challenge waiting. -/
def grindFail (bits : Nat) (t : Model.TState) : Prop :=
  bits ≠ 0 ∧ (t.proof.stream[t.streamOffset]?).isSome ∧ t.sponge.ground.isSome

/-- **`Transcript::grind_check(&mut self, bits: u32) -> Result<(), VerifierError>`** (transcript in `a0`, bits in
`a1`, below `2^32`): for every transcript `t` owning `bs`, where `Model.TM.grindCheck bits` succeeds, `Ok` (the
niche tag in `a0`) and the transcript the Model's; where it is `none` otherwise, an `Err` (another tag); where it
fails at `absorb`'s assertion (`grindFail`), the call stops with `a0 = 2`, and only there. It writes its stack and
the transcript. -/
def GrindCheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), HoldsTH env p i need
    (fun regs m => TranscPre env (regs .x2) (regs .x10) t bs m ∧ (regs .x11).toNat < 2 ^ 32)
    (fun regs m r' m' => match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
          TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
      | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ ¬ grindFail (regs .x11).toNat t)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) a)
    (fun regs _ r' _ => r' .x10 = 2 ∧ grindFail (regs .x11).toNat t)

/-- **Where a heap-using transcript method's transcript and result slot lie**, for a callee whose stack pointer is
`sp`: the transcript `t` at `a` owning `bs` (`TranscPre`), the proof's blocks in use, the transcript and its `Proof`
off the free heap; the slot's `n` bytes at `slot` writable, 8-aligned, off the free heap, apart from the transcript,
the `Proof` and the proof's blocks (the result's slices borrow those). -/
def TranscSlotPre (env : EnvH) (live bs : List Hole) (sp a slot : Word) (n : Nat) (t : Model.TState)
    (m : MachineState) : Prop :=
  (∀ b ∈ bs, b ∈ live) ∧ TranscPre env sp a t bs m ∧ OffFree env live a GenF.Layouts.Transcript.byteSize ∧
    OffFree env live (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    DstOk env sp slot n ∧ slot.toNat % 8 = 0 ∧ OffFree env live slot n ∧
    Apart slot n a GenF.Layouts.Transcript.byteSize ∧ Apart slot n (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size slot n

/-- `next_scalars`' failure: some step of `Model.TM.nextScalars n` fails at `absorb`'s assertion. -/
def nextScalarsFail : Nat → Model.TState → Prop
  | 0, _ => False
  | n + 1, t => nextScalarFail t ∨ ∃ v t', Model.TM.nextScalar.run t = some (v, t') ∧ nextScalarsFail n t'

/-- The capacities a collected `Vec<E>` of `n` elements passes through: `4`, then doubling, up to the first at
least `n` (none for `n = 0`). -/
def collectCaps (n : Nat) : List Nat :=
  if n = 0 then [] else ((List.range 64).filter fun j => j = 0 ∨ 4 * 2 ^ (j - 1) < n).map fun j => 4 * 2 ^ j

/-- **The collected `Vec<E>`'s capacity** after `n` scalars: the growth's last capacity, `0` for none. -/
def collectCap (n : Nat) : Nat := ((collectCaps n).getLast?).getD 0

/-- **`next_scalars`' peak and drift**: every buffer the growth allocates, `alignSize`-charged. -/
def collectP (n : Nat) : Nat := ((collectCaps n).map fun c => alignSize (16 * c)).sum

/-- **The `Result<Vec<E>, VerifierError>` at `a`**: `Err` the niche `2^64 - 1` in its first word; `Ok` the
`Vec<E>` of `es` owning `bufs`. -/
def ResultVecEAt (M : MachineState) (a : Word) : Option (List (Word × Word)) → List Hole → Prop
  | some es, bufs => EVecAtH M a es bufs
  | none, bufs => bufs = [] ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, its capacity `collectCap count` (a caller growing it charges from there), and the transcript `t'`;
where it is `none` without `absorb`'s panic, an `Err` and the live set as it was; it stops only without `Room` for `collectP count` or at the panic (`nextScalarsFail`). Peak and drift
`collectP count`. It writes its stack, the slot, the transcript and the heap outside the blocks in use. -/
def NextScalarsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m)
    (fun live _ _ regs m _ m' live' => match (Model.TM.nextScalars (regs .x12).toNat).run t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          ResultVecEAt m' (regs .x10) (some (vs.map Model.limbs)) bufs ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 (collectCap (regs .x12).toNat) ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧
          proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧ ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)

/-- **A result buffer's peak and drift**: its block, none for no bytes. -/
def allocP (bytes : Nat) : Nat := if bytes = 0 then 0 else alignSize bytes

/-! ### `Shared/Contracts/Merkle.lean`'s `InputOk`, `Shared/Contracts/Sumcheck.lean` -/

/-- **A read-only input of `n` bytes at `x`**: readable, off the free heap, apart from the transcript at `a` (which
the callee writes before it reads the input). -/
def InputOk (env : EnvH) (live : List Hole) (sp a x : Word) (n : Nat) : Prop :=
  ReadOk env sp x n ∧ OffFree env live x n ∧ (n = 0 ∨ Apart x n a GenF.Layouts.Transcript.byteSize)

/-- `sumcheck_round_poly`'s panic, for the equality `e`: `absorb`'s assertion in `next_scalar` (no equality),
`next_scalars` or `grind_check`, each reached only where the steps before it succeed. -/
def roundPolyFail (count : Nat) : Option E → Model.TState → Prop
  | none, t => nextScalarFail t ∨ ∃ v t₁, Model.TM.nextScalar.run t = some (v, t₁) ∧
      (nextScalarsFail (Model.usizeSub count 2) t₁ ∨
        ∃ vs t₂, (Model.TM.nextScalars (Model.usizeSub count 2)).run t₁ = some (vs, t₂) ∧
          grindFail (Model.grindingBitsRust (BitVec.ofNat 128 (Model.usizeAdd (Model.usizeSub count 1) 0))) t₂)
  | some _, t => nextScalarsFail (Model.usizeSub count 1) t ∨
      ∃ vs t₁, (Model.TM.nextScalars (Model.usizeSub count 1)).run t = some (vs, t₁) ∧
        grindFail (Model.grindingBitsRust (BitVec.ofNat 128 (Model.usizeAdd (Model.usizeSub count 1) 1))) t₁

/-- **`sumcheck`'s panic**: some round's (`roundPolyFail`), every round before it succeeding (`Model.TM.sumcheck`'s
fold, from the accumulator `acc`). -/
def sumcheckFail (count : Nat) : List (Option E) → List E × E → Model.TState → Prop
  | [], _, _ => False
  | e :: es, acc, t => roundPolyFail count e t ∨
      ∃ acc' t', (Model.TM.sumcheckRound count acc e).run t = some (acc', t') ∧ sumcheckFail count es acc' t'

/-- **`sumcheck`'s peak**, for `rounds` rounds of `count` coefficients: the point's buffer, and in a round the tail's
growth (`next_scalars` of at most `count - 1`, `collectP`), the head (`vec!` of one or two `E`s) and the
concatenation (`count` `E`s), all freed before the next round; nothing without a round. -/
def sumcheckP (count rounds : Nat) : Nat :=
  if rounds = 0 then 0
  else allocP (GenF.Layouts.E.byteSize * rounds) + collectP (count - 1) + alignSize (2 * GenF.Layouts.E.byteSize) +
    allocP (GenF.Layouts.E.byteSize * count)

/-- **`sumcheck`** (`Model.TM.sumcheck`; legacy `Spec/Transcript/Sumcheck.lean`, `SumcheckS.lean`'s equalities in the
static data), owning nothing: for every transcript `t` owning `bs`, claim `claim` and equalities `eqs`, where
`Model.TM.sumcheck claim count eqs` gives `((point, c), t')`, `Ok` with a `Vec<E>` of `point` whose buffer (none for
no round) is new and in use, the final claim `c`, and the transcript `t'`; where it is `none` without a panic, an
`Err` and the live set as it was. It stops only without `Room` for `sumcheckP` or at `absorb`'s panic
(`sumcheckFail`). Drift the point's buffer. It writes its stack, the slot, the transcript and the heap outside the
blocks in use.

`Pre`, each conjunct's reason (the capture's call sites: `verify_stacked_opening`, `table_sumcheck`,
`verify_bus_balance` (two), `verify_layer` (two), `verify_keccak` and `keccak::open` pass the slot and the transcript
on their stack, the equalities in a heap block, in the static data, or none; `count` 3, 4 or 5):
* `own = []`: it frees no block it is given.
* `TranscSlotPre`: the transcript and its proof read and written across every round's allocations; the slot (40
  bytes, `GenF.Layouts.ResultVecEE`) written last.
* `a2`, `a3`: the claim's limbs.
* `2 ≤ count`: the rounds' `count - 2` and `count - 1` do not wrap (`Model.Sim.sumcheck`'s hypothesis); a wrapped
  count would ask `next_scalars` for `2^64 - 1` scalars, past the peak.
* `a6 = |eqs|`, `InputOk`, `OptEAtH` of the equalities: an equality read at each round's start, after the previous
  round's allocations and transcript writes; each `Option<E>`'s tag `0` or `1` (the code tests the tag against `1`,
  and adds it to `count - 1` for the grind's numerator). -/
def SumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m ∧
      regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧ 2 ≤ (regs .x14).toNat ∧
      regs .x16 = BitVec.ofNat 64 eqs.length ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length) ∧
      (eqs = [] ∨ (regs .x15).toNat % 8 = 0) ∧
      ∀ k (h : k < eqs.length),
        OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs))
    (fun live _ _ regs m _ m' live' => match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧ ¬ sumcheckFail (regs .x14).toNat eqs ([], claim) t)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => sumcheckP (regs .x14).toNat (regs .x16).toNat)
    (fun regs _ => allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
    (fun _ _ _ regs _ => sumcheckFail (regs .x14).toNat eqs ([], claim) t)

end T

end Rv64mc.ProofF.Bus.Pending
