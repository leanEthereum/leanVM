/-
  Rv64mcFaithful.ProofF.Bus.Pending

  **Statements track F owns, copied verbatim for wave B2 (flagged for reconciliation).** Wave B2's contracts read
  F3's representations and callee contracts, which are not yet in this base. Each is copied here word for word, in
  namespace `Rv64mc.ProofF.Bus.Pending` instead of its owner's, from the commit named below; the lead re-points
  every use at the owner's module when F3 merges and deletes this module.

  * Track F (wave F3), `Shared/Repr/Multilinear.lean` and `Shared/Contracts/Multilinear.lean` at `0cd273a88b`, and
    `StackOffsetsPre` at `3c23e7f477` (its fifth conjunct, the slot apart from the sizes)
    (branch `formal/rv64mc-faithful-wf3`, head `d76389af93`): `PlacementAtH`, `UsizeSliceH`, `KeptH`, `SlotH`,
    `SlotOut`, `FreshBufs`; `stackOffsetsP`, `StackOffsetsPre`, `StackOffsetsPost`, `StackOffsetsC`, `eqAboveP`,
    `EqAbovePre`, `EqAbovePost`, `EqAboveC`, `eqKernelD`, `eqKernelP`, `EqKernelPre`, `EqKernelPost`, `EqKernelC`.

  Tracks L's and T's statements, copied here until the merge of `formal/rv64mc-faithful` at `4ea2b381bf`, are now
  imported from their owners (`Shared/Repr/{Layout,Transcript}.lean`, `Shared/Contracts/{Layout,Mem,Transcript,
  Runtime,Merkle,Sumcheck}.lean`), each identical to its copy; `AddScaledC` and its helpers are re-exported below so
  that `open Rv64mc.ProofF.Bus.Pending` still names them.

  * Track T (wave T4), `NextScalarsC` at `853e04f953` (branch `formal/rv64mc-faithful-wt4`), as `NextScalarsC'`: its
    `Err` post states the error word (`StreamExhausted`), which `verify_bus_balance` tests (review R3-3).
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mcFaithful.ProofF.Shared.Repr.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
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

export Rv64mc.ProofF.Shared.Contracts (HdrH growsP capTo bufCost monoCost addScaledP AddScaledPre AddScaledPost
  AddScaledC)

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

/-! ## Track T (wave T4): `NextScalarsC` at `853e04f953`

T's strengthened `next_scalars` contract (its `Err` post states the error word), under a new name until faithful has
it (branch `formal/rv64mc-faithful-wt4`). -/

section T

/-- **`Transcript::next_scalars(&mut self, count) -> Result<Vec<E>, VerifierError>`** (`sret` slot in `a0`,
transcript in `a1`, `count` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), where
`Model.TM.nextScalars count` gives `(vs, t')`, `Ok` with a `Vec<E>` of `vs` whose buffer (none when `count = 0`) is
new and in use, its capacity `collectCap count` (a caller growing it charges from there), and the transcript `t'`;
where it is `none` without `absorb`'s panic, an `Err` (the niche in the first word, `StreamExhausted` in the second,
the only error the code writes) and the live set as it was; it stops only without `Room` for `collectP count` or at
the panic (`nextScalarsFail`). Peak and drift `collectP count`. It writes its stack, the slot, the transcript and the
heap outside the blocks in use. -/
def NextScalarsC' (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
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
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (regs .x12).toNat t)
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => collectP (regs .x12).toNat) (fun regs _ => collectP (regs .x12).toNat)
    (fun _ _ _ regs _ => nextScalarsFail (regs .x12).toNat t)

end T


end Rv64mc.ProofF.Bus.Pending
