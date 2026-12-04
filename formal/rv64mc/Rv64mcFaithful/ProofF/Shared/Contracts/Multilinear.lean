/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

  **The frozen contracts of track F's multilinear kernels** (`waves.md` 2.3) that reach no allocator, over
  `HoldsTH` in `MemsetH`'s plain shape (`WFcommon.md` section 2): each writes only its own stack.

  A slice `&[E]` is passed as a pointer and a length (`ESliceH`): the length the list's, the elements' limbs from
  the pointer (`EListAtH`, over `GenF.Layouts.E` and T's `EAtH`), and, unless the slice is empty, the pointer
  8-aligned and the bytes in a window and outside the callee's own stack (`BytecodeNew.Cut`'s `ReadOk` for an aligned
  pointer). It may lie in the heap, in the caller's stack or in the static data; an empty slice asks nothing of its
  pointer. `ESliceH.of_eVecAtH` (`Shared/Lemmas/Slice.lean`) gives it from a `Vec<E>` (`EVecAtH`) in the heap.

  * `PolyEvalC`: `poly_eval(coefficients, point)`, `Model.polyEvalRust` (`Spec.Multilinear.PolyEval.Post`);
  * `DotC`, `EqEvalC`: `dot(left, right)`, `eq_eval(left, right)`, `Model.dotRust`, `Model.eqEvalRust`
    (`DotPost`, `EqEvalPost`, two-sided: a return implies the Model's `some`, with its value, unlike the legacy
    one-sided `Spec.Multilinear.Dot.Post`), and the exact stop of `assert_eq!` (`a0 = 2 ∧` the Model is `none`);
  * `IndexMleC`: `index_mle(point)`, `Model.indexMleRust` (`Spec.Multilinear.IndexMle.Post`).

  The owner's theorems: `Multilinear.PolyEval.total_image`, `Dot.total_image`, `EqEval.total_image`,
  `IndexMle.total_image`, each at the image's function for every `need` at least its `GenF.Needs` value.

  **Waves F3 and F4: the kernels that reach the allocator** (`WFcommon.md` sections 2 to 4), in the total forms
  `ContractTH` (`alloc`: own nothing, return the result's buffer, `FreshBufs`) and `ScopedTH` (free what they
  allocate). Each stops (`HeapStop`) only without `Room` for its peak `P`: a `Pre` excludes every panic the Model does
  not have. Pointer arguments read after an allocation are `KeptH`; an `sret` slot is `SlotH` (the caller's stack or a
  block in use the call does not own) and the frame's `Out`. Peaks and drifts charge `alignSize`. A
  `capacity_overflow` (a buffer's size past `isize::MAX`, as in `eq_above` and `eq_kernel` at 59 coordinates or more)
  is a stop without `Room` only at the image's allocator, whose heap ends below `2^63`: every owner's `total_image`
  assumes `env.alloc = AllocEnv.image`.

  * `StackOffsetsC` (F3): `stack_offsets(sizes)`, `Model.stackOffsetsRust`, `alloc`;
  * `EqAboveC` (F3): `Placement::eq_above(&self, point)`, `Model.PlacementRust.eqAbove`, `scoped`;
  * `EqKernelC` (F4): `eq_kernel(point)`, `Model.eqKernelRust`, `alloc`;
  * `MultilinearEvalEC` (F4): `multilinear_eval::<E>(mle, point)`, `Model.multilinearEvalRust`, `scoped`.

  Their owners' theorems: `Multilinear.StackOffsets.total_image`, `Multilinear.EqAbove.total_image`,
  `Multilinear.EqKernel.total_image`, `Multilinear.MultilinearEvalE.total_image`, each
  `<Name>C env (liftProg GenF.fns) GenF.Idx.<fn> need` for every `need` at least its `GenF.Needs` value.

  ## Main definitions

  * `EListAtH`, `ESliceH`, `PolyEvalC`, `DotPost`, `DotStop`, `DotC`, `EqEvalPost`, `EqEvalStop`, `EqEvalC`, `IndexMleC`
  * `stackOffsetsP`, `StackOffsetsPre`, `StackOffsetsPost`, `StackOffsetsC`
  * `eqAboveP`, `EqAbovePre`, `EqAbovePost`, `EqAboveC`
  * `eqKernelP`, `eqKernelD`, `EqKernelPre`, `EqKernelPost`, `EqKernelC`
  * `multilinearEvalEP`, `MultilinearEvalEPre`, `MultilinearEvalEPost`, `MultilinearEvalEC`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Spec.Multilinear.PolyEval
import Rv64mc.Spec.Multilinear.Dot
import Rv64mc.Spec.Multilinear.EqEval
import Rv64mc.Spec.Multilinear.IndexMle
import Rv64mc.CoreH.Contract
import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Defs

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear Rv64mc.ProofF.Shared

/-- **`es` from `ptr`**: element `k`'s limbs at `ptr + 16 k` (`EAtH`, over `GenF.Layouts.E`), the slice's end below
`2^64`. -/
def EListAtH (m : MachineState) (ptr : Word) (es : List (Word × Word)) : Prop :=
  ptr.toNat + GenF.Layouts.E.byteSize * es.length < 2 ^ 64 ∧
    ∀ k (h : k < es.length), EAtH m (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) es[k]

/-- **A slice `&[E]` at `(ptr, len)`** for a callee whose stack pointer is `sp`: `len` the length of `xs`, `xs`'s
limbs from `ptr` (`EListAtH`), and a nonempty slice's pointer 8-aligned and its bytes in a window and outside the
callee's stack. An empty slice asks nothing of its pointer (review of F1, R1-1: an empty `Vec` with capacity `0`
gives none). -/
def ESliceH (env : EnvH) (sp ptr len : Word) (xs : List E) (m : MachineState) : Prop :=
  len = BitVec.ofNat 64 xs.length ∧ EListAtH m ptr (xs.map Model.limbs) ∧
    (xs = [] ∨ (ptr.toNat % 8 = 0 ∧ inWindow ptr (GenF.Layouts.E.byteSize * xs.length) = true ∧
      (ptr.toNat + GenF.Layouts.E.byteSize * xs.length ≤ env.stackLimit.toNat ∨ sp.toNat ≤ ptr.toNat)))

/-- **`poly_eval(coefficients, point)`**: the coefficients' slice at `(a0, a1)`, the point's limbs in `a2`, `a3`;
`Model.polyEvalRust`'s limbs in `a0`, `a1`; it writes only its stack and never stops. -/
def PolyEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs pt, HoldsTH env p i need
    (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) cs m ∧
      regs .x12 = (Model.limbs pt).1 ∧ regs .x13 = (Model.limbs pt).2)
    (PolyEval.Post cs pt) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`dot`'s result, two-sided**: a return implies the Model succeeded, with the returned limbs. -/
def DotPost (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  ∃ v, Model.dotRust xs ys = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- `dot`'s stop: `assert_eq!`'s panic, only where the Model fails (the lengths differ). -/
def DotStop (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ Model.dotRust xs ys = none

/-- **`dot(left, right)`**: the slices at `(a0, a1)` and `(a2, a3)`; where `Model.dotRust` has a value, its limbs in
`a0`, `a1`, and a return only where it has one (`DotPost`); it writes only its stack, and stops (`a0 = 2`) only where
the Model fails. -/
def DotC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsTH env p i need
    (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) xs m ∧
      ESliceH env (regs .x2) (regs .x12) (regs .x13) ys m)
    (DotPost xs ys) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (DotStop xs ys)

/-- **`eq_eval`'s result, two-sided**: a return implies the Model succeeded, with the returned limbs. -/
def EqEvalPost (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  ∃ v, Model.eqEvalRust xs ys = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- `eq_eval`'s stop: `assert_eq!`'s panic, only where the Model fails (the lengths differ). -/
def EqEvalStop (xs ys : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ Model.eqEvalRust xs ys = none

/-- **`eq_eval(left, right)`**: the slices at `(a0, a1)` and `(a2, a3)`; where `Model.eqEvalRust` has a value, its
limbs in `a0`, `a1`, and a return only where it has one (`EqEvalPost`); it writes only its stack, and stops
(`a0 = 2`) only where the Model fails. -/
def EqEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsTH env p i need
    (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) xs m ∧
      ESliceH env (regs .x2) (regs .x12) (regs .x13) ys m)
    (EqEvalPost xs ys) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) (EqEvalStop xs ys)

/-- **`index_mle(point)`**: the point's slice at `(a0, a1)`; `Model.indexMleRust`'s limbs in `a0`, `a1`; it writes
only its stack and never stops. -/
def IndexMleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, HoldsTH env p i need (fun regs m => ESliceH env (regs .x2) (regs .x10) (regs .x11) xs m)
    (IndexMle.Post xs) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-! ## Waves F3 and F4: the kernels that reach the allocator -/

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Multilinear.MultilinearEvalK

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

/-- **`multilinear_eval::<E>`'s peak** for a table of `t` entries and a point of `n` coordinates: none where the
size check refuses them; else the copy `cur` and, where the first pass's `t / 2` uses reach `256`, one `Scaler`
table at a time. -/
def multilinearEvalEP (t n : Nat) : Nat :=
  if n < 64 ∧ t = 2 ^ n then
    alignSize (GenF.Layouts.E.byteSize * t) + if 256 ≤ t / 2 then alignSize (GenF.Layouts.E.byteSize * 1408) else 0
  else 0

/-- **`multilinear_eval::<E>`'s arguments**: the result's slot at `a0` (`SlotH`); the table's and the point's slices
at `(a1, a2)` and `(a3, a4)` (`ESliceH`), kept by the call (`KeptH`), each apart from the slot when nonempty (the
code stores the `Result` at the slot on return, and the post restates both slices). -/
def MultilinearEvalEPre (env : EnvH) (mle pt : List E) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * mle.length) ∧
    ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m ∧
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)

/-- **`multilinear_eval::<E>`'s result**, two-sided by `ResultEAtH`: `Ok` with `Model.multilinearEvalRust`'s value
where it has one, `Err` exactly where it fails, its payload naming a `VerifierError` variant (`ErrWordOk`; the code
stores `MultilinearSize`); both slices unchanged, for the caller's next call. -/
def MultilinearEvalEPost (env : EnvH) (mle pt : List E) (_live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ResultEAtH m' (regs .x10) (Model.multilinearEvalRust mle pt) ∧
    (Model.multilinearEvalRust mle pt = none →
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0)) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m' ∧ ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m'

/-- **`multilinear_eval::<E>(mle, point)`**, total, for every table and point: `Model.multilinearEvalRust`,
`ScopedTH` at peak `multilinearEvalEP`; it writes its stack, the slot, the allocator's static and the heap outside
the blocks in use, and stops only without `Room`. The owner's theorem: `Multilinear.MultilinearEvalE.total_image`. -/
def MultilinearEvalEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, ScopedTH env p i need (MultilinearEvalEPre env mle pt)
    (MultilinearEvalEPost env mle pt)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => multilinearEvalEP mle.length pt.length)

end Rv64mc.ProofF.Shared.Contracts
