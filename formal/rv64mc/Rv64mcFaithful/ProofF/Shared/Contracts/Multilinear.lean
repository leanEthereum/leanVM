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

  ## Main definitions

  * `EListAtH`, `ESliceH`, `PolyEvalC`, `DotPost`, `DotStop`, `DotC`, `EqEvalPost`, `EqEvalStop`, `EqEvalC`, `IndexMleC`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Spec.Multilinear.PolyEval
import Rv64mc.Spec.Multilinear.Dot
import Rv64mc.Spec.Multilinear.EqEval
import Rv64mc.Spec.Multilinear.IndexMle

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

end Rv64mc.ProofF.Shared.Contracts
