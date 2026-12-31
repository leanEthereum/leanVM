module

public import NativeRustcVm.Rodata
import Common.FieldLaws

/-!
# The forms' terms, for the kernel to evaluate

`TERMS` compares with rustc's bytes by evaluation (`Rodata/Items/Forms.lean` of each architecture). As the
specification writes a form, each coefficient is a power of `x` (`gpow`) by squarings, then times one and plus zero in
`E` for every sum it goes through, and the kernel redoes this for each byte it reads. `termsFast` is `Data.terms` with
the powers below `x^64` as shifted ones (`gpowFast`) and the sums merging the coefficients as they are (`addFast`).
-/

namespace NativeRustcVm.Data

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- `x^e`, `e` below `64`. -/
def shiftedOne (e : Nat) : E := ⟨⟨(1 : UInt64) <<< e.toUInt64⟩, 0, 0⟩

/-- `gpow`, by a shift below `x^64`. -/
def gpowFast (e : Nat) : E := if e < 64 then shiftedOne e else gpow e

/-- `addTerm`, a new monomial's coefficient kept as it is. -/
def mergeFast : List (List Nat × E) → List Nat → E → List (List Nat × E)
  | [], m, c => [(m, c)]
  | (m', c') :: rest, m, c =>
    if m' = m then (m', c' + c) :: rest else (m', c') :: mergeFast rest m c

/-- `Form.add`, by `mergeFast`. -/
def addFast (f g : Form) : Form := ⟨g.terms.foldl (fun acc t ↦ mergeFast acc t.1 t.2) f.terms⟩

end

public theorem gpow_eq : gpow = gpowFast := by
  have hs : ∀ e < 63, shiftedOne e * gen = shiftedOne (e + 1) := by decide +kernel
  have h : ∀ e < 64, gpow e = shiftedOne e := fun e he ↦ by
    induction e with
    | zero => exact pow_zero gen
    | succ e ih => rw [← hs e (by omega), ← ih (by omega)]; exact pow_succ gen e
  funext e
  unfold gpowFast
  split
  · exact h e ‹_›
  · rfl

public theorem addTerm_eq : addTerm = mergeFast := by
  funext l m c
  induction l with
  | nil => simp [addTerm, mergeFast]
  | cons t rest ih => simp only [addTerm, mergeFast, ih]

public theorem add_eq : Form.add = addFast := by
  funext f g
  simp only [Form.add, Form.addScaled, addFast, addTerm_eq, one_mul]

@[expose] public section

/-- `Data.terms`, its coefficients by `gpowFast` and `addFast`. -/
def termsFast : { ts : List Term // Data.terms = ts } := by
  refine ⟨?ts, ?h⟩
  case h =>
    delta Data.terms allForms allTuples tuplesOf LeanVM.Protocol.Verifier.tables
    delta flushesArith flushesSet flushesDeref flushesJump flushesKeccak selectedLimb
    delta Form.sum Form.prod Form.col
    rw [add_eq, gpow_eq]

end

end NativeRustcVm.Data
