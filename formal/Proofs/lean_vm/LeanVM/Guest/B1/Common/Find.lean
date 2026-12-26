/-
  LeanVM.Guest.B1.Common.Find

  A core function found by its position, its index read off its data, and `find% «f»`, the function
  of stable name `f` found by its index.
-/

module

public import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreIds
public import LeanVM.KernelRfl

/-!
# Functions by position

The function at position `j` is the one its index finds (`coreProgram_find?_at`), from
`coreProgram[j]? = some f` and `f.id = n`. A proof that names a function writes `find% «f»`: the
kernel alone reads the position, so no proof depends on it. The other form,
`coreProgram_find?_at (j := idx% «f») rfl`, has the elaborator walk the list to position `j`: it
builds at a small `j` and fails at the elaborator's recursion depth at a large one. A family of
specializations checked against a template, at positions by stable names, uses `coreRunB`
(`Common/Family.lean`).
-/

namespace LeanVM.Guest

open LeanVM.Core Core

@[expose] public section

/-- **The function at position `j` is found by its index.** -/
theorem coreProgram_find?_at {n : FnId} {j : ℕ} {f : Fn} (hj : coreProgram[j]? = some f)
    (hn : f.id = n := by rfl) : coreProgram.find? n = some f := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  subst hn
  exact coreProgram_find_getElem h

/-- `l[j]?` by the recursors: a step of `List.rec` and one of `Nat.casesOn` per entry before `j`, where the kernel
reduces `l[j]?` through its structural recursion. -/
noncomputable def nthR {α : Type} (l : List α) : ℕ → Option α :=
  List.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none) (fun a _ ih j ↦ Nat.casesOn j (some a) ih) l

theorem nthR_eq {α : Type} : ∀ (l : List α) (j : ℕ), nthR l j = l[j]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => nthR_eq l j

/-- **The function at position `j` is found by its index**, its position read by `nthR`. -/
theorem coreProgram_find?_nth {n : FnId} {j : ℕ} {f : Fn} (hj : nthR coreProgram j = some f)
    (hn : f.id = n := by rfl) : coreProgram.find? n = some f :=
  coreProgram_find?_at ((nthR_eq _ _).symm.trans hj) hn

end

/-- `find% «f»`: `coreProgram` finds the function of stable name `f` at its index, a proof of
`coreProgram.find? fn_idx% «f» = some fn% «f»`. The kernel alone checks the position and the index
(`coreProgram_find?_nth`, `kernel_rfl`), once per function and module. -/
macro:max "find% " f:ident : term =>
  `(coreProgram_find?_nth (n := fn_idx% $f) (j := idx% $f) (f := fn% $f) (by kernel_rfl) (by kernel_rfl))

end LeanVM.Guest
