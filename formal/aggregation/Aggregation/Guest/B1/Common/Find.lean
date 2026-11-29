/-
  Aggregation.Guest.B1.Common.Find

  A core function found by its position, its index read off its data.
-/

module

public import Aggregation.Guest.CoreData
import Aggregation.Guest.CoreIds

/-!
# Functions by position

The function at position `j` is the one its index finds (`coreProgram_find?_at`), from
`coreProgram[j]? = some f` and `f.id = n` (by `rfl`, after `n` is known). A family of
specializations checked against a template, at positions by stable names, uses `coreRunB`
(`Common/Family.lean`).
-/

namespace LeanVM.Guest

open Core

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
end LeanVM.Guest
