/-
  LeanVM.Guest.Memory.GuestMainFree

  No function of the guest calls `main` (`mainFree_all`), from its memory check (`memAll`).
-/

module

import LeanVM.Guest.Memory.GuestMem
public import LeanVM.Core.Memory.SizeTotal
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData

/-!
# No function of the guest calls `main`

No callee of any function is `main` (`mainFree_all`).
-/

namespace LeanVM.Guest

open LeanVM.Core Core Memory

@[expose] public section

/-- No callee of function `j` is `main`. -/
noncomputable def mainFreeJ (j : ℕ) : Bool :=
  match coreProgram[j]? with
  | none => true
  | some fn => (Stmt.blockCallees fn.body).all fun g => decide (g ≠ fn_idx% «main»)

/-- **No function calls `main`**, function by function. -/
theorem mainFree_all : ∀ j < coreProgram.length, mainFreeJ j = true := by
  intro j hj
  unfold mainFreeJ
  rw [List.getElem?_eq_getElem hj, List.all_eq_true]
  exact fun g hg => decide_eq_true (memAll_callees memAll hj g hg)

end
end LeanVM.Guest
