/-
  LeanVM.Guest.B2C.FnIdx

  A compiled function by its index: its code is the program's, and its core function's name finds it.
-/

module

import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.CoreData
import LeanVM.Guest.CoreIds
import all LeanVM.Guest.Data.Functions
public import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.CheckSound

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

theorem functions_lengthC : Data.functions.length = nFns := by decide +kernel

theorem fnOf_memC {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [nth_eq (functions_lengthC ▸ h)]
  exact List.getElem_mem _

theorem idxOf_coreOf {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : idxOf (coreOf j).id = some j := by
  have hl : j - 1 < coreProgram.length := by have := coreProgram_length_succ; omega
  have hc : coreOf j = coreProgram[j - 1] := by unfold coreOf; exact nth_eq hl
  rw [hc, coreProgram_getElem_id hl, Nat.sub_add_cancel h1]
  exact idxOf_of_lt h1 h2

end
end LeanVM.Guest.B2C
