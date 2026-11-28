/-
  LeanVM.Guest.B2C.FnIdx

  A compiled function by its index: its code is the program's, and its core function's name finds it.
-/

module

public import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreNames
import all LeanVM.Guest.Data.Functions

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

theorem functions_lengthC : Data.functions.length = nFns := by decide +kernel

theorem nth_getD {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), listElementOrDefault l n d =
    l.getD n d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: as, n + 1, d => nth_getD as n d

theorem fnOf_memC {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [nth_eq (functions_lengthC ▸ h)]
  exact List.getElem_mem _

theorem idxOf_coreOf {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : idxOf (coreOf j).name = some j := by
  have hl : j - 1 < coreProgram.length := by
    have := coreProgram_length
    have : nFns = fn_count% := rfl
    omega
  have hc : coreOf j = coreProgram[j - 1] := by unfold coreOf; exact nth_eq hl
  unfold idxOf Core.Program.indexOf?
  rw [hc]
  have : coreProgram.findIdx? (·.name == coreProgram[j - 1].name) = some (j - 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hl, by simp, fun k hk he ↦ ?_⟩
    have hn := coreProgram_names_nodup
    have hk' : k < (coreProgram.map (·.name)).length := by simp; omega
    have hj' : j - 1 < (coreProgram.map (·.name)).length := by simp; omega
    have := (List.Nodup.getElem_inj_iff hn (hi := hk') (hj := hj')).mp (by simpa using he)
    omega
  rw [this]
  simp only [Option.map_some, Option.some.injEq]
  omega

end
end LeanVM.Guest.B2C
