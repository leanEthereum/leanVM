/-
  LeanVM.Guest.CoreIds

  The core program's functions are numbered in order (`Fn.id`), so a function is found by its index.
-/

module

public import LeanVM.Guest.CoreData

/-!
# Function indices

Function `j` of `coreProgram` (from `0`) has the index `j + 1` (`coreProgram_ids`, one kernel evaluation): the
indices are distinct (`coreProgram_ids_nodup`) and `coreProgram.find?` finds each function at its own
(`coreProgram_find_getElem`).
-/

namespace LeanVM.Guest

open LeanVM.Core Core

@[expose] public section

theorem coreProgram_getElem_id {j : ℕ} (h : j < coreProgram.length) : coreProgram[j].id = j + 1 := by
  have h' := congrArg (·[j]?) coreProgram_ids
  simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some] at h'
  rw [List.getElem?_range' (by rw [← coreProgram_length]; exact h)] at h'
  rw [Option.some.injEq, Nat.one_mul, Nat.add_comm] at h'
  exact h'

theorem coreProgram_ids_nodup : (coreProgram.map (·.id)).Nodup := by
  rw [coreProgram_ids]
  exact List.nodup_range' (s := 1) (n := core_count%) (step := 1) (by decide)

private theorem find_getElem_of_nodup :
    ∀ {l : List Fn}, (l.map (·.id)).Nodup → ∀ {j : ℕ} (h : j < l.length),
      l.find? (fun g ↦ g.id == l[j].id) = some l[j]
  | [], _, j, h => absurd h (Nat.not_lt_zero _)
  | g :: l, hn, j, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases j with
    | zero => simp
    | succ j =>
      have hj : j < l.length := Nat.lt_of_succ_lt_succ h
      have hne : g.id ≠ (l[j]'hj).id := fun e ↦
        hn.1 (List.mem_map.mpr ⟨l[j], List.getElem_mem hj, e.symm⟩)
      have hb : (g.id == (l[j]'hj).id) = false := by simpa using hne
      rw [List.getElem_cons_succ, List.find?_cons, hb]
      exact find_getElem_of_nodup hn.2 hj

theorem coreProgram_find_getElem {j : ℕ} (h : j < coreProgram.length) :
    coreProgram.find? coreProgram[j].id = some coreProgram[j] :=
  find_getElem_of_nodup coreProgram_ids_nodup h

/-- **Function `j` (from `0`) is found at the index `j + 1`.** -/
theorem coreProgram_find_succ {j : ℕ} (h : j < coreProgram.length) :
    coreProgram.find? (j + 1) = some coreProgram[j] := by
  rw [← coreProgram_getElem_id h]
  exact coreProgram_find_getElem h

end
end LeanVM.Guest
