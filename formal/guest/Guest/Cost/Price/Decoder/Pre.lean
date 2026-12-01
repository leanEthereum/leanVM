module

public import LeanVM.Ram.Price.Decoder.Lanes
public import LeanVM.Ram.Price.Decoder.PreShape
public import LeanVM.Guest.DecodeR.Decode

/-!
# The fast decoder's prices: the precondition's lists

Function `j`'s entry of the preconditions' table (`preTable`) as the lists its test walks
(`preLists`), of the deployed table's shape (`preLists_shape`, from `preTable_shape8`): at most one
entry check, at most `8` bounds and memory cells, offsets and exponents below `2^7`, logarithms'
bounds at most `34`. The compiled test is bounded in `LinkPre.lean`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Fast LeanVM.Guest.DecoderTables

@[expose] public section

/-- The lists function `j`'s precondition test walks: its entry of the table (`preTable`), none
when it has nothing to check. -/
noncomputable def preLists (j : ℕ) :
    List (ℕ × Exec.Sym) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  match preTable.getD j none with
  | none => ([], [], [])
  | some t => (t.env, t.pre, t.mem)

/-- **The lists' shape** (`preTable_shape8`). -/
theorem preLists_shape (j : ℕ) :
    (preLists j).1.length ≤ 1 ∧ (preLists j).2.1.length + (preLists j).2.2.length ≤ 8 ∧
      (∀ p ∈ (preLists j).1, p.1 < 2 ^ 7 ∧ symExp p.2 < 2 ^ 7) ∧
      (∀ p ∈ (preLists j).2.1, p.1 < 2 ^ 7 ∧ p.2 ≤ 34) ∧
      (∀ m ∈ (preLists j).2.2, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7 ∧ m.2.2 ≤ 34) := by
  unfold preLists
  split
  · simp
  · rename_i t ht
    have hmem : some t ∈ preTable.toList := by
      unfold Array.getD at ht
      split at ht
      · rw [← ht]; exact Array.getElem_mem_toList _
      · cases ht
    have hs := List.all_eq_true.mp preTable_shape8 (some t) hmem
    simp only [Option.all_some, preShape8, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨he, hpm⟩, hE⟩, hP⟩, hM⟩ := hs
    exact ⟨he, hpm, hE, hP, fun m hm ↦ ⟨(hM m hm).1.1, (hM m hm).1.2, (hM m hm).2⟩⟩

end

end LeanVM.Guest.DecodeR
