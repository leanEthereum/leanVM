module

public import LeanVM.Pcs.Zk.AlgFacts

/-!
# Some data takes any value at a point that hides the data

For a point `p` with two cell coordinates outside `K`, the multilinear extension of the data at `p`
reaches every value of `E` (`exists_data_eval`). With it, the algebra of the layout holds for the
good challenges (`algFacts'`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs.ZkAlg

/-- A list with two elements satisfying `f` has two positions, one after the other, satisfying
`f`. -/
theorem exists_two_of_length_filter {α : Type*} (f : α → Bool) :
    ∀ l : List α, 2 ≤ (l.filter f).length →
      ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ f l[i] = true ∧ f l[j] = true
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : f a = true
    · rw [List.filter_cons_of_pos ha, List.length_cons] at h
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := l.filter f) (by omega)
      obtain ⟨hxl, hfx⟩ := List.mem_filter.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxl
      exact ⟨0, j + 1, by simp, by simpa using hj, by omega, by simpa using ha, by simpa using hfx⟩
    · rw [List.filter_cons_of_neg ha] at h
      obtain ⟨i, j, hi, hj, hij, hfi, hfj⟩ := exists_two_of_length_filter f l h
      exact ⟨i + 1, j + 1, by simpa using hi, by simpa using hj, by omega, by simpa using hfi,
        by simpa using hfj⟩

/-- A point that hides the data has two different coordinates outside `K`. -/
theorem exists_two_notMem_of_hides {n : ℕ} (p : Vector E n) (hp : Zk.hides p = true) :
    ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧ inK p[b₁] = false ∧ inK p[b₂] = false := by
  have h : 2 ≤ ((p.toList.take (n - 5)).filter fun x ↦ !inK x).length := by
    simpa [Zk.hides] using hp
  obtain ⟨i, j, hi, hj, hij, hfi, hfj⟩ := exists_two_of_length_filter _ _ h
  have hi' : i < n := by
    have := List.length_take_le (n - 5) p.toList; simp at hi; omega
  have hj' : j < n := by
    have := List.length_take_le (n - 5) p.toList; simp at hj; omega
  refine ⟨⟨i, hi'⟩, ⟨j, hj'⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega, ?_, ?_⟩
  · simpa [List.getElem_take] using hfi
  · simpa [List.getElem_take] using hfj

/-- **Some data takes any value at a point that hides the data.** -/
theorem exists_data_eval (n : Nat) (p : Vector E n) (hp : Zk.hides p = true) (value : E) :
    ∃ data : Vector K (2 ^ n), evalWords data p.toList = value := by
  obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notMem_of_hides p hp
  set w : Fin n → E := fun k ↦ p[k] with hw
  obtain ⟨V, hV⟩ := mleK_surjective_of_two w hb (notMem_range_of_inK_eq_false h₁)
    (notMem_range_of_inK_eq_false h₂) value
  refine ⟨Vector.ofFn fun i : Fin (2 ^ n) ↦ V (fun b ↦ (i : ℕ).testBit b), ?_⟩
  have hl : p.toList = List.ofFn w := by
    apply List.ext_getElem (by simp)
    intro k h₁ h₂
    simp [hw]
  rw [evalWords, hl, multilinearEval_toList, tableEval]
  have hV' : mleK V w = value := hV
  rw [← hV', mleK, mle, ← Fintype.sum_equiv (bitsEquiv n) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Vector.getElem_ofFn, bitsEquiv_val, testBit_bitsToNat, eqEval_boolPoint_bitsToNat]
  rw [mul_comm]
  rfl

/-- **The algebra of the layout** for the good challenges. -/
theorem algFacts' : AlgFacts good := algFacts exists_data_eval

end LeanPcs.Zk

end
