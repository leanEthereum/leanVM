/-
  LeanVM.Protocol.Whir.Fast.SubsetsCheck

  At every admissible shape, the erasure decoder tries at most four subsets and its transforms
  fit below `2^64` points.
-/

module

public import LeanVM.Protocol.Whir.Fast.Subsets
public import LeanVM.Protocol.Whir.Params.DescentCheck

/-!
# The subsets' check

Decoding on subsets tries `numSubsets s d` subsets on an agreement set of `s` columns, fewer on
more columns (`numSubsets_anti`), and the descent decodes round `j` of a level only on at least
its threshold `A − (k − j)`, the smallest at `j = 1`. `subsetsOK` checks, for every level of a
shape, at most four subsets at that threshold and `κ + R < 64` (the transforms' and the product
tree's range); `subsetsOK_all` that every admissible shape passes. `numSubsets_le_four` and
`lvC_lt64` read it on the codes.
-/

namespace LeanVM.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **The subsets' check of a shape**: every level's domain below `2^64` points and at most four
subsets at its first round's threshold. -/
def subsetsOK (μ R : ℕ) : Bool :=
  (levelsOf μ R).all fun lv ↦ decide (lv.1 + lv.2.1 < 64) &&
    decide (Fast.numSubsets (lv.2.2.2.1 - (lv.2.2.1 - 1)) (degOf lv) ≤ 4)

/-- **Every admissible shape passes.** -/
theorem subsetsOK_all : ∀ μ < Whir.maxLogStack + 1, ∀ R < 5, Whir.Admissible μ R →
    subsetsOK μ R = true := by
  decide +kernel

theorem subsetsOK_of {μ R : ℕ} (h : Whir.Admissible μ R) {lv : Lv} (hlv : lv ∈ levelsOf μ R) :
    lv.1 + lv.2.1 < 64 ∧ Fast.numSubsets (lv.2.2.2.1 - (lv.2.2.1 - 1)) (degOf lv) ≤ 4 := by
  have hok := subsetsOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  simpa using List.all_eq_true.mp hok lv hlv

/-- **At most four subsets** at every round of every level of an admissible shape. -/
theorem numSubsets_le_four {μ R : ℕ} (h : Whir.Admissible μ R) (i j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ (codesOf μ R i).ℓ) {s : ℕ} (hs : (codesOf μ R i).thr j ≤ s) :
    Fast.numSubsets s (codesOf μ R i).deg ≤ 4 := by
  have h3 := codesOf_thr h i 1 le_rfl (h1.trans h2)
  have hj : (codesOf μ R i).thr 1 ≤ (codesOf μ R i).thr j := by
    simp only [LevelCode.thr]
    omega
  refine (Fast.numSubsets_anti (by omega) (hj.trans hs)).trans ?_
  unfold codesOf at h2 ⊢
  rcases lt_or_ge i (levelsOf μ R).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi] at h2 ⊢
    have hlv := (subsetsOK_of h (List.getElem_mem hi)).2
    by_cases hm : (levelsOf μ R)[i].1 + (levelsOf μ R)[i].2.1 ≤ 64 ∧ 1 ≤ (levelsOf μ R)[i].2.1
    · rw [mkCode_eq hm]
      exact hlv
    · simp only [mkCode, hm, ↓reduceDIte] at h2
      omega
  · rw [List.getD_eq_default _ _ hi] at h2
    simp [mkCode, junkLv] at h2
    omega

/-- **Every level's domain has fewer than `2^64` points**, at every admissible shape. -/
theorem lvC_lt64 {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (lvC μ R i).1 + (lvC μ R i).2.1 < 64 := by
  unfold lvC
  dsimp only
  split_ifs with hm
  · rcases lt_or_ge i (levelsOf μ R).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact (subsetsOK_of h (List.getElem_mem hi)).1
    · rw [List.getD_eq_default _ _ hi]
      decide
  · decide

end
end LeanVM.Protocol.Whir.Params
