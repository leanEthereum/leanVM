module

public import Statement.LeanVmVerifier

/-!
# The deployed ladders' folds

Over the `60` admissible shapes (`16 ≤ μ ≤ 30`, `1 ≤ ρ ≤ 4`), every level of the ladder folds
fewer than `32` rounds (`ladder_fold_lt`, a kernel check).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters

@[expose] public section

theorem ladder_fold_check : ((List.range 15).all fun m ↦ (List.range 4).all fun r ↦
    (Whir.ladder (m + 16) (r + 1)).all fun cfg ↦ cfg.all fun l ↦ decide (l.fold < 32)) = true := by
  decide +kernel

/-- **Every level of an admissible ladder folds fewer than `32` rounds.** -/
theorem ladder_fold_lt {μ ρ : ℕ} (h : Whir.Admissible μ ρ) {cfg : List Whir.Level}
    (hc : Whir.ladder μ ρ = some cfg) : ∀ l ∈ cfg, l.fold < 32 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Whir.minLogStack at h1
  unfold Whir.maxLogStack at h2
  have hk := ladder_fold_check
  simp only [List.all_eq_true, List.mem_range, Option.all_eq_true_iff_get,
    decide_eq_true_eq] at hk
  have := hk (μ - 16) (by omega) (ρ - 1) (by omega)
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3] at this
  simpa [hc] using this

end

end LeanVM.Ram.Price.Ext
