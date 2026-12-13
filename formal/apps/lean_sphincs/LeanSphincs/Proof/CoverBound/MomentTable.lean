module

public import LeanSphincs.Proof.CoverBound.MomentBounds

@[expose] public section

/-! The per-tree moment tables: upper bounds of `Ψ1(n)` and `Ψ2(n)` for `n ≤ 255`, as numerators over `2^128`
(`P1L`, `P2L`) and the rationals they stand for (`P1tab`, `P2tab`). -/

namespace leanSphincs.Security.H0

set_option linter.unusedSectionVars false

theorem getD_P1tab (a n : ℕ) (hn : n ≤ 255) : (P1tab a).getD n 0 = P1Q a n := by
  rw [P1tab, P1L, List.map_map, getD_map_range _ _ _ _ (by omega)]
  rfl

theorem getD_P2tab (a n : ℕ) (hn : n ≤ 255) : (P2tab a).getD n 0 = P2Q a n := by
  rw [P2tab, P2L, List.map_map, getD_map_range _ _ _ _ (by omega)]
  rfl

variable [Params]

open Concrete

theorem Ψ1R_le_tab (n : ℕ) (hn : n ≤ 255) : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := by
  rw [getD_P1tab forsHeight n hn]
  exact Ψ1R_le n

theorem Ψ2R_le_tab (n : ℕ) (hn : n ≤ 255) : Ψ2R n ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) := by
  rw [getD_P2tab forsHeight n hn]
  exact Ψ2R_le n

end leanSphincs.Security.H0
