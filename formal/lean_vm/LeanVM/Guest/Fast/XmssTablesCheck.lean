module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.B1.Sig.XmssLinks
import Mathlib.Tactic.IntervalCases

/-!
# leanXMSS's literal tables own their names, by evaluation

Each table of `Fast/XmssTables.lean` holds, at each of its entries, the value of `main_loop2` that
owns the name the entry stands for in the map of the check's link (`lxOwns`, `lxMap`,
`B1/Sig/XmssLinks.lean`). The kernel evaluates each check. It imports the tables and the link's map
alone (`Fast/Firewall.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

public section

/-- Value `k` of `main_loop2` owns the name `x` in the check's map. -/
noncomputable def lxOwns (k : ℕ) (x : LxName) : Bool :=
  match lxMap.e k with
  | (.v y, true) => decide (y = x)
  | _ => false

theorem lxOwns_spec {k : ℕ} {x : LxName} (h : lxOwns k x = true) : lxMap.e k = (.v x, true) := by
  unfold lxOwns at h
  split at h
  · rename_i y he
    rw [he, of_decide_eq_true h]
  · cases h

theorem lxWin_owns : ∀ w < 5, lxOwns (lxWords.getD w 0) (.win w) = true := by
  decide +kernel

theorem lxRho_owns :
    lxOwns (lxWords.getD 5 0) (.rho 0) = true ∧ lxOwns (lxWords.getD 6 0) (.rho 1) = true := by
  decide +kernel

theorem lxGrp_owns : ∀ p < 24, lxOwns (lxWords.getD (7 + p) 0) (.grp p) = true := by
  decide +kernel

/-- The chain starts, a group at a time. -/
theorem lxStarts_owns_at (p : ℕ) (hp : p < 24) : ∀ r < 3, ∀ k < 64, ∀ j < 2,
    lxOwns (lxStartBase.getD p 0 + (lxStartRel.getD (3 * lxTabIdx p + r) []).getD k 0 + j)
      (.start (3 * p + r) k j) = true := by
  interval_cases p <;> decide +kernel

/-- The siblings. -/
theorem lxSibs_owns : ∀ z < 32, ∀ k < lxSibArms z, ∀ j < 2,
    lxOwns (lxSibBase.getD (lxSibWin z) 0 + (lxSibRel.getD (lxSibIdx z) []).getD k 0 + j)
      (.sib (lxSibWin z) k (z - 7 * lxSibWin z) j) = true := by
  decide +kernel

end
end LeanVM.Guest.Fast
