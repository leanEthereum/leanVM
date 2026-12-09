module

public import LeanVM.Guest.Fast.SpWotsTables
public import LeanVM.Guest.B1.Sig.SphincsSig
import Mathlib.Tactic.IntervalCases
-- `spCalls_eq` reads the body; they also keep `lake-build.py --dev`'s kernel on this module
-- (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core
public import LeanVM.Guest.Pack.sp_wots.Core

/-!
# leanSPHINCS's literal tables own their names, by evaluation

Each table of `Fast/SpWotsTables.lean` holds, at each of its entries, the value that owns the name
the entry stands for in the map of its function's link (`ownsAt`, `B1/Sig/SphincsSig.lean`), and
each layer's call of `sp_wots` is the body's piece that is the call (`sphCallOf`). The kernel
evaluates each check. It imports the tables and the links alone (`Fast/Firewall.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1.Sig

public section

theorem spRand_owns :
    ownsAt sphMap spRandPos (.rand 0) = true ∧
      ownsAt sphMap (spRandPos + 1) (.rand 1) = true := by
  decide +kernel

theorem spFwin_owns :
    ∀ c < 28, ∀ w < 3, ownsAt sphMap (spFwin.getD (3 * c + w) 0) (.fwin c w) = true := by
  decide +kernel

theorem spSec_owns : ∀ c < 28, ∀ k < 16, ∀ j < 2,
    ownsAt sphMap (spFwin.getD (3 * c) 0 + spSecRel.getD k 0 + j) (.fsec c k j) = true := by
  decide +kernel

/-- FORS's siblings, a tree at a time. -/
theorem spFors_owns_at (c : ℕ) (hc : c < 28) : ∀ z < 10, ∀ k < 16, ∀ j < 2,
    ownsAt sphMap (spFwin.getD (3 * c + pathWin z) 0 + (spForsRel.getD z []).getD k 0 + j)
      (.fsib c z k j) = true := by
  interval_cases c <;> decide +kernel

theorem spLwin_owns :
    ∀ l < 3, ∀ w < 3, ownsAt sphMap (spLwin.getD (3 * l + w) 0) (.lwin l w) = true := by
  decide +kernel

theorem spLayer_owns :
    ∀ l < 3, ∀ z < layerHeightN l, ∀ k < winArms (layerHeightN l) (pathWin z), ∀ j < 2,
      ownsAt sphMap
        (spLwin.getD (3 * l + pathWin z) 0 + (spLayerRel.getD (10 * l + z) []).getD k 0 + j)
        (.lsib l z k j) = true := by
  decide +kernel

theorem spCtr_owns :
    ∀ l < 3, ∀ t < 4, ownsAt sphMap (spCtrPos.getD (4 * l + t) 0) (.ctr l t) = true := by
  decide +kernel

/-- Each layer's call of `sp_wots`, its arguments' and returns' values. -/
theorem spCalls_eq : ∀ l < 3,
    sphCallOf l = ((spCallArgs.getD l []).map .n, (spCallRets.getD l []).map .n) := by
  decide +kernel

theorem spGroups_owns : ∀ p < 24, ownsAt spMap (spGroups.getD p 0) (.group p) = true := by
  decide +kernel

/-- `sp_wots`' chain starts, a group at a time. -/
theorem spStarts_owns_at (p : ℕ) (hp : p < 24) : ∀ r < 3, ∀ k < 64, ∀ j < 2,
    ownsAt spMap (spGroups.getD p 0 + (spStartRel.getD (3 * spTabIdx p + r) []).getD k 0 + j)
      (.start (3 * p + r) k j) = true := by
  interval_cases p <;> decide +kernel

end
end LeanVM.Guest.Fast
