/-
  LeanVM.Guest.B1.Pcs.FinalPlacedAll

  `pcs_final` is complete, placed, on an accepted final level.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalPlaced
public import LeanVM.Guest.B1.Pcs.LevelTreePlaced
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `pcs_final`, placed, on an accepted final level

`pcs_final_placed_of_tree` takes the tree's placed statement; `finalTreeKid` gives it from the
accepted level's rows and walk.

* **`pcs_final_placed`**: `PcsFinalPlaced H n` from `H.Ok n` and the words of `finalShp`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier hiding Layout
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **`pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`, where
`v` is the words of `finalShp`: its tree's placed statement is the accepted level's. -/
theorem pcs_final_placed (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n) {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    PcsFinalPlaced cert H n := by
  obtain ⟨vs, -, hvk, -⟩ := finalShp_eval hv
  exact pcs_final_placed_of_tree hR h16 h32 hok
    (finalTreeKid hR h16 h32 hok hok.rows hok.walk (hvk 4 (by omega))) hv

end
end LeanVM.Guest.B1.Pcs
