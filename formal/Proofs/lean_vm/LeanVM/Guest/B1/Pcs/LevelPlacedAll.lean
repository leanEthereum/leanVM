/-
  LeanVM.Guest.B1.Pcs.LevelPlacedAll

  `pcs_level` is complete, placed, its tree's statement discharged.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelPlaced
public import LeanVM.Guest.B1.Pcs.LevelTreePlaced
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `pcs_level`, placed, from the accepted level alone

`pcs_level_placed` takes its tree's placed statement. Here the tree's is proved (`levelTreeKid`),
so the level's statement holds of every accepted level, where the level's shape has its words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **`pcs_level` is complete, placed**, at level `i` of `2^n` words, a level before the final
one, on the accepted level `H`, within the words of the level's shape. -/
theorem pcs_level_placedAll (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1
    < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i) {v : ℕ}
    (hv : (levelShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    PcsLevelPlaced cert H n i := by
  obtain ⟨vs, -, hvk, -⟩ := levelShp_eval hv
  exact pcs_level_placed hR h16 h32 hi hok
    (levelTreeKid hR h16 h32 (by omega) hok hok.rows hok.walk (hvk 4 (by omega))) hv

end
end LeanVM.Guest.B1.Pcs
