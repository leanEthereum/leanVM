/-
  LeanVM.Guest.B1.LeanPcs.OpenPlacedAll

  `lean_pcs_open` is complete, placed, on every accepted opening proof, from the deployed runs alone.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenPlaced
public import LeanVM.Guest.B1.LeanPcs.LevelsPlaced
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `lean_pcs_open`, placed, on every accepted opening proof

`lean_pcs_open_placed` takes the placed statements of `lean_pcs_level` and `lean_pcs_final` on every accepted
level. They are `lean_pcs_level_placed` and `lean_pcs_final_placed`, at the words of their shapes, which
are kids of `openShp`'s.

* `levelsShp_words`, `levelShp_words`, `finalShp_words`: every level's shape and the final
  level's have a bound, from the opening's.
* **`lean_pcs_open_placedAll`**: `LeanPcsOpenPlaced`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open _root_.LeanPcs

public section

variable {cert : FnId → V → ℕ}

/-- The levels of the first loop have bounds where the loop's shape has one. -/
theorem levelsShp_words {n : ℕ} : ∀ (m j v : ℕ),
    (levelsShp n m j).eval true wcertOf Deployed.fs = some v →
    ∀ k < m, ∃ w, (levelShp n (j + k)).eval true wcertOf Deployed.fs = some w
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, j, v, hv, k, hk => by
    rw [levelsShp] at hv
    obtain ⟨_, hm, -⟩ := Shp.eval_node_some hv
    obtain ⟨a, _, ha, hb, -⟩ := Shp.evalL_cons_some hm
    obtain ⟨r, _, hr, -, -⟩ := Shp.evalL_cons_some hb
    cases k with
    | zero => exact ⟨a, ha⟩
    | succ k =>
      obtain ⟨w, hw⟩ := levelsShp_words m (j + 1) r hr k (Nat.lt_of_succ_lt_succ hk)
      exact ⟨w, by rw [← hw, Nat.add_assoc, Nat.add_comm 1 k]⟩

/-- **Every level before the final one has a bound**, at every size. -/
theorem levelShp_words {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n) :
    ∃ v, (levelShp n i).eval true wcertOf Deployed.fs = some v := by
  obtain ⟨_, h⟩ := openKids_words h16 h32
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨v1, _, h1, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨v2, _, h2, -, -⟩ := Shp.evalL_cons_some h
  cases i with
  | zero => exact ⟨v1, h1⟩
  | succ i =>
    obtain ⟨w, hw⟩ := levelsShp_words (levelCount n - 2) 1 v2 h2 i (by omega)
    exact ⟨w, by rw [← hw, Nat.add_comm 1 i]⟩

/-- **The final level has a bound**, at every size. -/
theorem finalShp_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∃ v, (finalShp n (levelCount n - 1)).eval true wcertOf Deployed.fs = some v := by
  obtain ⟨_, h⟩ := openKids_words h16 h32
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨v3, _, h3, -, -⟩ := Shp.evalL_cons_some h
  exact ⟨v3, h3⟩

/-- **`lean_pcs_open` is complete, placed, on every accepted opening proof** (`LeanPcsOpenPlaced`). -/
theorem lean_pcs_open_placedAll (hR : B1.VerifySub.DeployedRuns cert) : LeanPcsOpenPlaced cert :=
  lean_pcs_open_placed hR
    (fun _ _ _ h16 h32 hi hok ↦
      let ⟨_, hv⟩ := levelShp_words h16 h32 hi
      lean_pcs_level_placed hR h16 h32 hi hok hv)
    (fun _ _ h16 h32 hok ↦
      let ⟨_, hv⟩ := finalShp_words h16 h32
      lean_pcs_final_placed hR h16 h32 hok hv)

end
end LeanVM.Guest.B1.LeanPcs
