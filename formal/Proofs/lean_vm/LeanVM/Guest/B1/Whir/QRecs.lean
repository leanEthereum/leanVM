/-
  LeanVM.Guest.B1.Whir.QRecs

  A level of `open_stacked` leaves its queries' records decoded at its `level_queries` call.
-/

module

public import LeanVM.Guest.B1.Whir.Levels
public import LeanVM.Guest.B1.Place.ArmCalls
import LeanVM.Guest.WalkOsPre
import LeanVM.Guest.B1.Whir.LevelMid

/-!
# A level's query records

`LvPos`: what a level's positions need of its row: the row at the rate's selector, `level_positions`' meaning, its
squeezes covering its queries. `levelsOk_pos`: every level of `LevelsOk` has it.

`osLevel_recs`: a level's statements holding, the records at the cells its `level_queries` call receives
(`osPreQ`'s `lp`) decode positions (`QueryRecsOk`) and their window pointers name path windows (`QWins`): the rate's squeezes
(`osRates_sound`), the dispatch into `level_positions` on the same cells (`dispatch_rate`), its samples decoded
(`sq_positions`, `End.qWins_of_lp`). Nothing of the sponge or the claim enters.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- **What a level's positions need**: its row at the rate's selector, `level_positions`' meaning, its squeezes
covering its queries. -/
structure LvPos (rd : Reader) (C : CallRel) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) : Prop where
  rate : LvRate σ c lvl lv
  lp : ∀ a r, WinTabs rd (a.getD 3 0) → a.getD 4 0 = gen ^ lv.squeezes → C (osPositionsName lv) a r →
    MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r
  P1 : 1 ≤ 192 / lv.depth
  sq : lv.squeezes = sqCount (192 / lv.depth) lv.queries
  sq5 : lv.squeezes * 5 < u128Bound
  q0 : 0 < lv.queries

/-- **Every level of `LevelsOk` has its positions' facts.** -/
theorem levelsOk_pos {logN : ℕ} : ∀ (lvl : ℕ) (lvs : List OsLv) (cfg : List Whir.Level),
    LevelsOk rd C σ c logN lvl lvs cfg → ∀ i (h : i < lvs.length), LvPos rd C σ c (lvl + i) lvs[i]
  | lvl, [lv], [level], ⟨hF, hcal⟩, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨hcal.rate, hcal.lp, hF.P1, hF.sq, hF.sq5, hF.q0⟩
  | lvl, lv :: lv' :: lvs, level :: next :: cfg, ⟨hF, hcal, hrest⟩, i, hi => by
    rcases i with _ | i
    · exact ⟨hcal.rate, hcal.lp, hF.P1, hF.sq, hF.sq5, hF.q0⟩
    · have h := levelsOk_pos (lvl + 1) (lv' :: lvs) (next :: cfg) hrest i (by simpa using hi)
      rw [show lvl + (i + 1) = lvl + 1 + i by omega]
      exact h
  | _, [], _, h, _, _ => by simp [LevelsOk] at h
  | _, [_], [], h, _, _ => by simp [LevelsOk] at h
  | _, [_], _ :: _ :: _, h, _, _ => by simp [LevelsOk] at h
  | _, _ :: _ :: _, [], h, _, _ => by simp [LevelsOk] at h
  | _, _ :: _ :: _, [_], h, _, _ => by simp [LevelsOk] at h

/-- The fold rounds keep the level's queries' cells and its `level_rate` values. -/
theorem osRounds_lp_rts (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt),
    (osRounds c i n s).2.lp = s.lp ∧ (osRounds c i n s).2.rts = s.rts
  | _, 0, _ => ⟨rfl, rfl⟩
  | i, n + 1, s => by
    obtain ⟨h1, h2⟩ := osRounds_lp_rts c (i + 1) n (osRound c i s).2
    simp only [osRounds, h1, h2]
    exact ⟨rfl, rfl⟩

/-- A level's state at its positions keeps the cells and the values its `level_rate` set. -/
theorem lvPosSt_st (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (Arm.lvPosSt c lvl lv s).lp = (osRates c lvl s).2.lp ∧
      (Arm.lvPosSt c lvl lv s).rts = (osRates c lvl s).2.rts := by
  obtain ⟨h1, h2⟩ := osRounds_lp_rts c lv.foldsOff lv.folds (osRates c lvl s).2
  unfold Arm.lvPosSt
  dsimp only
  split_ifs
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-- A level's `level_queries` call receives the cells its `level_rate` set. -/
theorem osPreQ_lp (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (osPreQ c lvl lv s).lp = (osRates c lvl s).2.lp := by
  have h := (lvPosSt_st c lvl lv s).1
  unfold Arm.lvPosSt at h
  unfold osPreQ
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> exact h

/-- The squeezes of `Q` queries cover them. -/
theorem le_sqCount_mul {P : ℕ} (hP : 1 ≤ P) (Q : ℕ) : Q ≤ sqCount P Q * P := by
  unfold sqCount
  have h1 := Nat.div_add_mod (Q + P - 1) P
  have h2 := Nat.mod_lt (Q + P - 1) (show 0 < P by omega)
  rw [Nat.mul_comm] at h1
  omega

/-- **A level's records**: its statements holding, the records at the cells its `level_queries` call receives
decode positions below `2^depth`, and their window pointers name path windows. -/
theorem osLevel_recs (hwt : WinTabs rd (σ (.n osTabs))) {lvl : ℕ} {lv : OsLv} {st : OsSt}
    (hF : LvPos rd C σ c lvl lv) (hq : lv.queries ≤ 992) (hok : AllOk C rd σ (osLevel c lvl lv st).1) :
    QueryRecsOk rd (σ (.n (osPreQ c lvl lv st).lp)) lv.queries lv.depth lv.capDepth ∧
      QWins rd (lv.depth - lv.capDepth) (σ (.n (osPreQ c lvl lv st).lp)) (gen ^ (lv.queries - 1)) := by
  rw [Arm.osLevel_split, allOk_append, allOk_append] at hok
  obtain ⟨hpre, hsq, -⟩ := hok
  obtain ⟨hlp, hrts⟩ := lvPosSt_st c lvl lv st
  -- the rate's squeezes
  have hoR : AllOk C rd σ (osRates c lvl st).1 := fun s hs ↦ hpre s (by
    simp only [Arm.lvPre, List.mem_append]
    exact Or.inl (Or.inl (Or.inl hs)))
  obtain ⟨hrv, -⟩ := osRates_sound hF.rate hoR
  have hS : σ (.n (((Arm.lvPosSt c lvl lv st).rts.getLast?.getD []).getD 1 0)) = gen ^ lv.squeezes := by
    rw [hrts, osRates_rts, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hrv 1 (by native_decide)
    simp only [Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
    rw [this]
    exact gw_eq (by have := hF.sq5; simp [osRateVals]; omega)
  -- the positions' dispatch, on the same cells
  have hc := dispatch_rate hF.rate osPositionsName
    (hsq _ (show _ ∈ (osPositions c lvl (Arm.lvPosSt c lvl lv st)).1 from
      List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  have hM := hF.lp _ _ (by simpa using hwt) (by simpa using hS) hc
  obtain ⟨rs, -, -, hm, -⟩ := id hM
  have hcov : lv.queries - 1 + 1 ≤ lv.squeezes * (192 / lv.depth) := by
    have := le_sqCount_mul hF.P1 lv.queries
    have := hF.q0
    rw [hF.sq]
    omega
  have hW := End.qWins_of_lp hF.P1 hcov (by have := hF.q0; omega) hM
  have hpos := sq_positions (rd := rd) (d := lv.depth) (cd := lv.capDepth) (po := 0) (S := lv.squeezes)
    (Q := lv.queries)
    (w := fun j ↦ (σ (.n (Arm.lvPosSt c lvl lv st).word0) :: rs).getD j 0)
    (queries := σ (.n (Arm.lvPosSt c lvl lv st).lp)) (tabs := σ (.n osTabs)) hF.P1 hF.sq
    (fun j hj ↦ by simpa using hm j hj)
  rw [osPreQ_lp, ← hlp]
  refine ⟨?_, by simpa using hW⟩
  intro j hj bp hbp
  obtain ⟨h1, hlt, bp', hbp', hfr⟩ := hpos j hj
  rw [pow_zero, mul_one] at h1 hbp'
  refine ⟨_, hlt, h1, ?_⟩
  rw [loadHolds_unique hbp hbp']
  exact hfr

end
end LeanVM.Guest.B1.Whir
