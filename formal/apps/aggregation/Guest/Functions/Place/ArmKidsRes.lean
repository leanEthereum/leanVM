/-
  Guest.Functions.Place.ArmKidsRes

  `open_stacked`'s residual callees with their demands.
-/

module

public import Guest.Functions.Place.ArmKids
import Mathlib.Data.List.GetD

/-!
# The arm's residual calls

`kidOk_res`, `kidOk_slow`: non-final level `l`'s `level_residual` and `level_residual_slow`, complete with
no demand.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

/-! ## The residuals' names -/

/-- Each level's residual frames name its `level_residual` and its `level_residual_slow`. -/
theorem resFrames_names (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (mats : List OsMat) (k j : ℕ), j < lvs.length →
      (∃ x ∈ resFrames c rts tch ich bd ls la lvl lvs mats k, x.2.1 = osResidualName (lvs.getD j default)) ∧
        ∃ x ∈ resFrames c rts tch ich bd ls la lvl lvs mats k, x.2.1 = osSlowName c (lvs.getD j default)
  | _, [], _, _, _, h => absurd h (by simp)
  | lvl, lv :: rest, mats, k, 0, _ => by
    rw [resFrames]
    exact ⟨⟨_, List.mem_append_left _ (by unfold resFrames1; exact List.mem_cons_self), rfl⟩,
      ⟨_, List.mem_append_left _ (by
        unfold resFrames1; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩⟩
  | lvl, lv :: rest, mats, k, j + 1, h => by
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ :=
      resFrames_names c rts tch ich bd ls la (lvl + 1) rest _ _ j (by simpa using h)
    rw [resFrames]
    exact ⟨⟨x, List.mem_append_right _ hx, by simpa using ex⟩, ⟨y, List.mem_append_right _ hy, by simpa using ey⟩⟩

/-- **A non-final level's `level_residual` and `level_residual_slow` are the arm's callees.** -/
theorem res_names {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {l : ℕ} (hl : l < (osCfgR m ri).yrLevel) :
    osResidualName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) ∧
      osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) := by
  obtain ⟨hBall, -, -, -, -⟩ := armBody_ok ri hm
  have hdo : ∀ s ∈ osBodyA (osCfgR m ri), DispOk (fun _ ↦ ofK (addressOfIndex ri)) s := by
    intro s hs
    match s, hs with
    | .dispatch x fs' a r, hs =>
      have hb' : bodyOkS (.dispatch x fs' a r) = true := by
        simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
      obtain ⟨-, hl4⟩ := bodyOkS_dispatch hb'
      exact ⟨ri, by omega, by omega, rfl⟩
    | .atom _, _ => trivial
    | .call .., _ => trivial
    | .callIf .., _ => trivial
    | .ite .., _ => trivial
    | .match_ .., _ => trivial
    | .ret _, _ => trivial
  have hlv : ((osCfgR m ri).levels.take (osCfgR m ri).yrLevel).getD l default = osLvA (osCfgR m ri) l := by
    simp [List.getD_eq_getElem?_getD, hl]
  have hfin : ∀ x ∈ resFrames (osCfgR m ri) _ _ _ _ _ _ 0 ((osCfgR m ri).levels.take (osCfgR m ri).yrLevel) _ _,
      x ∈ finFrames (fun _ ↦ ofK (addressOfIndex ri)) (osCfgR m ri) := fun x hx ↦ by
    unfold finFrames
    dsimp only
    rw [osFinishA_callSF]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hmem : ∀ x ∈ finFrames (fun _ ↦ ofK (addressOfIndex ri)) (osCfgR m ri), x.2.1 ∈ osCalleeNames (osCfgR m ri) :=
    fun x hx ↦ by
      have h := osKids_names hdo (Main.mkCall _ x) (by
        rw [osBodyA_calls]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hx))))
      rwa [mkCall_f'] at h
  have hj : l < ((osCfgR m ri).levels.take (osCfgR m ri).yrLevel).length := by
    have := arm_yr m hm ri
    simp only [List.length_take]
    omega
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := resFrames_names _ _ _ _ _ _ _ 0 _ _ _ l hj
  rw [hlv] at ex ey
  exact ⟨ex ▸ hmem x (hfin x hx), ey ▸ hmem y (hfin y hy)⟩

/-! ## The finish's values -/

theorem flatMap3_length {α : Type} (f : ℕ → List α) (hf : ∀ l, (f l).length = 3) :
    ∀ y, ((List.range y).flatMap f).length = 3 * y
  | 0 => rfl
  | y + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap3_length f hf y, List.flatMap_singleton,
      hf]
    ring

theorem flatMap3_getD {α : Type} (f : ℕ → List α) (hf : ∀ l, (f l).length = 3) (d : α) :
    ∀ y l i, l < y → i < 3 → ((List.range y).flatMap f).getD (3 * l + i) d = (f l).getD i d
  | 0, _, _, h, _ => absurd h (by omega)
  | y + 1, l, i, hl, hi => by
    have hL := flatMap3_length f hf y
    have ih := flatMap3_getD f hf d y
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases hy : l < y
    · rw [List.getElem?_append_left (by omega)]
      exact ih l i hy hi
    · obtain rfl : l = y := by omega
      rw [List.getElem?_append_right (by omega), hL, show 3 * l + i - 3 * l = i by omega]

/-- **The finish's level-`l` values**: entry `i` of its three, past `fold_final_msg`'s and the basis rows'. -/
theorem osFinCVA_getD {c : OsCfg} {b : ℕ} {own : List (List E)} {D : ℕ → OsLvData} {res : E} {l i : ℕ}
    (hl : l < c.yrLevel) (hi : i < 3) :
    (osFinCVA c b own D res).getD (1 + c.yrLevel + 3 * l + i) [] =
      [[osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b (osIxBdA c) * gen ^ (l * ligColsCap),
          osPtrA c b osIxHsA * gen ^ (l * hsStride), (D l).mu,
          gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          (osLrRetA c own l (D l).mu).1, (osLrRetA c own l (D l).mu).2],
        [osLaA c own l, zeroOf (osLaA c own l)],
        [osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxFchA * gen ^ (osLvA c l).resFoldOff, osPtrA c b (osIxTchA c), (D l).lam,
          osZA c own l, gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          osSlowRetA c own l (D l).lam (osZA c own l)]].getD i [] := by
  have h := flatMap3_getD (fun l ↦ [[osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b (osIxBdA c) * gen ^ (l * ligColsCap),
          osPtrA c b osIxHsA * gen ^ (l * hsStride), (D l).mu,
          gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          (osLrRetA c own l (D l).mu).1, (osLrRetA c own l (D l).mu).2],
        [osLaA c own l, zeroOf (osLaA c own l)],
        [osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxFchA * gen ^ (osLvA c l).resFoldOff, osPtrA c b (osIxTchA c), (D l).lam,
          osZA c own l, gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          osSlowRetA c own l (D l).lam (osZA c own l)]]) (fun _ ↦ rfl) [] c.yrLevel l i hl hi
  unfold osFinCVA
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_range]
  rw [show 1 + c.yrLevel + 3 * l + i - (c.yrLevel + 1) = 3 * l + i by omega]
  exact h

/-- Level `l`'s `μ` and `λ` do not read the sponge's pointers. -/
theorem osLvDA_withP (c : OsCfg) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osLvDA c (Sp.withP P) l).mu = (osLvDA c Sp l).mu ∧ (osLvDA c (Sp.withP P) l).lam = (osLvDA c Sp l).lam := by
  unfold osLvDA
  simp only [osLvStA_withP]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-! ## The residuals, placed -/

/-- **Non-final level `l`'s `level_residual` on the buffers at `b0`**, complete at words `L'` holding and spanning the
callees' words. -/
theorem res_completeAtO {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (hyr : c.yrLevel < c.levels.length)
    (hqw : osPosTotal c ≤ qWins) {l : ℕ} (hl : l < c.yrLevel) (hLv : LvFacts c l) {Bd : Option ℕ}
    (hE : LrAtOq fs cert κ (osResidualName (osLvA c l)) (osLvA c l).logCols (osLvA c l).folds
      (osLvA c l).highBits (osLvA c l).queries Bd) (b0 : ℕ) (Lin L' : Layout) (M : E)
    (hR : ∀ i, RegionL (osLkA c b0 H.own Lin) i → RegionL L' i)
    (hM : ∀ rd, MemL rd L' → MemL rd (osLkA c b0 H.own Lin)) :
    CompleteAtO fs cert κ (osResidualName (osLvA c l)) L'
      [osPtrA c b0 osIxQposA * gen ^ (osLvA c l).posOff, osPtrA c b0 (osIxBdA c) * gen ^ (l * ligColsCap),
        osPtrA c b0 osIxHsA * gen ^ (l * hsStride), M, gen ^ ((osLvA c l).queries / resBatch),
        gen ^ ((osLvA c l).queries % resBatch)]
      (Returns [(osLrRetA c H.own l M).1, (osLrRetA c H.own l M).2]) Bd := by
  have hlen : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have hjl : l < c.levels.length := by omega
  obtain ⟨-, -, -, hpo, hqS, -, -, -, -, -, hcols, hfolds⟩ := id hLv
  have h6 : 6 < (osSizesL c).length := by omega
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hbd : osIxBdA c < (osSizesL c).length := by unfold osIxBdA; omega
  have hlen6 : (osOwnA H.own 6).length = c.levels.length * hsStride := by
    rw [osOwnA, forall₂_getD_len H.own_len h6]; rfl
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hlenB : (osOwnA H.own (osIxBdA c)).length = c.levels.length * ligColsCap := by
    rw [osOwnA, forall₂_getD_len H.own_len hbd, osIxBdA,
      show 15 + c.yrLevel = 11 + c.yrLevel + 4 by omega, osSizesL_hi hyr.le 4]
    rfl
  have hstep : ∀ (w j' : ℕ), j' < c.levels.length → ∀ t < w, j' * w + t < c.levels.length * w :=
    fun w j' hj' t ht ↦ by
      have : (j' + 1) * w ≤ c.levels.length * w := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at this; omega
  have hpos : ∀ i < (osLvA c l).queries, (osLvA c l).posOff + i < osPosTotal c :=
    fun i hi ↦ posOff_add_lt hjl hpo (lt_of_lt_of_le hi hqS)
  obtain ⟨fo, hfo⟩ := osFold_fn H hjl hLv
  have hret : osLrRetA c H.own l M = lrRet (osLvA c l).queries (osLvA c l).logCols (osLvA c l).folds
      (osLvA c l).highBits (fun s ↦ (osOwnA H.own (osIxBdA c)).getD (l * ligColsCap + s) 0)
      ((List.range (osLvA c l).folds).map fun i ↦ (osOwnA H.own osIxHsA).getD (l * hsStride + i) 0)
      (fun i ↦ (osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + i) 0) fo M := by
    unfold osLrRetA lrRet
    exact congrArg _ (List.map_congr_left fun i hi ↦ by rw [hfo i (List.mem_range.mp hi)])
  rw [hret]
  have hptr : ∀ e o t, (osPtrA c b0 e * gen ^ o).limb 0 * addressOfIndex t =
      addressOfIndex (baseA c b0 e + (o + t)) := fun e o t ↦ by
    rw [osPtrA_mul, limb_ofK_addr, Nat.add_assoc]
  have hMF : qMark ≤ qFold := by decide
  refine hE L' (osPtrA c b0 osIxQposA * gen ^ (osLvA c l).posOff)
    (osPtrA c b0 (osIxBdA c) * gen ^ (l * ligColsCap)) (osPtrA c b0 osIxHsA * gen ^ (l * hsStride))
    M (fun s ↦ (osOwnA H.own (osIxBdA c)).getD (l * ligColsCap + s) 0)
    (fun i ↦ (osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + i) 0) fo
    ((List.range (osLvA c l).folds).map fun i ↦ (osOwnA H.own osIxHsA).getD (l * hsStride + i) 0)
    (by simp) (fun q hq' t ht ↦ ?_) (fun t ht ↦ ?_) (fun rd hlow hm ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact ⟨_, hptr osIxQposA _ t, hR _ (regionL_lkA_q (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega)
        (Or.inl (by have := hpos t ht; omega)))⟩
    · exact ⟨_, hptr (osIxBdA c) _ t, hR _ (regionL_lkA_buf hlen hbd (by simp only [osIxBdA, osIxQposA]; omega)
        (by rw [← osOwnA, hlenB]; exact hstep _ _ hjl _ (lt_of_lt_of_le ht hcols)))⟩
    · exact ⟨_, hptr osIxHsA _ t, hR _ (regionL_lkA_buf hlen h6 (by decide)
        (by rw [← osOwnA, hlen6]; exact hstep _ _ hjl _ (lt_of_lt_of_le ht hfolds)))⟩
  · exact ⟨_, hptr osIxQposA _ (qFold + t), hR _ (regionL_lkA_q
      (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega) (Or.inr (by omega)))⟩
  · have hM' := osMemA_of_lk hlen (hM rd hm)
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · exact osMemA_load_mul_q hM' h10 (by rw [hlenQ]; have := hpos i hi; omega)
        (Or.inl (by have := hpos i hi; omega))
    · have := osMemA_load_mul_q (o := (osLvA c l).posOff) (t := qFold + i) hM' h10
        (by rw [hlenQ]; have := hpos i hi; omega) (Or.inr (by omega))
      rwa [hfo i hi, show qFold + (osLvA c l).posOff + i = (osLvA c l).posOff + (qFold + i) by omega]
    · exact osMemA_load_mul hM' hbd (by simp only [osIxBdA, osIxQposA]; omega)
        (by rw [hlenB]; exact hstep _ _ hjl _ (lt_of_lt_of_le hs hcols))
    · have hv : ((List.range (osLvA c l).folds).map fun i ↦
          (osOwnA H.own osIxHsA).getD (l * hsStride + i) 0).getD t 0 =
          (osOwnA H.own osIxHsA).getD (l * hsStride + t) 0 := by
        rw [List.getD_eq_getElem _ _ (by simpa using ht)]
        simp
      rw [hv]
      exact osMemA_load_mul hM' h6 (by decide)
        (by rw [hlen6]; exact hstep _ _ hjl _ (lt_of_lt_of_le (by simpa using ht) hfolds))

/-- **Non-final level `l`'s `level_residual_slow` on the buffers at `b0`**, complete at words `L'` holding and spanning
the callees' words. -/
theorem slow_completeAtO {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (hyr : c.yrLevel < c.levels.length)
    (hqw : osPosTotal c ≤ qWins) {l : ℕ} (hl : l < c.yrLevel) (hLv : LvFacts c l) (hsf : SlowFacts c)
    {Bd : Option ℕ}
    (hE : LsAtO fs cert κ (osSlowName c (osLvA c l)) (osLvA c l).queries (osLvA c l).prefixLen c.yrLog
      (osLvA c l).vanish Bd) (b0 : ℕ) (Lin L' : Layout) (lam : E)
    (hR : ∀ i, RegionL (osLkA c b0 H.own Lin) i → RegionL L' i)
    (hM : ∀ rd, MemL rd L' → MemL rd (osLkA c b0 H.own Lin)) :
    CompleteAtO fs cert κ (osSlowName c (osLvA c l)) L'
      [osPtrA c b0 osIxQposA * gen ^ (osLvA c l).posOff, osPtrA c b0 osIxFchA * gen ^ (osLvA c l).resFoldOff,
        osPtrA c b0 (osIxTchA c), lam, osZA c H.own l, gen ^ ((osLvA c l).queries / resBatch),
        gen ^ ((osLvA c l).queries % resBatch)]
      (Returns [osSlowRetA c H.own l lam (osZA c H.own l)]) Bd := by
  have hlen : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have hjl : l < c.levels.length := by omega
  obtain ⟨-, -, -, hpo, hqS, -⟩ := hLv
  obtain ⟨hyl, hsl⟩ := hsf
  obtain ⟨hfo, -, -⟩ := hsl l hl
  have h2 : 2 < (osSizesL c).length := by omega
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have htc : osIxTchA c < (osSizesL c).length := by unfold osIxTchA; omega
  have hlen2 : (osOwnA H.own 2).length = c.nFolds := by
    rw [osOwnA, forall₂_getD_len H.own_len h2]; rfl
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal c + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hlenT : (osOwnA H.own (osIxTchA c)).length = yrLogCap := by
    rw [osOwnA, forall₂_getD_len H.own_len htc, osIxTchA,
      show 12 + c.yrLevel = 11 + c.yrLevel + 1 by omega, osSizesL_hi hyr.le 1]
    rfl
  have hpos : ∀ i < (osLvA c l).queries, (osLvA c l).posOff + i < osPosTotal c :=
    fun i hi ↦ posOff_add_lt hjl hpo (lt_of_lt_of_le hi hqS)
  unfold osSlowRetA
  refine hE L' _ _ _ _ _ _ _ (zeroOf_01 _) (fun q hq' t ht ↦ ?_) (fun rd hlow hm ↦ ?_)
  · have hptr : ∀ e o t, (osPtrA c b0 e * gen ^ o).limb 0 * addressOfIndex t =
        addressOfIndex (baseA c b0 e + (o + t)) := fun e o t ↦ by
      rw [osPtrA_mul, limb_ofK_addr, Nat.add_assoc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl <;> simp only at ht
    · exact ⟨_, hptr osIxQposA _ t, hR _ (regionL_lkA_q (by rw [← osOwnA, hlenQ]; have := hpos t ht; omega)
        (Or.inl (by have := hpos t ht; omega)))⟩
    · exact ⟨_, hptr osIxFchA _ t, hR _ (regionL_lkA_buf hlen h2 (by decide) (by rw [← osOwnA, hlen2]; omega))⟩
    · exact ⟨_, limb_ofK_addr _ t, hR _ (regionL_lkA_buf hlen htc (by simp only [osIxTchA, osIxQposA]; omega)
        (by rw [← osOwnA, hlenT]; omega))⟩
  · have hM' := osMemA_of_lk hlen (hM rd hm)
    refine ⟨fun i hi ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact osMemA_load_mul_q hM' h10 (by rw [hlenQ]; have := hpos i hi; omega)
        (Or.inl (by have := hpos i hi; omega))
    · simp only [ht, ↓reduceIte]
      exact osMemA_load_mul hM' h2 (by decide) (by rw [hlen2]; omega)
    · simp only [show ¬ ((osLvA c l).prefixLen + t < (osLvA c l).prefixLen) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact osMemA_load hM' htc (by simp only [osIxTchA, osIxQposA]; omega) (by rw [hlenT]; omega)

/-! ## The calls -/

/-- The callees' words of a call hold and span the buffers and the caller's. -/
theorem kidLin_lk (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (name : FnId) (fp : ℕ)
    (K : OsKidK) (q : List ℕ) :
    (∀ i, RegionL (osLkA (osCfgR m ri) (fp + fs name) H.own Lin) i →
        RegionL ((osKidD fs cert H name Lin fp K).Lin q) i) ∧
      ∀ rd, MemL rd ((osKidD fs cert H name Lin fp K).Lin q) → MemL rd (osLkA (osCfgR m ri) (fp + fs name) H.own Lin) :=
  ⟨fun _ h ↦ regionL_append_left (regionL_append_left h),
    fun _ h ↦ (Main.memL_append.mp (Main.memL_append.mp h).1).1⟩

/-- **Non-final level `l`'s `level_residual`, complete with no demand.** -/
theorem kidOk_res (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.res l) := by
  intro ps
  have hyr := arm_yr m A.hm ri
  have hjl : l < (osCfgR m ri).levels.length := by omega
  have hLv := armLv_ok A.hm A.hri l hjl
  have hE := A.hlr l hl (res_names A.hm A.hri hl).1
  have hV : ∀ fps, osKVAt fs cert H name fp fps (.res l) =
      [osPtrA (osCfgR m ri) (fp + fs name) osIxQposA * gen ^ (osLvA (osCfgR m ri) l).posOff,
        osPtrA (osCfgR m ri) (fp + fs name) (osIxBdA (osCfgR m ri)) * gen ^ (l * ligColsCap),
        osPtrA (osCfgR m ri) (fp + fs name) osIxHsA * gen ^ (l * hsStride), (osLvDA (osCfgR m ri) H.Sp l).mu,
        gen ^ ((osLvA (osCfgR m ri) l).queries / resBatch), gen ^ ((osLvA (osCfgR m ri) l).queries % resBatch),
        (osLrRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).mu).1,
        (osLrRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).mu).2] := fun fps ↦ by
    unfold osKVAt
    rw [osKV, ← Nat.add_zero (1 + (osCfgR m ri).yrLevel + 3 * l), osFinCVA_getD hl (by omega),
      (osLvDA_withP _ _ _ l).1]
    rfl
  rw [show (osKidD fs cert H name Lin fp (.res l)).args ps = _ from (osKidD_args H name Lin fp _ ps).trans
    (by rw [hV])]
  refine CompleteAtDem.out (CompleteAtDem.monoV (completeAtDem_of_dtbr
    (rets := [(osLrRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).mu).1,
      (osLrRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).mu).2])
    (T := fun rd t ↦ armXT rd t ∧ t.total fs ≤ Bk t.name) (B := Bk (osResidualName (osLvA (osCfgR m ri) l)))
    fun p ↦ ?_) (le_max_right _ _) ?_) ?_
  · obtain ⟨hR, hM⟩ := kidLin_lk H name fp (.res l) (ps ++ [p])
    exact (((res_completeAtO H (by omega) (armPos_ok m A.hm ri A.hri) hl hLv hE (fp + fs name) Lin _ _ hR
      hM).toB.toDTB.toR.monoN le_rfl fun _ _ hn _ ↦ armXT_of_not (by
        rw [hn]; exact armExactS_lr (hLv.2.2.1 hl).1))).withTotal
  · intro rd t _ _ _ _ h Bk' hB
    cases hB
    exact h
  · rintro p r Lo Ld ⟨rfl, rfl, rfl⟩
    rw [osKidD_Out, hV]
    exact ⟨rfl, rfl, rfl⟩

/-- **Non-final level `l`'s `level_residual_slow`, complete with no demand.** -/
theorem kidOk_slow (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.slow l) := by
  intro ps
  have hyr := arm_yr m A.hm ri
  have hjl : l < (osCfgR m ri).levels.length := by omega
  have hLv := armLv_ok A.hm A.hri l hjl
  have hsf := armSlow_ok A.hm A.hri
  have hE := A.hls l hl (res_names A.hm A.hri hl).2
  have hV : ∀ fps, osKVAt fs cert H name fp fps (.slow l) =
      [osPtrA (osCfgR m ri) (fp + fs name) osIxQposA * gen ^ (osLvA (osCfgR m ri) l).posOff,
        osPtrA (osCfgR m ri) (fp + fs name) osIxFchA * gen ^ (osLvA (osCfgR m ri) l).resFoldOff,
        osPtrA (osCfgR m ri) (fp + fs name) (osIxTchA (osCfgR m ri)), (osLvDA (osCfgR m ri) H.Sp l).lam,
        osZA (osCfgR m ri) H.own l, gen ^ ((osLvA (osCfgR m ri) l).queries / resBatch),
        gen ^ ((osLvA (osCfgR m ri) l).queries % resBatch),
        osSlowRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).lam (osZA (osCfgR m ri) H.own l)] :=
    fun fps ↦ by
      unfold osKVAt
      rw [osKV, osFinCVA_getD hl (by omega), (osLvDA_withP _ _ _ l).2]
      rfl
  rw [show (osKidD fs cert H name Lin fp (.slow l)).args ps = _ from (osKidD_args H name Lin fp _ ps).trans
    (by rw [hV])]
  refine CompleteAtDem.out (CompleteAtDem.monoV (completeAtDem_of_dtbr
    (rets := [osSlowRetA (osCfgR m ri) H.own l (osLvDA (osCfgR m ri) H.Sp l).lam (osZA (osCfgR m ri) H.own l)])
    (T := fun rd t ↦ armXT rd t ∧ t.total fs ≤ Bk t.name)
    (B := Bk (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) l))) fun p ↦ ?_) (le_max_right _ _) ?_) ?_
  · obtain ⟨hR, hM⟩ := kidLin_lk H name fp (.slow l) (ps ++ [p])
    exact (((slow_completeAtO H (by omega) (armPos_ok m A.hm ri A.hri) hl hLv hsf hE (fp + fs name) Lin _ _ hR
      hM).toB.toDTB.toR.monoN le_rfl fun _ _ hn _ ↦ armXT_of_not (by
        rw [hn]; exact (hsf.2 l hl).2.1))).withTotal
  · intro rd t _ _ _ _ h Bk' hB
    cases hB
    exact h
  · rintro p r Lo Ld ⟨rfl, rfl, rfl⟩
    rw [osKidD_Out, hV]
    exact ⟨rfl, rfl, rfl⟩

end
end LeanVM.Guest.Functions.Arm
