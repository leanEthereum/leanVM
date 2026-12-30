/-
  LeanVM.Guest.B1.Whir.CHonFinRun

  What `fin_of` takes of the run, from an accepting run's honest data.
-/

module

public import LeanVM.Guest.B1.Whir.CHonInv
public import LeanVM.Guest.B1.Whir.CHonStatic
public import LeanVM.Guest.B1.Place.OsMean
import LeanVM.Guest.B1.Whir.CHonStaticAll
import LeanVM.Guest.B1.Whir.Vanish
import LeanVM.Guest.B1.Whir.Vanish
import LeanVM.Guest.B1.Whir.CHonFields0
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.LevelRun
import LeanVM.Guest.B1.Whir.SqLoop

/-!
# The finish's run facts

`RecRun h i`: what each non-final level's record holds on the run. On `hR : HonRun μ r … cfg Ls`,
at `h := hdOf μ r lanes Ls`: the finish's static facts
(`HonRun.finStatic_run`), each non-final level's record facts (`HonRun.recRun_run`), the final
polynomial's length (`HonRun.hylen`, `HonRun.hpoly`) and `fold_final_msg`'s kind (`HonRun.hffm`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- What each non-final level's record holds on the run. -/
structure RecRun (h : OsHD) (i : ℕ) : Prop where
  ix : (h.L i).ix = i
  fold : (h.L i).level.fold = ((h.c.levels.getD i default)).folds
  F : ((h.L i).osRec h.logN).F = ((h.c.levels.getD i default)).foldsOff + ((h.c.levels.getD i default)).folds
  mu : ((h.L i).osRec h.logN).mu = ((h.c.levels.getD i default)).logCols
  ql : ((h.L i).osRec h.logN).qs.length = ((h.c.levels.getD i default)).queries
  z0 : ((h.L i).osRec h.logN).z0.length = ((h.c.levels.getD i default)).logCols
  Q : ((h.c.levels.getD i default)).queries ≤ ((h.c.levels.getD i default)).squeezes * sqPer ((h.c.levels.getD i default))
  qs : ∀ k < ((h.c.levels.getD i default)).queries, ((h.L i).osRec h.logN).qs.getD k 0 =
    qwPosOf ((h.c.levels.getD i default)).depth ((h.L i).word h.logN (k / sqPer ((h.c.levels.getD i default)))) (k % sqPer ((h.c.levels.getD i default)))

theorem OsHD.recs_getD (h : OsHD) (hL : h.Ls.length = h.c.levels.length) (hyr : h.c.yrLevel + 1 = h.c.levels.length)
    {i : ℕ} (hi : i < h.c.yrLevel) : h.recs.getD i default = (h.L i).osRec h.logN := by
  have hi' : i < h.Ls.length := by omega
  simp only [OsHD.recs, lvsRecs, OsHD.L, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
    hi, ↓reduceIte, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]

theorem osNLevels_le : ∀ m < 13, osNLevels m ≤ 7 := by decide +kernel

/-- A level's rate-free columns are every rate's. -/
theorem osLvR_rateFree (m ri l : ℕ) : (osLvR m ri l).folds = (osLv m l).folds ∧
    (osLvR m ri l).vanish = (osLv m l).vanish ∧ (osLvR m ri l).logCols = (osLv m l).logCols := by
  unfold osLvR; exact ⟨rfl, rfl, rfl⟩

theorem sqCount_mul {P q : ℕ} (hP : 1 ≤ P) : q ≤ sqCount P q * P := by
  unfold sqCount
  have h1 := Nat.div_add_mod (q + P - 1) P
  have h2 := Nat.mod_lt (q + P - 1) (show 0 < P by omega)
  generalize (q + P - 1) / P = d at h1 ⊢
  generalize (q + P - 1) % P = e at h1 h2
  rw [Nat.mul_comm] at h1
  omega

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- Each level's rounds, one a fold. -/
theorem pairs_len {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).pairs.length = (Ls.getD l default).level.fold := by
  have hy := hR.yr
  by_cases hf : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · subst hf
    obtain ⟨pairs, W, hd, hpl, -⟩ := hR.last
    unfold LvAt.pairs; rw [hd]; exact hpl
  · obtain ⟨pairs, W, hd, hpl, -⟩ := hR.step (l := l) (by omega)
    unfold LvAt.pairs; rw [hd]; exact hpl

/-- Level `l`'s folds end at its offset and folds. -/
theorem s1_len {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).s1.alphas.length =
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).foldsOff +
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).folds := by
  have hy := hR.yr
  have hf : (Ls.getD l default).level.fold = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).folds := by
    by_cases e : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
    · subst e; exact hR.fin.2.1
    · exact (hR.mid (l := l) (by omega)).2.1
  rw [LvAt.s1, rsSt_alphas_length, hR.alphas _ hl, hR.pairs_len hl, hf]

/-- The final level's folds end at `nFolds`. -/
theorem fin_s1 : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s1.alphas.length =
    (osCfgR (μ - minOpenLog) (r - 1)).nFolds := by
  have hy := hR.yr
  obtain ⟨cF, -, -, -, -, -, cyl, -⟩ := hR.cand
  obtain ⟨-, -, flog, -⟩ := hR.fin
  rw [hR.s1_len (by omega)]
  omega

/-- A non-final level's record. -/
theorem rec_eq {i : ℕ} (hi : i < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    ∃ pairs W, (Ls.getD i default).d = .next pairs W ∧ (Ls.getD i default).pairs = pairs ∧
      (Ls.getD i default).osRec μ = W.osRec μ i (Ls.getD i default).level (Ls.getD i default).s1
        (Ls.getD i default).F (Ls.getD i default).alphas ∧
      NextOk μ i (Ls.getD i default).level (Ls.getD i default).s1 (Ls.getD i default).F
        (Ls.getD i default).R W := by
  obtain ⟨pairs, W, hd, -, -, -, hok, -⟩ := hR.step hi
  have hpr : (Ls.getD i default).pairs = pairs := by unfold LvAt.pairs; rw [hd]
  refine ⟨pairs, W, hd, hpr, by unfold LvAt.osRec; rw [hd, hR.ix (by have := hR.yr; omega)], ?_⟩
  rw [LvAt.s1, LvAt.F, hpr]
  exact hok

theorem rec_F {i : ℕ} (hi : i < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    ((Ls.getD i default).osRec μ).F =
      (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).foldsOff + (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).folds := by
  have hy := hR.yr
  obtain ⟨pairs, W, -, -, he, -⟩ := hR.rec_eq hi
  rw [he]
  exact hR.s1_len (by omega)

theorem rec_mu {i : ℕ} (hi : i < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    μ - (Ls.getD i default).s1.alphas.length = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).logCols := by
  have hy := hR.yr
  obtain ⟨-, -, hm, -⟩ := hR.mid hi
  rw [hR.s1_len (by omega)]
  exact hm

/-- A non-final level's `LvFin`. -/
theorem lvFin {i : ℕ} (hi : i < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    LvFin (osCfgR (μ - minOpenLog) (r - 1)) (finLv (osCfgR (μ - minOpenLog) (r - 1)) i) (finLv (osCfgR (μ - minOpenLog) (r - 1)) (i + 1)) := by
  have hy := hR.yr
  have hm : μ - minOpenLog < ligNSizes := hR.m13
  have hn : i < osNLevels (μ - minOpenLog) := by rw [← osCfgR_levels_length _ (r - 1)]; omega
  have hv := vanish_allR (ri := r - 1) hm hn
  have e : finLv (osCfgR (μ - minOpenLog) (r - 1)) i = osLvR (μ - minOpenLog) (r - 1) i :=
    (osLvR_eq_getD hn).symm
  obtain ⟨-, -, -, h1, -, -, -, hqu, -, -, -, -, h2, -, -, -, -, -, -, -, h3, -, -, -, -, -, -, -, -,
    h4, h5, h6, h7, h8, -, -, h9⟩ := hR.mid hi
  rw [← e] at hv
  exact ⟨h4, h5, h6, h7, h3, Nat.le_of_succ_le h1, h8, h2, hqu, h9, vanish_val hv, vanish_inv hv⟩

/-- **The finish's static facts.** -/
theorem finStatic_run :
    FinStatic (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T (hdOf μ r lanes Ls).recs := by
  show FinStatic (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T (hdOf μ r lanes Ls).recs
  have hy := hR.yr
  have hL := hR.len
  obtain ⟨cF, -, -, -, cn2, cyr, cyl, -, -, clane, cmu, -, -⟩ := hR.cand
  obtain ⟨pairs, W, hd, -, -, -, hok, -⟩ := hR.last
  have hpr : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hfw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw = W := by unfold LvAt.fw; rw [hd]
  rw [← hpr] at hok
  have hs1 := hR.fin_s1
  have hm11 : μ - minOpenLog < 13 := hR.m13
  have hHS := honStatic_all _ _ hm11 hR.r4
  set Lf := Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default
  refine ⟨cn2, by rw [osCfgR_levels_length]; exact osNLevels_le _ hm11, cyr, cyl, ?_, fun i hi ↦ hR.lvFin hi,
    hs1, ?_, clane, cmu, fun i hi ↦ ?_, fun i hi ↦ hHS.mid hi⟩
  · show (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel).length = _
    simp only [lvsRecs, List.length_map, List.length_take]; omega
  · show (tailRun Lf.fw.pairs (Lf.F3 μ).state (hdOf μ r lanes Ls).cl1F).1.length = _
    rw [tailRun_length, hfw, hok.plen2]
    show μ - Lf.s1.alphas.length = _
    rw [hs1]; omega
  · rw [(hdOf μ r lanes Ls).recs_getD hL hy hi]
    exact hR.rec_F hi

/-- **Each non-final level's record facts.** -/
theorem recRun_run : ∀ i < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel, RecRun (hdOf μ r lanes Ls) i := by
  intro i hi
  obtain ⟨pairs, W, hd, -, he, hok⟩ := hR.rec_eq hi
  obtain ⟨-, hf, -, -, hdep, hq, -, -, hP, hsq, -⟩ := hR.mid hi
  have hmu := hR.rec_mu hi
  have hdep' : (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).depth = (Ls.getD i default).dp μ := by
    rw [hdep]; show _ = μ - (Ls.getD i default).s1.alphas.length + _; rw [hmu]
  refine ⟨hR.ix (by have := hR.yr; omega), hf, hR.rec_F hi, ?_, ?_, ?_, ?_, ?_⟩
  · show ((Ls.getD i default).osRec μ).mu = _
    rw [he]; exact hmu
  · show ((Ls.getD i default).osRec μ).qs.length = _
    rw [LvAt.osRec_qs _ _ hd, LvAt.qs_length, hq]; rfl
  · show ((Ls.getD i default).osRec μ).z0.length = _
    rw [he]
    show (W.ood (Ls.getD i default).F (μ - (Ls.getD i default).s1.alphas.length)).length =
      (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).logCols
    rw [NextW.ood, oodPt, squeezeN_length, hmu]
  · show (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).queries ≤
      (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default)).squeezes * sqPer (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD i default))
    rw [hsq]; exact sqCount_mul hP
  · intro k hk
    show ((Ls.getD i default).osRec μ).qs.getD k 0 = _
    rw [LvAt.osRec_qs _ _ hd]
    exact LvAt.qs_getD_eq _ _ hdep' hq k hk

/-- `2 ^ yrLog = yrLen`. -/
theorem hylen : 2 ^ (hdOf μ r lanes Ls).c.yrLog = (hdOf μ r lanes Ls).c.yrLen := hR.cand.2.2.2.2.2.2.2.1

/-- The final polynomial holds `yrLen` words. -/
theorem hpoly : (hdOf μ r lanes Ls).Lf.fw.poly.length = (hdOf μ r lanes Ls).c.yrLen := by
  obtain ⟨cF, -, -, -, -, -, cyl, cylen, -⟩ := hR.cand
  obtain ⟨pairs, W, hd, -, -, -, hok, -⟩ := hR.last
  have hfw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw = W := by unfold LvAt.fw; rw [hd]
  show (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw.poly.length = _
  rw [hfw, hok.flen, rsSt_alphas_length, hR.alphas _ (by have := hR.yr; omega)]
  have hs := hR.fin_s1
  rw [LvAt.s1, rsSt_alphas_length, hR.alphas _ (by have := hR.yr; omega)] at hs
  have hpr : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).pairs = pairs := by
    unfold LvAt.pairs; rw [hd]
  rw [hpr] at hs
  rw [hs, show μ - (osCfgR (μ - minOpenLog) (r - 1)).nFolds = (osCfgR (μ - minOpenLog) (r - 1)).yrLog by omega, cylen]
  rfl

/-- `fold_final_msg`'s kind. -/
theorem hffm : osKindOf (foldFinalMsgName (hdOf μ r lanes Ls).c.yrLog) =
    some (.ffm (hdOf μ r lanes Ls).c.yrLog) := by
  have hm := hR.cand.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [foldFinalMsgNames, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  show osKindOf (foldFinalMsgName (osCfgR (μ - minOpenLog) (r - 1)).yrLog) =
    some (.ffm (osCfgR (μ - minOpenLog) (r - 1)).yrLog)
  rcases hm with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> decide

end HonRun

end
end LeanVM.Guest.B1.Whir
