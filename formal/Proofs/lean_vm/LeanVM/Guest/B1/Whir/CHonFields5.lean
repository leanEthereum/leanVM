/-
  LeanVM.Guest.B1.Whir.CHonFields5

  OsHonest's marks, folds and final folds: the queries' cells on the honest run.
-/

module

public import LeanVM.Guest.B1.Whir.CHonFields4
public import LeanVM.Guest.B1.Whir.Vanish
import LeanVM.Guest.B1.Whir.CHonRes
import LeanVM.Guest.B1.Whir.CHonFinRun
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonStaticAll
import LeanVM.Guest.B1.Whir.CHonFields0
import Mathlib.Data.List.GetD

/-!
# The queries' marks and folds

`HonRun.finFold`: at the final level, each query's fold is the final polynomial's value, as
`final_folds` evaluates it (`FinOk.req` with `ffVal_eq_novelEval`). `HonRun.own_mark`,
`HonRun.own_fold`: a query's mark and fold in the queries' cells. `HonRun.fld_marks`,
`fld_folds`, `fld_finals`: OsHonest's fields.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem word0_ofK (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  simp only [word, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The final level's folds are the final polynomial's values**, as `final_folds` evaluates them
from the normalized polynomial (`ffVal`). -/
theorem finFold : ∀ k < ((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ).length,
    foldRow (lanesOf (baseIndex (lvBase (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).folds
        (((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase.map (·.leaf)).getD k [])) (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).alphas =
      ffVal ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols (hdOf μ r lanes Ls).hsFC
        (eOfNat (((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ).getD k 0)) := by
  intro k hk
  have hy := hR.yr
  have hm := hR.m13
  have hyl : (osCfgR (μ - minOpenLog) (r - 1)).yrLevel < osNLevels (μ - minOpenLog) := by
    rw [← osCfgR_levels_length _ (r - 1)]; omega
  have hB := hR.lvb (l := (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) (by omega)
  obtain ⟨-, -, -, hylen, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvanv, -, h64, hlc, -⟩ := hR.fin
  obtain ⟨pairs, W, hd, -, -, -, hfin, -⟩ := hR.last
  set L := (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default) with hL
  set lv := (osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hlv
  have hpr : L.pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hfw : L.fw = W := by unfold LvAt.fw; rw [hd]
  have hqs : L.qs μ = W.qs (rsF L.s L.S pairs)
      (μ - (rsSt L.s L.S pairs).alphas.length + L.level.logInvRate) L.level.queries := by
    rw [← hpr]; unfold LvAt.qs; simp only [hd]
  have hph : L.phase = W.phase := by unfold LvAt.phase; rw [hd]
  have hal : L.alphas = rsAlphas L.s L.S pairs := by rw [← hpr]
  have hmu : μ - (rsSt L.s L.S pairs).alphas.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLog := by
    rw [← hpr]; exact hB.mu.trans hlc
  have hk' : k < (W.qs (rsF L.s L.S pairs)
      (μ - (rsSt L.s L.S pairs).alphas.length + L.level.logInvRate) L.level.queries).length := by
    rw [← hqs]; exact hk
  have ho : k < W.phase.length := by rw [hfin.plen]; exact hk'
  have hreq := (hfin.req k hk' ho).trans
    (congrArg (fun m ↦ Verifier.novelEval W.poly (Verifier.subspaceAt m _)) hmu)
  -- the fold
  rw [hqs, hph, hal, List.getD_eq_getElem _ _ hk', getD_map_lt _ _ _ ho, lvBase, lanesOf_baseIndex,
    ← hR.fin.2.1, hreq, hlc]
  -- the final polynomial
  have hpl : W.poly.length = 2 ^ (osCfgR (μ - minOpenLog) (r - 1)).yrLog := by rw [hfin.flen, hmu]
  have hlv' : lv = osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel :=
    (osLvR_eq_getD hyl).symm
  have hvan : vanishOk (osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel).vanish
      ((osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel).logCols + 1) = true :=
    vanish_allR (ri := r - 1) hm hyl
  rw [← hlv', hlc] at hvan
  have hv : ∀ i < (osCfgR (μ - minOpenLog) (r - 1)).yrLog,
      (osVals (lrVo (osCfgR (μ - minOpenLog) (r - 1)).yrLog) (osCfgR (μ - minOpenLog) (r - 1)).yrLog).getD i 0 = ofK ((subspaceRoots (osCfgR (μ - minOpenLog) (r - 1)).yrLog).getD i 0) := fun i hi ↦ by
    have hvanE : lv.vanish = lrVo (osCfgR (μ - minOpenLog) (r - 1)).yrLog := hvanv
    rw [← hvanE, osVals_getD hi, word_eOfNat, eOfNat, vanish_val hvan i hi.le]
  refine (ffVal_eq_novelEval h64 _ W.poly (hdOf μ r lanes Ls).hsFC hv hpl ?_ (fun c' hc ↦ ?_)).symm
  · simp only [OsHD.hsFC, List.length_map, List.length_range, hpl, hylen]
    rfl
  · have hc' : c' < (osCfgR (μ - minOpenLog) (r - 1)).yrLen := by rw [← hylen, ← hpl]; exact hc
    simp only [OsHD.hsFC]
    rw [getD_map_lt _ _ _ (by simp only [List.length_range]; exact hc'), List.getElem_range, word0_ofK]
    obtain ⟨-, rf2, -⟩ := osLvR_rateFree (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel
    have hs := hsScale_final hm c'
    rw [osLvFin, ← rf2, ← hlv'] at hs
    show (hdOf μ r lanes Ls).Lf.fw.poly.getD c' 0 * ofK (K.ofBits (hsScale lv.vanish
      (osCfg (μ - minOpenLog)).yrLog c' 1)) = _
    rw [hs]
    show L.fw.poly.getD c' 0 * _ = _
    rw [hfw]
    rfl

/-- A level's queries fit its squeezes. -/
theorem q_le_sq {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) := by
  have hB := hR.lvb hl
  have := sqCount_mul (P := 192 / ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth) (q := ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) hB.P1
  rwa [← hB.sq] at this

/-- **Query `k`'s mark** in the queries' cells. -/
theorem own_mark {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {k : ℕ} (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD (qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) 0 =
      markOf (Ls.getD l default).phase (lqOdd ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries (lvBase l)) k := by
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m13 hR.r4
  have hQ := lt_of_lt_of_le hk (hR.q_le_sq hl)
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have : ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff +
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) ≤
      osPosTotal (hdOf μ r lanes Ls).c := htop l hl
  have := hS.posWins
  have := OsHD.qMark_eq
  have := OsHD.qFold_eq
  have h9 := (hdOf μ r lanes Ls).qry_size hS
  rw [(hdOf μ r lanes Ls).own_word (e := qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) (hS.headLt (j := 8) (by omega)) (by rw [h9]; omega),
    OsHD.ownW_qry]
  exact (hdOf μ r lanes Ls).qry_mark hS hl hQ

/-- **Query `k`'s row's fold** in the queries' cells. -/
theorem own_fold {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {k : ℕ} (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD (qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) 0 =
      foldRow (lanesOf (baseIndex (lvBase l)) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).folds
        (((Ls.getD l default).phase.map (·.leaf)).getD k [])) (Ls.getD l default).alphas := by
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m13 hR.r4
  have hQ := lt_of_lt_of_le hk (hR.q_le_sq hl)
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have : ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff +
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) ≤
      osPosTotal (hdOf μ r lanes Ls).c := htop l hl
  have := hS.posWins
  have := OsHD.qMark_eq
  have := OsHD.qFold_eq
  have h9 := (hdOf μ r lanes Ls).qry_size hS
  rw [(hdOf μ r lanes Ls).own_word (e := qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) (hS.headLt (j := 8) (by omega)) (by rw [h9]; omega),
    OsHD.ownW_qry]
  exact (hdOf μ r lanes Ls).qry_fold hS hl hQ

/-- **OsHonestA's `marks`.** -/
theorem fld_marks {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
        (qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + opSlot (Ls.getD l default).phase j) 0 =
      oqMark (lqOdd ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base) j := by
  rw [hR.own_mark hl (hR.fld_op hl hj).2.1.1, markOf_slot (by rwa [hR.phase_length hl]),
    (hR.cdpd hl).2.2.2]

/-- A query at a path's position has its opening. -/
theorem phase_at {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) {k : ℕ}
    (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) (hqk : ((Ls.getD l default).qs μ).getD k 0 = opPos (Ls.getD l default).phase j) :
    ((Ls.getD l default).phase.map (·.leaf)).getD k [] = opRow (Ls.getD l default).phase j := by
  obtain ⟨o, ho, -, -, e1, e2, -⟩ := hR.opAt hl hj
  have hkp : k < (Ls.getD l default).phase.length := by rw [hR.phase_length hl]; exact hk
  have hpk : (Ls.getD l default).phase[k].leafIndex = o.leafIndex := by
    rw [e1, ← hqk, hR.qs_of_phase hl (List.getElem?_eq_getElem hkp)]
  have heq : (Ls.getD l default).phase[k] = o :=
    (hR.agreeAt hl).byPosition ((Ls.getD l default).phase[k].leafIndex, (Ls.getD l default).phase[k])
      (List.mem_map.mpr ⟨_, List.getElem_mem hkp, rfl⟩) (o.leafIndex, o)
      (List.mem_map.mpr ⟨_, ho, rfl⟩) hpk
  rw [getD_map_lt _ _ _ hkp, heq, e2]

/-- A level's `opening_queries` folds its level's folds. -/
theorem oqSA_folds {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).folds =
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).folds := by
  obtain ⟨-, -, hfolds, -⟩ := (hR.lvb hl).qsh
  rw [oqSA, oq_folds, hfolds]

/-- **OsHonestA's `folds`.** -/
theorem fld_folds {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
        (qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + opSlot (Ls.getD l default).phase j) 0 =
      foldRow (lanesOf (baseIndex (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base)
        (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).folds (opRow (Ls.getD l default).phase j))
        (Ls.getD l default).alphas := by
  obtain ⟨hs, hq⟩ := (hR.fld_op hl hj).2.1
  rw [hR.own_fold hl hs, hR.phase_at hl hj hs hq, (hR.cdpd hl).2.2.2, hR.oqSA_folds hl]

/-- **OsHonestA's `finals`.** -/
theorem fld_finals {j : ℕ} (hj : j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).queries) :
    foldRow (lanesOf (baseIndex (oqSA (osCfgR (μ - minOpenLog) (r - 1)) (osCfgR (μ - minOpenLog) (r - 1)).yrLevel).base)
        (oqSA (osCfgR (μ - minOpenLog) (r - 1)) (osCfgR (μ - minOpenLog) (r - 1)).yrLevel).folds (opRow (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j))
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).alphas =
      ffVal ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols (hdOf μ r lanes Ls).hsFC
        (eOfNat (opPos (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j)) := by
  have hy := hR.yr
  have hl : (osCfgR (μ - minOpenLog) (r - 1)).yrLevel < (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by omega
  obtain ⟨hs, hq⟩ := (hR.fld_op hl hj).2.1
  have h := hR.finFold (opSlot (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j) (by rw [LvAt.qs_length, (hR.lvb hl).q]; exact hs)
  rw [hR.phase_at hl hj hs hq, hq] at h
  rw [(hR.cdpd hl).2.2.2, hR.oqSA_folds hl]
  exact h

end HonRun

end
end LeanVM.Guest.B1.Whir
