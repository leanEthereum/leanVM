/-
  Guest.Functions.Whir.CHonFields5

  OsHonest's marks, folds and final folds: the queries' cells on the honest run.
-/

module

public import Guest.Functions.Whir.CHonFields4
public import Guest.Functions.Whir.HsScale
import Guest.Functions.Whir.CHonRes
import Guest.Functions.Whir.CHonFinRun
import Guest.Functions.Whir.CHonMemLv
import Guest.Functions.Whir.CHonStaticAll
import Guest.Functions.Whir.CHonFields0
import Mathlib.Data.List.GetD

/-!
# The queries' marks and folds

`HonRun.finFold`: at the final level, each query's fold is the final lane's value, as
`final_folds` evaluates it (`FinOk.req` with `ffVal_eq_novelEval`). `HonRun.own_mark`,
`HonRun.own_fold`: a query's mark and fold in the queries' cells. `HonRun.fld_marks`,
`fld_folds`, `fld_finals`: OsHonest's fields.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol Pcs LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Parameters Common.Transcript

@[expose] public section

theorem word0_ofK (n : ℕ) : word n 0 = ofK (K.ofBits n) := by
  simp only [word, K.ofBits_zero]
  exact (ofK_eq_ofLimbs _).symm

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The final level's folds are the final lane's values**, as `final_folds` evaluates them from
the normalized lane (`ffVal`). -/
theorem finFold : ∀ k < ((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ).length,
    foldRow (lanesOf (lvBase (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)
        (((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase.map (·.leaf)).getD k []))
      (K.ofBits (((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ).getD k 0))
      (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rounds =
    ffVal ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols
      ((osCfgR (μ - minOpenLog) (r - 1)).yrLen + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).folds)
      ((osCfgR (μ - minOpenLog) (r - 1)).yrLog + 1) (hdOf μ r lanes Ls).hsFC
      (eOfNat (((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ).getD k 0)) := by
  intro k hk
  have hy := hR.yr
  have hm := hR.m11
  have hyl : (osCfgR (μ - minOpenLog) (r - 1)).yrLevel < osNLevels (μ - minOpenLog) := by
    rw [← osCfgR_levels_length _ (r - 1)]; omega
  have hB := hR.lvb (l := (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) (by omega)
  obtain ⟨-, -, -, hylen, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvanE, -, -, h64, hle, hlc, -⟩ :=
    hR.fin
  obtain ⟨rw, W, hd, -, -, -, -, hfin, -⟩ := hR.last
  set L := Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hL
  set lv := (osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hlv
  have hrw : L.rw = rw := by unfold LvAt.rw; rw [hd]
  have hfw : L.fw = W := by unfold LvAt.fw; rw [hd]
  have hqs : L.qs μ = W.qs (rsF L.level L.S rw)
      (μ - (rsSt L.level L.s L.S rw).alphas.length + L.level.logInvRate) L.level.queries := by
    unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
  have hph : L.phase = W.phase := by unfold LvAt.phase; rw [hd]
  have hrd : L.rounds = rsRounds L.level L.s L.S rw := by simp only [LvAt.rounds, hrw]
  have hmu : μ - (rsSt L.level L.s L.S rw).alphas.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLog := by
    have := hB.mu
    simp only [LvAt.mu, LvAt.s1, hrw] at this
    rw [this, hlc]
  have hk' : k < (W.qs (rsF L.level L.S rw)
      (μ - (rsSt L.level L.s L.S rw).alphas.length + L.level.logInvRate) L.level.queries).length := by
    rw [← hqs]; exact hk
  have ho : k < W.phase.length := by rw [hfin.plen]; exact hk'
  have hreq := (hfin.req k hk' ho).trans
    (congrArg (fun m ↦ Verifier.novelEval W.fold (Verifier.subspaceAt m _)) hmu)
  -- the fold
  rw [hqs, hph, hrd, List.getD_eq_getElem _ _ hk', getD_map_lt _ _ _ ho, lanesOf_base, hreq]
  -- the final lane
  have hflen : W.fold.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLen + lv.folds := by
    rw [hfin.flen, hmu, hylen, ← hB.fold]
  have hlv' : lv = osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel :=
    (osLvR_eq_getD hyl).symm
  have hvan : vanishOk (osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel).vanish
      ((osLvR (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel).logCols + 1) = true :=
    vanish_allR (ri := r - 1) hm hyl
  rw [← hlv', hlc] at hvan
  have hv : ∀ i < (osCfgR (μ - minOpenLog) (r - 1)).yrLog,
      (osVals (lrVo (osCfgR (μ - minOpenLog) (r - 1)).yrLog) (osCfgR (μ - minOpenLog) (r - 1)).yrLog).getD i 0 =
        ofK ((subspaceRoots (osCfgR (μ - minOpenLog) (r - 1)).yrLog).getD i 0) := fun i hi ↦ by
    have hvanE' : lv.vanish = lrVo (osCfgR (μ - minOpenLog) (r - 1)).yrLog := hvanE
    rw [← hvanE', osVals_getD hi, word_eOfNat, eOfNat, vanish_val hvan i hi.le]
  rw [hlc, ← hflen]
  refine (ffVal_eq_novelEval h64 _ W.fold (hdOf μ r lanes Ls).hsFC hv (by rw [hflen]; exact hle)
    ?_ (fun c' hc ↦ ?_)).symm
  · simp only [OsHD.hsFC, List.length_map, List.length_range, hflen]
    rfl
  · have hc' : c' < (osCfgR (μ - minOpenLog) (r - 1)).yrLen + lv.folds := by rw [← hflen]; exact hc
    simp only [OsHD.hsFC]
    rw [getD_map_lt _ _ _ (by simp only [List.length_range]; exact hc'), List.getElem_range, word0_ofK]
    obtain ⟨rf1, rf2, -⟩ := osLvR_rateFree (μ - minOpenLog) (r - 1) (osCfg (μ - minOpenLog)).yrLevel
    have hs := hsScale_final hm (c := c') (by rw [osLvFin, ← rf1, ← hlv']; exact hc')
    rw [osLvFin, ← rf2, ← hlv'] at hs
    show (hdOf μ r lanes Ls).Lf.fw.fold.getD c' 0 * ofK (K.ofBits (hsScale lv.vanish
      ((osCfg (μ - minOpenLog)).yrLog + 1) c' 1)) = _
    rw [hs]
    show L.fw.fold.getD c' 0 * _ = _
    rw [hfw]
    rfl

/-- A level's queries fit its squeezes. -/
theorem q_le_sq {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) := by
  have hB := hR.lvb hl
  have := sqCount_mul (P := 128 / ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth) (q := ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) hB.P1
  rwa [← hB.sq] at this

/-- **Query `k`'s mark** in the queries' cells. -/
theorem own_mark {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {k : ℕ} (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD (qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) 0 = markOf (Ls.getD l default).phase k := by
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m11 hR.r4
  have hQ := lt_of_lt_of_le hk (hR.q_le_sq hl)
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have : ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff +
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) ≤
      osPosTotal (hdOf μ r lanes Ls).c := htop l hl
  have := hS.posWins
  have := OsHD.qMark_eq
  have := OsHD.qFold_eq
  have h9 := (hdOf μ r lanes Ls).qry_size hS
  rw [(hdOf μ r lanes Ls).own_word (e := qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) (hS.headLt (j := 10) (by omega)) (by rw [h9]; omega),
    OsHD.ownW_qry]
  exact (hdOf μ r lanes Ls).qry_mark hS hl hQ

/-- **Query `k`'s row's fold** in the queries' cells. -/
theorem own_fold {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {k : ℕ} (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD (qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) 0 =
      foldRow (lanesOf (lvBase l) (((Ls.getD l default).phase.map (·.leaf)).getD k []))
        (K.ofBits (((Ls.getD l default).qs μ).getD k 0)) (Ls.getD l default).rounds := by
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m11 hR.r4
  have hQ := lt_of_lt_of_le hk (hR.q_le_sq hl)
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have : ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff +
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).squeezes * sqPer ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) ≤
      osPosTotal (hdOf μ r lanes Ls).c := htop l hl
  have := hS.posWins
  have := OsHD.qMark_eq
  have := OsHD.qFold_eq
  have h9 := (hdOf μ r lanes Ls).qry_size hS
  rw [(hdOf μ r lanes Ls).own_word (e := qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) (hS.headLt (j := 10) (by omega)) (by rw [h9]; omega),
    OsHD.ownW_qry]
  exact (hdOf μ r lanes Ls).qry_fold hS hl hQ

/-- **OsHonestA's `marks`.** -/
theorem fld_marks {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (∀ j < ndW Ls l, (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
        (qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + opSlot (Ls.getD l default).phase j) 0 = 1) ∧
    ∀ q < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries - ndW Ls l, (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
        (qMark + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + (opRep (Ls.getD l default).phase q).1) 0 = gen ^ (q + 1) := by
  have hn := hR.nd_reps hl
  refine ⟨fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hR.own_mark hl (hR.fld_op hl hj).2.1.1]
    exact markOf_slot hj
  · rw [hR.own_mark hl (hR.fld_reps hl hq).1]
    exact markOf_rep (by omega)

/-- A query at an opened position has its opening. -/
theorem phase_at {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ndW Ls l) {k : ℕ}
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

/-- **OsHonestA's `folds`.** -/
theorem fld_folds {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ndW Ls l) {k : ℕ}
    (hk : k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) (hqk : ((Ls.getD l default).qs μ).getD k 0 = opPos (Ls.getD l default).phase j) :
    (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD (qFold + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).posOff + k) 0 =
      foldRow (lanesOf (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base (opRow (Ls.getD l default).phase j)) (K.ofBits (opPos (Ls.getD l default).phase j))
        (Ls.getD l default).rounds := by
  rw [hR.own_fold hl hk, hR.phase_at hl hj hk hqk, hqk, (hR.cdpd hl).2.2.2]

/-- **OsHonestA's `finals`.** -/
theorem fld_finals {j : ℕ} (hj : j < ndW Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    foldRow (lanesOf (oqSA (osCfgR (μ - minOpenLog) (r - 1)) (osCfgR (μ - minOpenLog) (r - 1)).yrLevel).base (opRow (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j))
        (K.ofBits (opPos (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j)) (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rounds =
      ffVal ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols
        ((osCfgR (μ - minOpenLog) (r - 1)).yrLen + ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).folds)
        ((osCfgR (μ - minOpenLog) (r - 1)).yrLog + 1) (hdOf μ r lanes Ls).hsFC (eOfNat (opPos (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j)) := by
  have hy := hR.yr
  have hl : (osCfgR (μ - minOpenLog) (r - 1)).yrLevel < (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by omega
  obtain ⟨hs, hq⟩ := (hR.fld_op hl hj).2.1
  have h := hR.finFold (opSlot (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase j) (by rw [LvAt.qs_length, (hR.lvb hl).q]; exact hs)
  rw [hR.phase_at hl hj hs hq, hq] at h
  rw [(hR.cdpd hl).2.2.2]
  exact h

end HonRun

end
end LeanVM.Guest.Functions.Whir
