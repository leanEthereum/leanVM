/-
  LeanVM.Guest.B1.Whir.CHonRes

  The residual chains the finish computes are `level_residual`'s over the honest buffers' words.
-/

module

public import LeanVM.Guest.B1.Whir.CHonFinRun
public import LeanVM.Guest.B1.Place.OsProtoSpec
import LeanVM.Guest.B1.Whir.CHonMemFin
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonStaticAll

/-!
# The residual chains, honestly

`OsHD.own_word`: a word of an honest buffer within its size is its unfitted word.
`OsHD.finRes_eq`: a non-final level's chains (`finRes`, from its basis row and positions) are `osLrRetA`'s, `level_residual`'s chains over `basis_d`'s and `queries`' words at `μ = λ⁻¹`. `HonRun.fld_resEq`: on a run.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

theorem residualProd_congr' (vals : List E) (x : E) {d d' : ℕ → E} :
    ∀ n, (∀ t < n, d t = d' t) → residualProd vals x d n = residualProd vals x d' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [residualProd]
    rw [residualProd_congr' vals x n (fun t ht ↦ h t (by omega)), h n (by omega)]

namespace OsHD

variable (h : OsHD)

/-- **A word of an honest buffer** within its size. -/
theorem own_word {j e : ℕ} (hj : j < (osSizesL h.c).length) (he : e < (osSizesL h.c).getD j 0) :
    (osOwnA h.own j).getD e 0 = (h.ownW j).getD e 0 := by
  show (h.own.getD j []).getD e 0 = _
  rw [h.own_getD hj, ownAt, fitTo_getD he]

/-- **A non-final level's chains are `level_residual`'s** over the honest buffers' words. -/
theorem finRes_eq (hHS : HonStatic h.c) (hF : FinStatic h.c h.G h.T h.recs)
    (hL : h.Ls.length = h.c.levels.length) (hrun : ∀ i < h.c.yrLevel, RecRun h i) {l : ℕ}
    (hl : l < h.c.yrLevel) :
    finRes h.c h.G h.T h.recs h.li l = osLrRetA h.c h.own l (h.li l) := by
  have hy := hHS.yr
  have lf := hF.lv l hl
  have hR := hrun l hl
  have hr : h.recs.getD l default = (h.L l).osRec h.logN := h.recs_getD hL hy hl
  have hn7 := hF.n7
  -- the basis row
  have hD : ∀ t < (h.c.levels.getD l default).logCols, finD h.c h.G h.T h.recs l t =
      (osOwnA h.own osIxBdA).getD (l * ligColsCap + t) 0 := fun t ht ↦ by
    have ht' : t < (finLv h.c l).prefixLen + h.c.yrLog := by rw [lf.pre]; exact ht
    obtain ⟨hbl, eb⟩ := finBdC_get (G := h.G) (T := h.T) (recs := h.recs) hl (by omega) ht'
      (by rw [lf.pre]; exact hF.cols l hl)
    have hsz := hHS.fin (k := 3) (by omega)
    have hcl : (h.c.levels.getD l default).logCols ≤ ligColsCap := hF.cols l hl
    have hlt : l * ligColsCap + t < h.c.levels.length * ligColsCap := by
      have : (l + 1) * ligColsCap ≤ h.c.levels.length * ligColsCap := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [show osIxBdA = 10 + 3 from rfl,
      h.own_word (hHS.finLt (k := 3) (by omega)) (by rw [hsz]; exact hlt), h.ownW_fin (by omega)]
    exact eb.symm
  -- the positions and the folds
  have hP : (List.range (h.c.levels.getD l default).queries).map
        (fun k ↦ (eOfNat ((h.recs.getD l default).qs.getD k 0), (h.recs.getD l default).folds.getD k 0)) =
      (List.range (h.c.levels.getD l default).queries).map fun k ↦
        ((osOwnA h.own osIxQposA).getD ((h.c.levels.getD l default).posOff + k) 0,
          (osOwnA h.own osIxQposA).getD (qFold + (h.c.levels.getD l default).posOff + k) 0) := by
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' := List.mem_range.mp hk
    have hQ : k < (h.c.levels.getD l default).squeezes * sqPer (h.c.levels.getD l default) := lt_of_lt_of_le hk' hR.Q
    obtain ⟨-, htop⟩ := chain_disj hHS.pos
    have := htop l (by omega)
    have h9 := h.qry_size hHS
    have hj8 : 8 < (osSizesL h.c).length := hHS.headLt (j := 8) (by omega)
    have hl1 : (h.c.levels.getD l default).posOff + k < (osSizesL h.c).getD 8 0 := by rw [h9]; omega
    have hl2 : qFold + (h.c.levels.getD l default).posOff + k < (osSizesL h.c).getD 8 0 := by rw [h9]; omega
    refine Prod.ext ?_ ?_
    · rw [show osIxQposA = 8 from rfl, h.own_word hj8 hl1, ownW_qry, h.qry_pos hHS (by omega) hQ, hr, hR.qs k hk']
      rfl
    · rw [show osIxQposA = 8 from rfl, h.own_word hj8 hl2, ownW_qry, h.qry_fold hHS (by omega) hQ, hr, LvAt.osRec_fold _ _ (by rw [hR.ql]; exact hk'),
        hR.ix, hR.fold, ← lanesOf_baseIndex]
      rfl
  -- the chains
  have eP : resP (finLv h.c l) (finD h.c h.G h.T h.recs l) =
      lrP (h.c.levels.getD l default).logCols (fun s ↦ (osOwnA h.own osIxBdA).getD (l * ligColsCap + s) 0) := by
    funext x
    unfold resP lrP
    rw [show (finLv h.c l).vanish = lrVo (finLv h.c l).logCols from lf.van]
    exact residualProd_congr' _ x _ fun t ht ↦ hD t ht
  show resFold (resP (finLv h.c l) (finD h.c h.G h.T h.recs l)) (h.li l) (0, 0)
      ((List.range (finLv h.c l).queries).map fun k ↦
        (eOfNat ((h.recs.getD l default).qs.getD k 0), (h.recs.getD l default).folds.getD k 0)) = _
  rw [eP, hP]
  rfl

/-- **A non-final level's zero flag** is the one of the stored product of its coordinates. -/
theorem finZ_eq (hHS : HonStatic h.c) {l : ℕ}
    (hl : l < h.c.yrLevel) : finZ h.c h.G h.T h.recs l = osZA h.own l := by
  have hy := hHS.yr
  have hsz := hHS.fin (k := 5) (by omega)
  obtain ⟨-, ea⟩ := finLaC_get (G := h.G) (T := h.T) (recs := h.recs) hl (by omega)
  unfold osZA finZ
  rw [show osIxLaA = 10 + 5 from rfl,
    h.own_word (hHS.finLt (k := 5) (by omega)) (by rw [hsz]; show l < h.c.levels.length; omega),
    h.ownW_fin (by omega)]
  exact congrArg zeroOf ea.symm

/-- **A non-final level's slow sum is `level_residual_slow`'s** over the honest buffers' words. -/
theorem finSlow_eq (hHS : HonStatic h.c) (hF : FinStatic h.c h.G h.T h.recs)
    (hL : h.Ls.length = h.c.levels.length) (hrun : ∀ i < h.c.yrLevel, RecRun h i) {l : ℕ}
    (hl : l < h.c.yrLevel) :
    finSlow h.c h.G h.T h.recs l =
      osSlowRetA h.c h.own l (h.recs.getD l default).lam (osZA h.own l) := by
  have hy := hHS.yr
  have lf := hF.lv l hl
  have hR := hrun l hl
  have hr : h.recs.getD l default = (h.L l).osRec h.logN := h.recs_getD hL hy hl
  unfold finSlow resSlow osSlowRetA
  rw [finZ_eq h hHS hl]
  have hpe : (osLvA h.c l).prefixLen = (finLv h.c l).prefixLen := rfl
  have hpo : (osLvA h.c l).posOff = (h.c.levels.getD l default).posOff := rfl
  have hqe : (finLv h.c l).queries = (h.c.levels.getD l default).queries := rfl
  refine slowVal_congr _ _ (fun k hk ↦ ?_) (fun t ht ↦ ?_)
  · have hQ : k < (h.c.levels.getD l default).squeezes * sqPer (h.c.levels.getD l default) :=
      lt_of_lt_of_le hk hR.Q
    obtain ⟨-, htop⟩ := chain_disj hHS.pos
    have := htop l (by omega)
    have h9 := h.qry_size hHS
    have := hHS.posWins
    show eOfNat ((h.recs.getD l default).qs.getD k 0) = _
    rw [h.own_word (e := (h.c.levels.getD l default).posOff + k) (hHS.headLt (j := 8) (by omega)) (by rw [h9]; omega),
      ownW_qry, h.qry_pos hHS (by omega) hQ, hr, hR.qs k hk]
    rfl
  · have hG := hF.Gl
    have hT := hF.Tl
    have hrF := hF.recF l hl
    have hp1 := lf.pre
    have hp2 := lf.cols
    have hp3 := lf.le
    simp only [finX, ptFrom]
    rw [hrF]
    by_cases h1 : t < (finLv h.c l).prefixLen
    · have h1' : t < (osLvA h.c l).prefixLen := h1
      simp only [h1', ↓reduceIte, lf.rfo]
      have h2 := hHS.head (j := 2) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_left (by omega),
        h.own_word (hHS.headLt (j := 2) (by omega)) (by rw [h2]; show _ < h.c.nFolds; omega),
        ownW_fch, OsHD.fchC, List.getD_eq_getElem?_getD]
    · have h1' : ¬ t < (osLvA h.c l).prefixLen := h1
      simp only [h1', ↓reduceIte]
      have h0 := hHS.fin (k := 0) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by omega),
        show osIxTchA = 10 + 0 from rfl,
        h.own_word (hHS.finLt (k := 0) (by omega))
          (by rw [h0, List.getD_cons_zero]; have := hHS.ylog; omega),
        h.ownW_fin (by omega), List.getD_eq_getElem?_getD]
      simp only [List.getD_cons_zero]
      congr 2
      omega

end OsHD

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The chains on a run.** -/
theorem fld_resEq : ∀ l < (hdOf μ r lanes Ls).c.yrLevel,
    finRes (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T (hdOf μ r lanes Ls).recs (hdOf μ r lanes Ls).li l =
      osLrRetA (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).own l ((hdOf μ r lanes Ls).li l) := fun _ hl ↦
  (hdOf μ r lanes Ls).finRes_eq (honStatic_all _ _ hR.m13 hR.r4) hR.finStatic_run hR.len hR.recRun_run hl

/-- **The slow sums on a run.** -/
theorem fld_slowEq : ∀ l < (hdOf μ r lanes Ls).c.yrLevel,
    ((hdOf μ r lanes Ls).L l).lam (hdOf μ r lanes Ls).logN = ((hdOf μ r lanes Ls).recs.getD l default).lam ∧
    finZ (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T (hdOf μ r lanes Ls).recs l =
      osZA (hdOf μ r lanes Ls).own l ∧
    finSlow (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T (hdOf μ r lanes Ls).recs l =
      osSlowRetA (hdOf μ r lanes Ls).c (hdOf μ r lanes Ls).own l (((hdOf μ r lanes Ls).L l).lam (hdOf μ r lanes Ls).logN)
        (osZA (hdOf μ r lanes Ls).own l) := fun l hl ↦ by
  have hHS := honStatic_all _ _ hR.m13 hR.r4
  have hlam : ((hdOf μ r lanes Ls).L l).lam (hdOf μ r lanes Ls).logN = ((hdOf μ r lanes Ls).recs.getD l default).lam := by
    rw [(hdOf μ r lanes Ls).recs_getD hR.len hHS.yr hl, LvAt.osRec_lam]
  refine ⟨hlam, (hdOf μ r lanes Ls).finZ_eq hHS hl, ?_⟩
  rw [hlam]
  exact (hdOf μ r lanes Ls).finSlow_eq hHS hR.finStatic_run hR.len hR.recRun_run hl

end HonRun

end
end LeanVM.Guest.B1.Whir
