/-
  LeanVM.Guest.B1.VerifySub.H.VtSlot

  `verify_sub`'s `verify_tables` slot on an honest child: the child's `verify_tables` data fits the deployed
  shapes, and the slot is complete within `vtMax`.
-/

module

import LeanVM.Facts.LayoutNumbers
import LeanVM.Guest.LitRef
public import LeanVM.Guest.B1.VerifySub.H.Slots
public import LeanVM.Guest.B1.VerifySub.H.TermCtx
public import LeanVM.Guest.B1.VerifySub.KidsA
public import LeanVM.Guest.B1.Tables.VtC.ATop
public import LeanVM.Guest.B1.Tables.VtC.Pops
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Facts.Layout
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The `verify_tables` slot

`vtSizesP_sum`, `vtSizesC_sum`: the push side's block sizes total the push total, the count side's at most it.
`ChildSegs.H_shape`, `ChildSegs.H_dims`: the honest child's `verify_tables` data (`S.H`) fits `VtShape` and the
words interface's ranges. `ChildSegs.vt_kidOk`: the slot (`honQ`'s `vt`) is complete within `vtMax` by a tree
within its weights, popping its honest entries and exact at every node, from `Tables.verify_tables_completeAtP`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

theorem vtPushPad_tabs : Tables.vtPushPadData.map (·.2.1) =
    List.replicate 5 0 ++ List.replicate 5 1 ++ List.replicate 3 2 ++ List.replicate 5 3 ++
      List.replicate 6 4 ++ List.replicate (lit% nKeccakPush) 5 := by decide

theorem vtCountPad_tabs : Tables.vtCountPadData.map (·.2.1) =
    List.replicate 4 0 ++ List.replicate 4 1 ++ List.replicate 2 2 ++ List.replicate 4 3 ++
      List.replicate 4 4 ++ List.replicate (lit% (nStackedCols - keccakBase)) 5 := by decide

/-- The push side's sizes total the push total. -/
theorem vtSizesP_sum (lm : ℕ) (rows : List ℕ) (hr : rows.length = 6) :
    ((Tables.vtSizesP lm (Tables.vtHt rows)).map (2 ^ ·)).sum =
      pushTot lm (Tables.tableHeightsOf rows) := by
  have hsl := heights_length6 rows hr
  have e : Tables.vtSizesP lm (Tables.vtHt rows) = [0, 1, lm, 19] ++
      (Tables.vtPushPadData.map (·.2.1)).map (Tables.vtHt rows) := by
    simp only [Tables.vtSizesP, List.map_map]; rfl
  rw [e, vtPushPad_tabs]
  match hh : Tables.tableHeightsOf rows, hsl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul, Tables.vtHt, hh,
      List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- The count side's sizes total at most the push total. -/
theorem vtSizesC_sum (lm : ℕ) (rows : List ℕ) (hr : rows.length = 6) :
    ((Tables.vtSizesC (Tables.vtHt rows)).map (2 ^ ·)).sum ≤
      pushTot lm (Tables.tableHeightsOf rows) := by
  have hsl := heights_length6 rows hr
  have e : Tables.vtSizesC (Tables.vtHt rows) =
      (Tables.vtCountPadData.map (·.2.1)).map (Tables.vtHt rows) := by
    simp only [Tables.vtSizesC, List.map_map]; rfl
  rw [e, vtCountPad_tabs]
  match hh : Tables.tableHeightsOf rows, hsl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      smul_eq_mul, Tables.vtHt, hh, List.getD_cons_succ, List.getD_cons_zero]
    have := Nat.two_pow_pos lm
    omega

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_tables`' honest data fits the deployed shapes.** -/
theorem H_shape (hbl : bytecode.length = 2 ^ 23) : Tables.VtShape S.H := by
  obtain ⟨-, -, hpl, hvl⟩ := S.gkr_inv hbl
  have hd := S.d_bounds hbl
  have hdE := S.d_eq hbl
  have hh := heights_length6 S.rowsN S.hrowsL
  have hpT : S.pushT = pushTot S.logMem (Tables.tableHeightsOf S.rowsN) := rfl
  have hpl' : S.H.point.length = log2Ceil (pushTot S.logMem (Tables.tableHeightsOf S.rowsN)) := by
    show S.rG.2.1.length = _
    rw [hpl, hdE, hpT]
  have h29 := (S.hs_bounds hbl).1
  have hht : ∀ t < 6, Tables.vtHt S.rowsN t ∈ S.hs := fun t ht ↦ by
    show (Tables.tableHeightsOf S.rowsN).getD t 0 ∈ Tables.tableHeightsOf S.rowsN
    rw [List.getD_eq_getElem _ _ (by rw [hh]; exact ht)]
    exact List.getElem_mem _
  have hfit : pushTot S.logMem (Tables.tableHeightsOf S.rowsN) ≤ 2 ^ S.H.point.length := by
    rw [hpl']; exact le_two_pow_log2Ceil _
  refine ⟨(S.h30.trans (by norm_num)), ?_, ?_, ?_, S.hrowsL, fun t ht ↦ h29 _ (hht t ht), fun t ht ↦ ?_,
    by show (eqKernel S.wb.1).length = 16; rw [eqKernel_length, S.wb_length]; rfl, hvl, ?_, ?_, hbl⟩
  · rw [hpl']
    refine Tables.tb_le_log2Ceil_of_two_pow_le ?_
    have := pushTot_ge S.logMem hh
    show 2 ^ S.logMem ≤ _
    omega
  · show 19 ≤ S.rG.2.1.length
    omega
  · show S.rG.2.1.length < 33
    omega
  · rw [hpl']
    exact height_le_depth S.logMem hh ht
  · show ((Tables.vtSizesP S.logMem (Tables.vtHt S.rowsN)).map (2 ^ ·)).sum ≤ _
    rw [vtSizesP_sum _ _ S.hrowsL]
    exact hfit
  · exact (vtSizesC_sum S.logMem _ S.hrowsL).trans hfit

/-- `verify_tables`' bus depth and largest height on an honest child, within its words interface's ranges. -/
theorem H_dims (hbl : bytecode.length = 2 ^ 23) : S.H.μ < 33 ∧ S.H.n < 31 := by
  have hd := S.d_bounds hbl
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  exact ⟨by show S.rG.2.1.length < 33; omega, by have := S.nT_le hbl; show S.nT < 31; omega⟩

/-- **`verify_tables` at its slot of `verify_sub` on an honest child**, for every earlier result: within
`vtMax` by a tree within its weights, popping its honest entries (`Tables.VtPops`) and exact at every node. -/
theorem vt_kidOk (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (hfit : Lift.RunsFit fs cert)
    (hap : Tables.VtRunsApart cert) (W : Tables.VtWords fs) {ω : Opcode → FnId → ℕ}
    (Ww : Tables.VtWeights ω) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) :
    KidOk fs cert κ (S.honQ bs sqE a).vt (Tables.vtMax fs W)
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (ω op) (Tables.vtWeightB Ww op) t) ∧
        Tables.VtPops S.H rd t) ∧ t.Every (ExactAt coreProgram rd)) := by
  have h4 : S.s4.pend = [] := by rw [(S.gkr_inv hbl).2.1]
  exact fun pv ↦ ⟨fun _ ↦ Tables.verify_tables_completeAtP hκ hfit hap (S.H_run h4).1 (S.H_shape hbl)
    (S.H_dims hbl).1 (S.H_dims hbl).2 (S.vtB bs sqE pv) W (S.gkSt_cap pv) Ww, fun h ↦ nomatch h⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
