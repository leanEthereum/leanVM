/-
  Guest.Functions.Tables.VerifyTables.AsmTotals

  `verify_tables`' three bus totals are the specification's: the push, pull and count totals of
  `busRest` on the layout of the announced sizes.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Guest.Functions.Tables.VerifyTables.SpecTotals
import Guest.Functions.Tables.VerifyTables.SelsAll
public import Guest.Functions.Tables.VerifyTables.SpecLayout
public import Guest.Functions.Tables.VerifyTables.SpecBus

/-!
# The totals

`vt_asm_totals`: with the facts `verify_sub` hands `verify_tables` (the point, the heights and
row counts, `kappa_base`, the exponent tables, the sixteen slot weights), `bus_table_total[PUSH]`,
`bus_table_total[PULL]` and `bus_table_total[COUNT]` are the totals of `vtBus` (`vtAcc0`,
`vtAcc1`, `vtAcc2`), at the GKR leaves the guest loads: the memory words `x@1`, `x@2`, the final
counters `x@3`, `x@4` and the bytecode's share `x@5`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Iop LeanVM.Protocol.Verifier Common.Parameters
open LeanVM.Protocol.EndToEnd.Complete (blockSel)

@[expose] public section

theorem vt_take3 (W : List E) (h : 3 ≤ W.length) :
    W.take 3 = [W.getD 0 0, W.getD 1 0, W.getD 2 0] := by
  match W, h with
  | a :: b :: c :: _, _ => rfl

theorem vt_take5 (W : List E) (h : 5 ≤ W.length) :
    W.take 5 = [W.getD 0 0, W.getD 1 0, W.getD 2 0, W.getD 3 0, W.getD 4 0] := by
  match W, h with
  | a :: b :: c :: d :: e :: _, _ => rfl

/-- The pull side's boundary `pc`, the bytecode's last address `g^(2^19 - 1)`. -/
theorem vt_word_finalPc : word 12261764870545049476 0 = Iop.gpow (2 ^ 19 - 1) := by
  rw [vt_word_ofK, Iop.gpow, gen_pow_eq_ofK,
    show K.ofBits 12261764870545049476 = Common.Parameters.addressOfIndex (2 ^ 19 - 1) by decide +kernel]

theorem vt_beta1 {rd : Reader} {σ : Val} (h : VtP rd σ) : σ (.n (val% «verify_tables» "beta_1")) = σ (.n (val% «verify_tables» "beta")) + 1 := by
  have a1 := h.atomAt 1714 (.const (.n (val% «verify_tables» "beta_1~0")) (word 1 0)) (by decide +kernel)
  have a2 := h.atomAt 1715 (.add (.n (val% «verify_tables» "beta_1")) (.n (val% «verify_tables» "beta")) (.n (val% «verify_tables» "beta_1~0"))) (by decide +kernel)
  simp only [Atom.Holds] at a1 a2
  rw [a2, a1, word_one]

/-- The framework blocks' copies the totals read: the coordinate values, the eq weights and the
bytecode's share. -/
theorem vt_fw_copies {rd : Reader} {σ : Val} (h : VtP rd σ) :
    σ (.n (val% «verify_tables» "coord_vals[4]")) = σ (.n (val% «verify_tables» "coord_val@1")) ∧
      σ (.n (val% «verify_tables» "coord_vals[6]")) = σ (.n (val% «verify_tables» "x@1")) ∧
      σ (.n (val% «verify_tables» "coord_vals[7]")) = σ (.n (val% «verify_tables» "x@2")) ∧
      σ (.n (val% «verify_tables» "coord_vals[9]")) = σ (.n (val% «verify_tables» "coord_val@2")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[2]")) = σ (.n (val% «verify_tables» "eq_hi@3")) ∧
      σ (.n (val% «verify_tables» "public_eqs[0]")) = σ (.n (val% «verify_tables» "eq_hi@3")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[58]")) = σ (.n (val% «verify_tables» "block_eq_hi[0]")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[59]")) = σ (.n (val% «verify_tables» "block_eq_hi[1]")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[60]")) = σ (.n (val% «verify_tables» "block_eq_hi[2]")) ∧
      σ (.n (val% «verify_tables» "public_eqs[1]")) = σ (.n (val% «verify_tables» "block_eq_hi[2]")) ∧
      σ (.n (val% «verify_tables» "coord_vals[322]")) = σ (.n (val% «verify_tables» "x@3")) ∧
      σ (.n (val% «verify_tables» "coord_vals[323]")) = σ (.n (val% «verify_tables» "coord_val@3")) ∧
      σ (.n (val% «verify_tables» "coord_vals[324]")) = σ (.n (val% «verify_tables» "coord_val@4")) ∧
      σ (.n (val% «verify_tables» "coord_vals[327]")) = σ (.n (val% «verify_tables» "x@4")) ∧
      σ (.n (val% «verify_tables» "bc_msg[0]")) = σ (.n (val% «verify_tables» "x@5")) := by
  have a738 := h.atomAt 774 (.copy (.n (val% «verify_tables» "coord_vals[4]")) (.n (val% «verify_tables» "coord_val@1"))) (by decide +kernel)
  have a745 := h.atomAt 781 (.copy (.n (val% «verify_tables» "coord_vals[6]")) (.n (val% «verify_tables» "x@1"))) (by decide +kernel)
  have a750 := h.atomAt 786 (.copy (.n (val% «verify_tables» "coord_vals[7]")) (.n (val% «verify_tables» "x@2"))) (by decide +kernel)
  have a768 := h.atomAt 804 (.copy (.n (val% «verify_tables» "coord_vals[9]")) (.n (val% «verify_tables» "coord_val@2"))) (by decide +kernel)
  have a765 := h.atomAt 801 (.copy (.n (val% «verify_tables» "block_eq_hi[2]")) (.n (val% «verify_tables» "eq_hi@3"))) (by decide +kernel)
  have a1013 := h.atomAt 1151 (.copy (.n (val% «verify_tables» "public_eqs[0]")) (.n (val% «verify_tables» "eq_hi@3"))) (by decide +kernel)
  have a1014 := h.atomAt 1152 (.copy (.n (val% «verify_tables» "block_eq_hi[58]")) (.n (val% «verify_tables» "block_eq_hi[0]"))) (by decide +kernel)
  have a1019 := h.atomAt 1157 (.copy (.n (val% «verify_tables» "block_eq_hi[59]")) (.n (val% «verify_tables» "block_eq_hi[1]"))) (by decide +kernel)
  have a1034 := h.atomAt 1172 (.copy (.n (val% «verify_tables» "block_eq_hi[60]")) (.n (val% «verify_tables» "block_eq_hi[2]"))) (by decide +kernel)
  have a1132 := h.atomAt 1304 (.copy (.n (val% «verify_tables» "public_eqs[1]")) (.n (val% «verify_tables» "block_eq_hi[2]"))) (by decide +kernel)
  have a1026 := h.atomAt 1164 (.copy (.n (val% «verify_tables» "coord_vals[322]")) (.n (val% «verify_tables» "x@3"))) (by decide +kernel)
  have a1028 := h.atomAt 1166 (.copy (.n (val% «verify_tables» "coord_vals[323]")) (.n (val% «verify_tables» "coord_val@3"))) (by decide +kernel)
  have a1030 := h.atomAt 1168 (.copy (.n (val% «verify_tables» "coord_vals[324]")) (.n (val% «verify_tables» "coord_val@4"))) (by decide +kernel)
  have a1041 := h.atomAt 1179 (.copy (.n (val% «verify_tables» "coord_vals[327]")) (.n (val% «verify_tables» "x@4"))) (by decide +kernel)
  have a1333 := h.atomAt 1614 (.copy (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "x@5"))) (by decide +kernel)
  simp only [Atom.Holds] at a738 a745 a750 a768 a765 a1013 a1014 a1019 a1034 a1132 a1026 a1028 a1030 a1041 a1333
  exact ⟨a738, a745, a750, a768, a765, a1013, a1014, a1019, a1034, a1132, a1026, a1028, a1030, a1041, a1333⟩

/-- **The three totals, from the atoms**: the framework's index values (`vt_fw`) and the selectors
(`vt_sels`) given. -/
theorem vt_totals_of {rd : Reader} {σ : Val} (hP : VtP rd σ) {bc : List K} (hbc : bc.length = 2 ^ 23)
    {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights)
    (hpw : ∀ t < 6, σ (.n (vtPadV t)) = paddingWeight (point.take (vtHt rows t)) (vtRw rows t))
    (i1 : σ (.n (val% «verify_tables» "coord_val@1")) = indexMle (point.take lm)) (i1' : σ (.n (val% «verify_tables» "coord_vals[321]")) = σ (.n (val% «verify_tables» "coord_val@1")))
    (i2 : σ (.n (val% «verify_tables» "coord_val@2")) = indexMle (point.take 19)) (i2' : σ (.n (val% «verify_tables» "coord_vals[326]")) = σ (.n (val% «verify_tables» "coord_val@2")))
    (m0 : σ (.n (val% «verify_tables» "coord_val@3")) = σ (.n (val% «verify_tables» "x@1"))) (m1 : σ (.n (val% «verify_tables» "coord_val@4")) = σ (.n (val% «verify_tables» "x@2")))
    (s0 : σ (.n (val% «verify_tables» "eq_hi@1")) = blockSel (vtSizesP lm (vtHt rows)) point.length 0 point)
    (s1 : σ (.n (val% «verify_tables» "eq_hi@2")) = blockSel (vtSizesP lm (vtHt rows)) point.length 1 point)
    (s2 : σ (.n (val% «verify_tables» "eq_hi@3")) = blockSel (vtSizesP lm (vtHt rows)) point.length 2 point)
    (b0 : σ (.n (val% «verify_tables» "block_eq_hi[0]")) = σ (.n (val% «verify_tables» "eq_hi@1"))) (b1 : σ (.n (val% «verify_tables» "block_eq_hi[1]")) = σ (.n (val% «verify_tables» "eq_hi@2")))
    (b2 : σ (.n (val% «verify_tables» "block_eq_hi[2]")) = σ (.n (val% «verify_tables» "eq_hi@3")))
    (hS : ∀ i < 55, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hsum : σ (.n (val% «verify_tables» "selector_sum@57")) = σ (.n (val% «verify_tables» "eq_hi@1")) + σ (.n (val% «verify_tables» "eq_hi@2")) + σ (.n (val% «verify_tables» "eq_hi@3")) +
      (vtPushPadData.map fun x ↦ σ (.n x.2.2.1)).sum)
    (hSC : ∀ i < 49, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hsumC : σ (.n (val% «verify_tables» "selector_sum@162")) = (vtCountPadData.map fun x ↦ σ (.n x.2.2.1)).sum) :
    σ (.n (val% «verify_tables» "bus_table_total[0]")) = (vtAcc0 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[1]")) = (vtAcc1 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[2]")) = (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0")))
      (σ (.n (val% «verify_tables» "s46.u2.s5#0")))).2 := by
  obtain ⟨c4, c6, c7, c9, e2, p0, q0, q1, q2, p1, c238, c239, c240, c243, c5s⟩ := vt_fw_copies hP
  set W : ℕ → E := fun i ↦ weights.getD i 0 with hWd
  have hw : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (W i) := fun i hi ↦ by
    have := hW i (by omega)
    rwa [← List.getD_eq_getElem _ 0] at this
  have hpw' : ∀ t < 6, paddingWeight (point.take (vtHt rows t)) (vtRw rows t) =
      σ (.n (vtPadV t)) := fun t ht ↦ (hpw t ht).symm
  have e0 := vt_total0 hbc weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) _ _ _ (fun c ↦ σ (.n c))
    (fun t ↦ σ (.n (vtPadV t))) s0.symm s1.symm s2.symm (fun i hi ↦ hS i hi) hpw' hr
  have e1 := vt_total1 hbc weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0"))) _ _ _
    (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) s0.symm s1.symm s2.symm
    (fun i hi ↦ hS i hi) hpw' hr
  have e2' := vt_total2 (bc := bc) (lm := lm) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0")))
    (σ (.n (val% «verify_tables» "s46.u2.s5#0"))) (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) W (fun i hi ↦ hSC i hi) hpw' hr
  have hpad := vt_push_pad hP hw
  rw [vt_beta1 hP] at hpad
  have w2 : word 2 0 = gen := by simpa using word_two_pow (a := 1) (by norm_num)
  have w4 : word 4 0 = gen ^ 2 := by simpa using word_two_pow (a := 2) (by norm_num)
  have hfp : ∀ L : Layout, L.logMemory = lm → L.logBytecode = 19 →
      (∀ m s, vtFpPush L weights point m s = fingerprints weights m (point.take lm)
        (point.take 19) s 1 1 1) ∧
      ∀ m mf bf s, vtFpPull L weights point m mf bf s = fingerprints weights m
        (point.take lm) (point.take 19) s (word 12261764870545049476 0) mf bf := by
    intro L h1 h2
    refine ⟨fun m s ↦ ?_, fun m mf bf s ↦ ?_⟩ <;>
      simp only [vtFpPush, vtFpPull, h1, h2, vt_word_finalPc, Iop.gpow, pow_zero]
  obtain ⟨fP, fQ⟩ := hfp (layoutOf bc lm rows) (vt_layout_logMemory bc lm rows)
    (vt_layout_logBytecode bc lm rows hbc)
  simp only [fP, fQ, fingerprints, vt_take3 weights (by omega), vt_take5 weights (by omega), dot,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, sepState, sepMem,
    sepBytecode, Iop.gpow, pow_zero, ← i1, ← i2] at e0 e1
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, vt_push_total hP, vt_push_fw hP hw, hpad, vt_push_sel hP, hsum]
    simp only [c4, c6, c7, c9, c5s, p0, b0, b1, b2, w2, w4, word_one, hWd]
    ring
  · rw [e1, vt_pull_total hP, vt_pull_fw hP hw, hpad, vt_pull_sel hP]
    simp only [q0, q1, q2, p1, c238, c239, c240, c243, c5s, i1', i2', m0, m1, b0,
      b1, b2, w2, w4, word_one, hWd]
    ring
  · rw [e2', vt_count_total hP, vt_count_pad hP W, vt_count_sel hP, hsumC]
    ring


section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **The three totals.** -/
theorem vt_asm_totals {rd : Reader} (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ) {bc : List K}
    (hbc : bc.length = 2 ^ 23) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hml : point.length < 33) (hE : ExpTablesAt rd (σ (.n (val% «verify_tables» "g_squares"))))
    (hidxc : ReadsAt rd (σ (.n (val% «verify_tables» "idxc_tab"))) idxcList) {lm : ℕ} (hlm : lm ≤ 32) {rows : List ℕ}
    (hr : rows.length = 6) (hτ : ∀ t < 6, vtHt rows t < 33)
    (hkb : ∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) =
      gen ^ ([0, lm] ++ vtTauList (vtHt rows)).getD i 0)
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights)
    (hpw : ∀ t < 6, σ (.n (vtPadV t)) = paddingWeight (point.take (vtHt rows t)) (vtRw rows t)) :
    σ (.n (val% «verify_tables» "bus_table_total[0]")) = (vtAcc0 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[1]")) = (vtAcc1 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[2]")) = (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s46.u0.s5#0"))) (σ (.n (val% «verify_tables» "s46.u1.s5#0")))
      (σ (.n (val% «verify_tables» "s46.u2.s5#0")))).2 := by
  obtain ⟨hl1, hl2, s0, s1, s2, b0, b1, b2, hS, hsum, hSC, hsumC⟩ :=
    vt_sels hμ Lm hrd h hz hmu hml hE hidxc hlm hτ hkb
  have k1 : σ (.n (val% «verify_tables» "kb[1]")) = gen ^ lm := by simpa using hkb 1 (by norm_num)
  have k2 : σ (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19 := by
    have e0 : σ (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using hkb 0 (by norm_num)
    rw [vt_fw2_kappa h, e0, one_mul]
  obtain ⟨i1, i1', i2, i2', m0, m1, -⟩ := vt_fw h hz hl1 (by omega) hl2 k1 k2
  exact vt_totals_of h.toP hbc hr hwl hW hpw i1 i1' i2 i2' m0 m1 s0 s1 s2 b0 b1 b2 hS hsum hSC hsumC

end

end
end LeanVM.Guest.Functions.Tables
