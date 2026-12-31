/-
  LeanVM.Guest.B1.Tables.Vt.AsmTotals

  `verify_tables`' three bus totals are the specification's: the push, pull and count totals of
  `busRest` on the layout of the announced sizes.
-/

module

import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.SpecTotals
import LeanVM.Guest.B1.Tables.Vt.SelsAll
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.SpecBus

/-!
# The totals

`vt_asm_totals`: with the facts `verify_sub` hands `verify_tables` (the point, the heights and
row counts, `kappa_base`, the exponent tables, the slot weights), `bus_table_total[PUSH]`,
`bus_table_total[PULL]` and `bus_table_total[COUNT]` are the totals of `vtBus` (`vtAcc0`,
`vtAcc1`, `vtAcc2`), at the GKR leaves the guest loads: the public input's line `pi_line`, the
memory words `x@1`, `x@2`, `x@3`, the final counters `x@4`, `x@5` and the bytecode's value `x@6`, its share.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)

@[expose] public section

theorem vt_take3 (W : List E) (h : 3 ≤ W.length) :
    W.take 3 = [W.getD 0 0, W.getD 1 0, W.getD 2 0] := by
  match W, h with
  | a :: b :: c :: _, _ => rfl

theorem vt_take6 (W : List E) (h : 6 ≤ W.length) :
    W.take 6 = [W.getD 0 0, W.getD 1 0, W.getD 2 0, W.getD 3 0, W.getD 4 0, W.getD 5 0] := by
  match W, h with
  | a :: b :: c :: d :: e :: f :: _, _ => rfl

/-- The pull side's boundary `pc`, the bytecode's last address `g^(2^19 - 1)`. -/
theorem vt_word_finalPc : word 12261764870545049476 0 = Verifier.gpow (2 ^ 19 - 1) := by
  rw [vt_word_ofK, Verifier.gpow, gen_pow_eq_ofK,
    show K.ofBits 12261764870545049476 = Parameters.addressOfIndex (2 ^ 19 - 1) by decide +kernel]

theorem vt_beta1 {rd : Reader} {σ : Val} (h : VtP rd σ) : σ (.n (val% «verify_tables» "beta_1")) = σ (.n (val% «verify_tables» "beta")) + 1 := by
  have a1 := h.atomAt (pos% «verify_tables» "beta_1~0") (.const (.n (val% «verify_tables» "beta_1~0")) (word 1 0)) (by decide +kernel)
  have a2 := h.atomAt (pos% «verify_tables» "beta_1") (.add (.n (val% «verify_tables» "beta_1")) (.n (val% «verify_tables» "beta")) (.n (val% «verify_tables» "beta_1~0"))) (by decide +kernel)
  simp only [Atom.Holds] at a1 a2
  rw [a2, a1, word_one]

/-- The framework blocks' copies the totals read: the coordinate values and the eq weights. -/
theorem vt_fw_copies {rd : Reader} {σ : Val} (h : VtP rd σ) :
    σ (.n (val% «verify_tables» "coord_vals[4]")) = σ (.n (val% «verify_tables» "coord_val@1")) ∧
      σ (.n (val% «verify_tables» "pi_push[0]")) = σ (.n (val% «verify_tables» "pi_line[0]")) ∧
      σ (.n (val% «verify_tables» "pi_push[1]")) = σ (.n (val% «verify_tables» "pi_line[1]")) ∧
      σ (.n (val% «verify_tables» "pi_push[2]")) = σ (.n (val% «verify_tables» "pi_line[2]")) ∧
      σ (.n (val% «verify_tables» "coord_vals[5]")) = σ (.n (val% «verify_tables» "coord_val@6")) ∧
      σ (.n (val% «verify_tables» "coord_vals[6]")) = σ (.n (val% «verify_tables» "x@1")) ∧
      σ (.n (val% «verify_tables» "coord_vals[7]")) = σ (.n (val% «verify_tables» "x@2")) ∧
      σ (.n (val% «verify_tables» "coord_vals[8]")) = σ (.n (val% «verify_tables» "x@3")) ∧
      σ (.n (val% «verify_tables» "coord_vals[10]")) = σ (.n (val% «verify_tables» "coord_val@2")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[2]")) = σ (.n (val% «verify_tables» "eq_hi@3")) ∧
      σ (.n (val% «verify_tables» "public_eqs[0]")) = σ (.n (val% «verify_tables» "eq_hi@3")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[59]")) = σ (.n (val% «verify_tables» "block_eq_hi[0]")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[60]")) = σ (.n (val% «verify_tables» "block_eq_hi[1]")) ∧
      σ (.n (val% «verify_tables» "eq_mem_pull")) = σ (.n (val% «verify_tables» "eq_mem_push")) ∧
      σ (.n (val% «verify_tables» "block_eq_hi[61]")) = σ (.n (val% «verify_tables» "block_eq_hi[2]")) ∧
      σ (.n (val% «verify_tables» "public_eqs[1]")) = σ (.n (val% «verify_tables» "block_eq_hi[2]")) ∧
      σ (.n (val% «verify_tables» "pi_pull[0]")) = σ (.n (val% «verify_tables» "pi_line[0]")) ∧
      σ (.n (val% «verify_tables» "pi_pull[1]")) = σ (.n (val% «verify_tables» "pi_line[1]")) ∧
      σ (.n (val% «verify_tables» "pi_pull[2]")) = σ (.n (val% «verify_tables» "pi_line[2]")) ∧
      σ (.n (val% «verify_tables» "coord_vals[369]")) = σ (.n (val% «verify_tables» "x@4")) ∧
      σ (.n (val% «verify_tables» "coord_vals[370]")) = σ (.n (val% «verify_tables» "coord_val@3")) ∧
      σ (.n (val% «verify_tables» "coord_vals[371]")) = σ (.n (val% «verify_tables» "coord_val@4")) ∧
      σ (.n (val% «verify_tables» "coord_vals[372]")) = σ (.n (val% «verify_tables» "coord_val@5")) ∧
      σ (.n (val% «verify_tables» "coord_vals[375]")) = σ (.n (val% «verify_tables» "x@5")) := by
  have a0 := h.atomAt (pos% «verify_tables» "coord_vals[4]") (.copy (.n (val% «verify_tables» "coord_vals[4]")) (.n (val% «verify_tables» "coord_val@1"))) (by decide +kernel)
  have a1 := h.atomAt (pos% «verify_tables» "pi_push[0]") (.copy (.n (val% «verify_tables» "pi_push[0]")) (.n (val% «verify_tables» "pi_line[0]"))) (by decide +kernel)
  have a2 := h.atomAt (pos% «verify_tables» "pi_push[1]") (.copy (.n (val% «verify_tables» "pi_push[1]")) (.n (val% «verify_tables» "pi_line[1]"))) (by decide +kernel)
  have a3 := h.atomAt (pos% «verify_tables» "pi_push[2]") (.copy (.n (val% «verify_tables» "pi_push[2]")) (.n (val% «verify_tables» "pi_line[2]"))) (by decide +kernel)
  have a4 := h.atomAt (pos% «verify_tables» "coord_vals[5]") (.copy (.n (val% «verify_tables» "coord_vals[5]")) (.n (val% «verify_tables» "coord_val@6"))) (by decide +kernel)
  have a5 := h.atomAt (pos% «verify_tables» "coord_vals[6]") (.copy (.n (val% «verify_tables» "coord_vals[6]")) (.n (val% «verify_tables» "x@1"))) (by decide +kernel)
  have a6 := h.atomAt (pos% «verify_tables» "coord_vals[7]") (.copy (.n (val% «verify_tables» "coord_vals[7]")) (.n (val% «verify_tables» "x@2"))) (by decide +kernel)
  have a7 := h.atomAt (pos% «verify_tables» "coord_vals[8]") (.copy (.n (val% «verify_tables» "coord_vals[8]")) (.n (val% «verify_tables» "x@3"))) (by decide +kernel)
  have a8 := h.atomAt (pos% «verify_tables» "coord_vals[10]") (.copy (.n (val% «verify_tables» "coord_vals[10]")) (.n (val% «verify_tables» "coord_val@2"))) (by decide +kernel)
  have a9 := h.atomAt (pos% «verify_tables» "block_eq_hi[2]") (.copy (.n (val% «verify_tables» "block_eq_hi[2]")) (.n (val% «verify_tables» "eq_hi@3"))) (by decide +kernel)
  have a10 := h.atomAt (pos% «verify_tables» "public_eqs[0]") (.copy (.n (val% «verify_tables» "public_eqs[0]")) (.n (val% «verify_tables» "eq_hi@3"))) (by decide +kernel)
  have a11 := h.atomAt (pos% «verify_tables» "block_eq_hi[59]") (.copy (.n (val% «verify_tables» "block_eq_hi[59]")) (.n (val% «verify_tables» "block_eq_hi[0]"))) (by decide +kernel)
  have a12 := h.atomAt (pos% «verify_tables» "block_eq_hi[60]") (.copy (.n (val% «verify_tables» "block_eq_hi[60]")) (.n (val% «verify_tables» "block_eq_hi[1]"))) (by decide +kernel)
  have a13 := h.atomAt (pos% «verify_tables» "eq_mem_pull") (.copy (.n (val% «verify_tables» "eq_mem_pull")) (.n (val% «verify_tables» "eq_mem_push"))) (by decide +kernel)
  have a14 := h.atomAt (pos% «verify_tables» "block_eq_hi[61]") (.copy (.n (val% «verify_tables» "block_eq_hi[61]")) (.n (val% «verify_tables» "block_eq_hi[2]"))) (by decide +kernel)
  have a15 := h.atomAt (pos% «verify_tables» "public_eqs[1]") (.copy (.n (val% «verify_tables» "public_eqs[1]")) (.n (val% «verify_tables» "block_eq_hi[2]"))) (by decide +kernel)
  have a16 := h.atomAt (pos% «verify_tables» "pi_pull[0]") (.copy (.n (val% «verify_tables» "pi_pull[0]")) (.n (val% «verify_tables» "pi_line[0]"))) (by decide +kernel)
  have a17 := h.atomAt (pos% «verify_tables» "pi_pull[1]") (.copy (.n (val% «verify_tables» "pi_pull[1]")) (.n (val% «verify_tables» "pi_line[1]"))) (by decide +kernel)
  have a18 := h.atomAt (pos% «verify_tables» "pi_pull[2]") (.copy (.n (val% «verify_tables» "pi_pull[2]")) (.n (val% «verify_tables» "pi_line[2]"))) (by decide +kernel)
  have a19 := h.atomAt (pos% «verify_tables» "coord_vals[369]") (.copy (.n (val% «verify_tables» "coord_vals[369]")) (.n (val% «verify_tables» "x@4"))) (by decide +kernel)
  have a20 := h.atomAt (pos% «verify_tables» "coord_vals[370]") (.copy (.n (val% «verify_tables» "coord_vals[370]")) (.n (val% «verify_tables» "coord_val@3"))) (by decide +kernel)
  have a21 := h.atomAt (pos% «verify_tables» "coord_vals[371]") (.copy (.n (val% «verify_tables» "coord_vals[371]")) (.n (val% «verify_tables» "coord_val@4"))) (by decide +kernel)
  have a22 := h.atomAt (pos% «verify_tables» "coord_vals[372]") (.copy (.n (val% «verify_tables» "coord_vals[372]")) (.n (val% «verify_tables» "coord_val@5"))) (by decide +kernel)
  have a23 := h.atomAt (pos% «verify_tables» "coord_vals[375]") (.copy (.n (val% «verify_tables» "coord_vals[375]")) (.n (val% «verify_tables» "x@5"))) (by decide +kernel)
  simp only [Atom.Holds] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩

/-- **The three totals, from the atoms**: the framework's index values (`vt_fw`) and the selectors
(`vt_sels`) given. -/
theorem vt_totals_of {rd : Reader} {σ : Val} (hP : VtP rd σ) {bc : List K} (hbc : bc.length = 2 ^ 23)
    {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    {weights : List E} (hwl : weights.length = 16) (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights)
    (hpw : ∀ t < 6, σ (.n (vtPadV t)) = paddingWeight (point.take (vtHt rows t)) (vtRw rows t))
    (i0 : σ (.n (val% «verify_tables» "coord_val@1")) = indexMle (point.take 1)) (i0' : σ (.n (val% «verify_tables» "coord_vals[368]")) = σ (.n (val% «verify_tables» "coord_val@1")))
    (i1 : σ (.n (val% «verify_tables» "coord_val@6")) = indexMle (point.take lm)) (i1' : σ (.n (val% «verify_tables» "coord_vals[373]")) = σ (.n (val% «verify_tables» "coord_val@6")))
    (i2 : σ (.n (val% «verify_tables» "coord_val@2")) = indexMle (point.take 19)) (i2' : σ (.n (val% «verify_tables» "coord_vals[374]")) = σ (.n (val% «verify_tables» "coord_val@2")))
    (m0 : σ (.n (val% «verify_tables» "coord_val@3")) = σ (.n (val% «verify_tables» "x@1"))) (m1 : σ (.n (val% «verify_tables» "coord_val@4")) = σ (.n (val% «verify_tables» "x@2")))
    (m2 : σ (.n (val% «verify_tables» "coord_val@5")) = σ (.n (val% «verify_tables» "x@3")))
    (s0 : σ (.n (val% «verify_tables» "eq_hi@1")) = blockSel (vtSizesP lm (vtHt rows)) point.length 0 point)
    (s1 : σ (.n (val% «verify_tables» "eq_hi@2")) = blockSel (vtSizesP lm (vtHt rows)) point.length 1 point)
    (s2 : σ (.n (val% «verify_tables» "eq_mem")) = blockSel (vtSizesP lm (vtHt rows)) point.length 2 point)
    (s3 : σ (.n (val% «verify_tables» "eq_hi@3")) = blockSel (vtSizesP lm (vtHt rows)) point.length 3 point)
    (b0 : σ (.n (val% «verify_tables» "block_eq_hi[0]")) = σ (.n (val% «verify_tables» "eq_hi@1"))) (b1 : σ (.n (val% «verify_tables» "block_eq_hi[1]")) = σ (.n (val% «verify_tables» "eq_hi@2")))
    (b2 : σ (.n (val% «verify_tables» "eq_mem_push")) = σ (.n (val% «verify_tables» "eq_mem")))
    (b3 : σ (.n (val% «verify_tables» "block_eq_hi[2]")) = σ (.n (val% «verify_tables» "eq_hi@3")))
    (hS : ∀ i < lit% nTableBlocks, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (4 + i) point)
    (hsum : σ (.n (val% «verify_tables» "selector_sum@58")) = σ (.n (val% «verify_tables» "eq_hi@1")) + σ (.n (val% «verify_tables» "eq_hi@2")) + σ (.n (val% «verify_tables» "eq_mem")) + σ (.n (val% «verify_tables» "eq_hi@3")) +
      (vtPushPadData.map fun x ↦ σ (.n x.2.2.1)).sum)
    (hSC : ∀ i < lit% nCountBlocks, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hsumC : σ (.n (val% «verify_tables» "selector_sum@164")) = (vtCountPadData.map fun x ↦ σ (.n x.2.2.1)).sum) :
    σ (.n (val% «verify_tables» "bus_table_total[0]")) = (vtAcc0 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[1]")) = (vtAcc1 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[2]")) = (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))
      (σ (.n (val% «verify_tables» "s32.u2.s5#0")))).2 := by
  obtain ⟨c4, pa0, pa1, pa2, c5, c6, c7, c8, c10, e2, p0, q0, q1, qm, q2, p1, pb0, pb1, pb2, c366,
    c367, c368, c369, c372⟩ := vt_fw_copies hP
  set W : ℕ → E := fun i ↦ weights.getD i 0 with hWd
  have hw : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (W i) := fun i hi ↦ by
    have := hW i (by omega)
    rwa [← List.getD_eq_getElem _ 0] at this
  have hpw' : ∀ t < 6, paddingWeight (point.take (vtHt rows t)) (vtRw rows t) =
      σ (.n (vtPadV t)) := fun t ht ↦ (hpw t ht).symm
  have e0 := vt_total0 hbc weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) _ _ _ _ (fun c ↦ σ (.n c))
    (fun t ↦ σ (.n (vtPadV t))) s0.symm s1.symm s2.symm s3.symm (fun i hi ↦ hS i hi) hpw' hr
  have e1 := vt_total1 hbc weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0"))) _ _ _ _
    (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) s0.symm s1.symm s2.symm s3.symm
    (fun i hi ↦ hS i hi) hpw' hr
  have e2' := vt_total2 (bc := bc) (lm := lm) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))
    (σ (.n (val% «verify_tables» "s32.u2.s5#0"))) (fun c ↦ σ (.n c)) (fun t ↦ σ (.n (vtPadV t))) W (fun i hi ↦ hSC i hi) hpw' hr
  have hpad := vt_push_pad hP hw
  rw [vt_beta1 hP] at hpad
  have w2 : word 2 0 = gen := by simpa using word_two_pow (a := 1) (by norm_num)
  have w4 : word 4 0 = gen ^ 2 := by simpa using word_two_pow (a := 2) (by norm_num)
  have hfp : ∀ L : Layout, L.logMemory = lm → L.logBytecode = 19 →
      (∀ input m s, vtFpPush L weights point input m s = fingerprints weights input (point.take 1) m
        (point.take lm) (point.take 19) s 1 (Verifier.gpow 1) 1 1) ∧
      ∀ input m mf bf s, vtFpPull L weights point input m mf bf s = fingerprints weights input
        (point.take 1) m (point.take lm) (point.take 19) s (word 12261764870545049476 0) 1 mf bf := by
    intro L h1 h2
    refine ⟨fun input m s ↦ ?_, fun input m mf bf s ↦ ?_⟩ <;>
      simp only [vtFpPush, vtFpPull, h1, h2, vt_word_finalPc, Verifier.gpow, pow_zero]
  obtain ⟨fP, fQ⟩ := hfp (layoutOf bc lm rows) (vt_layout_logMemory bc lm rows)
    (vt_layout_logBytecode bc lm rows hbc)
  simp only [fP, fQ, fingerprints, vt_take3 weights (by omega), vt_take6 weights (by omega), dot,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, sepState, sepMem,
    sepBytecode, Verifier.gpow, pow_zero, pow_one, ← i0, ← i1, ← i2] at e0 e1
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, vt_push_total hP, vt_push_fw hP hw, hpad, vt_push_sel hP, hsum]
    simp only [c4, pa0, pa1, pa2, c5, c6, c7, c8, c10, p0, b0, b1, b2, b3, w2, w4, word_one, hWd]
    ring
  · rw [e1, vt_pull_total hP, vt_pull_fw hP hw, hpad, vt_pull_sel hP]
    simp only [q0, q1, qm, q2, p1, pb0, pb1, pb2, c366, c367, c368, c369, c372, i0', i1', i2', m0, m1, m2,
      b0, b1, b2, b3, w2, w4, word_one, hWd]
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
    σ (.n (val% «verify_tables» "bus_table_total[0]")) = (vtAcc0 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[1]")) = (vtAcc1 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))).2 ∧
    σ (.n (val% «verify_tables» "bus_table_total[2]")) = (vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))
      (σ (.n (val% «verify_tables» "s32.u2.s5#0")))).2 := by
  obtain ⟨h1p, hl1, hl2, s0, s1, s2, s3, b0, b1, b2, b3, hS, hsum, hSC, hsumC⟩ :=
    vt_sels hμ Lm hrd h hz hmu hml hE hidxc hlm hτ hkb
  have e0 : σ (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using hkb 0 (by norm_num)
  have k0 : σ (.n (val% «verify_tables» "kappa_g@1")) = gen ^ 1 := by rw [vt_fw1_kappa h, e0, one_mul]
  have k1 : σ (.n (val% «verify_tables» "kb[1]")) = gen ^ lm := by simpa using hkb 1 (by norm_num)
  have k2 : σ (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19 := by rw [vt_fw3_kappa h, e0, one_mul]
  obtain ⟨i0, i0', i1, i1', i2, i2', m0, m1, m2, -⟩ := vt_fw h hz h1p hl1 (by omega) hl2 k0 k1 k2
  exact vt_totals_of h.toP hbc hr hwl hW hpw i0 i0' i1 i1' i2 i2' m0 m1 m2 s0 s1 s2 s3 b0 b1 b2 b3 hS hsum hSC
    hsumC

end

end
end LeanVM.Guest.B1.Tables
