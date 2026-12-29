module

public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Step
public meta import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Cuts

/-!
# `.LBB86_4` with a window of 4 bytes

Its walk, its edges and each leaf's outcome (`Outc`), all checked in this module (the kernel reads
the walk's states only here), in chunks of 8 leaves, then its step (`byte_step`).
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ConvertsFromUtf8 (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false
-- One tactic script serves every leaf: some leaves use only some of the conditions' readings.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

sym_walk wByte4 := run code (jumpTable code) cuts (byte 4).i (byte 4).S

theorem byte4_edges : (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S)).all
    (edgeChk (byte 4)) = true := by rw [wByte4]; decide +kernel

theorem byte4_outc0 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.take 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S)),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc1 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.take 8 (List.drop 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S))),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc2 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.take 8 (List.drop 8 (List.drop 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S)))),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc3 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.take 8 (List.drop 8 (List.drop 8 (List.drop 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S))))),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc4 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.take 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S)))))),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc5 [Kraken.Labels] (env : Env) (n i : Nat) (v : Nat → Nat)
    (hh : OutcHyp 4 env n i v) : ∀ lf ∈ List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S)))))),
      CondsOk env lf.conds → Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  obtain ⟨h3, h19, hin, hn, hK, hl, hv, ht⟩ := hh
  have hw0 := hl 0 (by decide)
  have hx1 := hl 1 (by decide)
  have hx2 := hl 2 (by decide)
  have hx3 := hl 3 (by decide)
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  have hv3 := hv 3
  have e0 := wHigh_eval hw0 hv0
  have e1 := w240_eval hw0 hv0
  have e2 := w224_eval hw0 hv0
  have e3 := wNe244_eval hw0 hv0
  have e4 := wNe237_eval hw0 hv0
  have e5 := wF1F3_eval hw0 hv0
  have e6 := wE1EC_eval hw0 hv0
  have e7 := wNeEE_eval hw0 hv0
  have e8 := t4_eval hw0 hv0 ht
  have e9 := t3_eval hw0 hv0 ht
  have e10 := tNe2_eval hw0 hv0 ht
  have e11 := availN_eval (k := 1) h19 h3 (by decide) hn hin
  have e12 := availN_eval (k := 2) h19 h3 (by decide) hn hin
  have e13 := availN_eval (k := 3) h19 h3 (by decide) hn hin
  have e14 := x90BF_eval hx1 hv1
  have e15 := xA0BF_eval hx1 hv1
  have e16 := xNotCont_eval hx1 hv1
  have e17 := x808F_eval hx1 hv1
  have e18 := x809F_eval hx1 hv1
  have e19 := cont_eval hx1 hv1
  have e20 := notCont_eval hx1 hv1
  have e21 := contL_eval hx1 hv1
  have e22 := cont_eval hx2 hv2
  have e23 := notCont_eval hx2 hv2
  have e24 := contL_eval hx2 hv2
  have e25 := cont_eval hx3 hv3
  have e26 := notCont_eval hx3 hv3
  have e27 := contL_eval hx3 hv3
  rw [wByte4]
  simp only [leavesOf, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros
  all_goals
    intro hc
    simp only [CondsOk, AllOf, and_true, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    casesm* _ ∧ _
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, ?_⟩
    all_goals first
      | exact absurd hs (by decide)
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact ⟨by omega, rfl, rfl⟩
      | exact ⟨by omega, by unfold rustW; split_ifs <;> first | rfl | omega⟩
      | exact ⟨rfl, _, rfl, .inr ⟨by omega, rfl⟩⟩
      | (refine ⟨rfl, _, rfl, .inl ⟨by omega, ?_⟩⟩; unfold rustW; split_ifs <;> first | rfl | omega)
      | (exfalso; omega)

theorem byte4_outc [Kraken.Labels] : ∀ lf ∈ leavesOf (run code (jumpTable code) cuts (byte 4).i (byte 4).S),
    ∀ (env : Env) n i v, OutcHyp 4 env n i v → CondsOk env lf.conds →
      Outc n i (v 0) (v 1) (v 2) (v 3) lf := by
  intro lf hlf env n i v hh hc
  rcases mem_chunk 8 hlf with hlf | hlf
  · exact byte4_outc0 env n i v hh lf hlf hc
  rcases mem_chunk 8 hlf with hlf | hlf
  · exact byte4_outc1 env n i v hh lf hlf hc
  rcases mem_chunk 8 hlf with hlf | hlf
  · exact byte4_outc2 env n i v hh lf hlf hc
  rcases mem_chunk 8 hlf with hlf | hlf
  · exact byte4_outc3 env n i v hh lf hlf hc
  rcases mem_chunk 8 hlf with hlf | hlf
  · exact byte4_outc4 env n i v hh lf hlf hc
  exact byte4_outc5 env n i v hh lf hlf hc

/-- **`.LBB86_4` with a window of 4 bytes.** -/
theorem byte4_step [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {g : Nat → BitVec 64}
    {st : MachineState} (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH (byte 4) (ByteP 4 bs m0) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs (.byte 4) g)) st := by
  have hw := wByte4
  have he := byte4_edges
  have ho := byte4_outc
  rw [hw] at he ho
  exact byte_step (by decide) (by decide) hw he (fun lf hlf env n i v ↦ ho lf hlf env n i v) hp hpre hA

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
