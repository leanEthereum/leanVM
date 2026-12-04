/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BFS

  **FS of `build_layout`** (`GFS`, labels 944 to 952, then 931 to 942, 953 to 960 where pushed): column `c ≥ 66`
  tested for a block of its own (the `q_keccak` slots and the output lanes have none): pushed (`BIx.segOwn`) to
  `FP` at `c + 1`, or skipped to `FS` at `c + 1` or, after the last column, to `BI`.

  ## Main results

  * `gFS`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BOwn

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

/-- **The skip test** (labels 944 to 949) on the columns from `66`: zero exactly for a column with a block of its
own. -/
theorem own_test : ∀ c, c < 158 → 66 ≤ c →
    ((BinOp.ult.eval (BitVec.ofNat 64 c) 80#64 |||
      BinOp.ult.eval (BitVec.ofNat 64 c + 18446744073709551485#64) 18446744073709551566#64 ^^^ 1#64) = 0#64 ↔
      ownCol c = true) := by
  decide +kernel

set_option rv_sym.heap true in
theorem gFS : GFS := by
  intro V L need hO D c hS k1 k2 k3 r M g lv hC
  obtain ⟨hc1, hc2, bI, hP1, h1c0, h1c8, hI, h25, h9, h8, h11, h19, h26⟩ := hC
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  have hl := sb_len_le c
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' (And.intro h25 (And.intro h9 (And.intro h8 h11))))
  rv_introT hR
  rv_symTH hp stop [1862, 1888, 1922] with [hL]
  all_goals
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R at *
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f8 : R .x8 = 66#64 := by rw [← hR]; exact Tactic.rf_get_x8 ..
    have f10 : R .x10 = r .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
    have f11 : R .x11 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x11 ..
    have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
    have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
    have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
    have f25 : R .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length := by rw [← hR]; exact Tactic.rf_get_x25 ..
    have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
    have hP2 := post1_regs hP1 f2 f20 f21 (f22.trans h22'.symm)
  · -- own: the push
    have hown := (own_test c hc2 hc1).1 hc
    exact BIx.segOwn hO hS (k1 hown) R M g lv ⟨hown, hc2, bI, hP2, h1c0, by rw [f10]; exact h1c8,
      by rw [f10]; exact hI, f25, by rw [← hR]; exact Tactic.rf_get_x9 .., f8, f19.trans h19, f26.trans h26⟩
  all_goals
    have hnown : ¬ ownCol c = true := fun h => hc_1 ((own_test c hc2 hc1).2 h)
    have e0 : cIx c = 0 := by
      unfold cIx; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnown h.1))]
    have hsb := sb_succ_not hnown
    rw [e0, Nat.add_zero] at k2 k3
    have f9 : R .x9 = BitVec.ofNat 64 (c + 1) := by
      rw [← hR, Tactic.rf_get_x9]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h1 : c + 1 < 158 ∨ c + 1 = 158 := by omega
  · -- skipped: `FS` at `c + 1`
    have hlt : c + 1 < 158 := by
      rcases h1 with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) hc
    exact k2 hnown hlt R M g lv ⟨by omega, hlt, bI, hP2, by rw [hsb]; exact h1c0, by rw [f10]; exact h1c8,
      by rw [hsb, f10]; exact hI, by rw [hsb]; exact f25, f9, f8, f11, f19.trans h19, f26.trans h26⟩
  · -- skipped, the last column: `BI`
    have heq : c + 1 = 158 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have e : stackedBlocksRust c = stackedBlocksRust 158 := by rw [← heq, hsb]
    rw [e, sb_length] at h1c0 hI f25
    rw [← h1c8] at hI
    exact k3 hnown heq R M g lv ⟨bI, hP2, h1c0, hI, f25, f19.trans h19, f26.trans h26⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gFS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gFS
