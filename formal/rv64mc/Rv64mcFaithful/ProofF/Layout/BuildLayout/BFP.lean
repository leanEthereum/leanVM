/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BFP

  **FP of `build_layout`** (`GFP`, labels 929 to 942, 953 to 960, 943): the filter's head on its pushing side at
  column `c`: to `FS` or `BI` from `66` on; below `66` column `c` pushed onto the index list (`do_reserve` of one
  where it is full, `FReserve.reserve_call`), to `FP` at `c + 1`.

  ## Main results

  * `gFP`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BOwn

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

set_option rv_sym.heap true in
theorem gFP : GFP := by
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
  have hR := And.intro h2 (And.intro h22' (And.intro h25 (And.intro h9 h8)))
  rv_introT hR
  rv_symTH hp stop [1868, 1917, 1888, 1922] with [hL]
  all_goals
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R at *
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f8 : R .x8 = 66#64 := by rw [← hR]; exact Tactic.rf_get_x8 ..
    have f9 : R .x9 = BitVec.ofNat 64 c := by rw [← hR]; exact Tactic.rf_get_x9 ..
    have f10 : R .x10 = r .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
    have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
    have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
    have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
    have f25 : R .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length := by rw [← hR]; exact Tactic.rf_get_x25 ..
    have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
    have hP2 := post1_regs hP1 f2 f20 f21 (f22.trans h22'.symm)
    simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hc hc_1
  · -- `BI`
    have e : c = 158 := by omega
    subst e
    rw [sb_length] at h1c0 hI f25
    rw [← h1c8] at hI
    exact k3 rfl R M g lv ⟨bI, hP2, h1c0, hI, f25, f19.trans h19, f26.trans h26⟩
  · -- `FS`
    exact k2 (by omega) (by omega) R M g lv ⟨by omega, by omega, bI, hP2, h1c0, by rw [f10]; exact h1c8,
      by rw [f10]; exact hI, f25, f9, f8, (show R .x11 = r .x11 by rw [← hR]; exact Tactic.rf_get_x11 ..).trans h11,
      f19.trans h19, f26.trans h26⟩
  · omega
  have h66 : c < 66 := by omega
  have hcf : cFP c = cIx c := by unfold cFP; rw [ite_eq_left_of_eq_true _ _ (eq_true h66)]
  have k1' := k1 h66
  rw [hcf] at hS k1'
  exact BIx.segOwn hO hS k1' R M g lv ⟨ownCol_lt c h66, by omega, bI, hP2, h1c0, by rw [f10]; exact h1c8,
    by rw [f10]; exact hI, f25, f9, f8, f19.trans h19, f26.trans h26⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gFP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gFP
