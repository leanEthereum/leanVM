/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P6

  **`I6Goal`** (labels 840 to 976): `P0`'s low word and reversed product spilled; `clmul_low(p1, f1)`'s classes, from
  the cut I5 to the cut I6.

  ## Main results

  * `i6_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i6_proof : I6Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h10, h11, h12, h13, h14, h15, h16, h17, sb0, sc0⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  have sb0' : M.getMem (X.sp + 176#64) = (itOf s X.x qw qs k j).p1 := sb0
  clear sb0
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14
    (And.intro h15 (And.intro h16 h17)))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [1768]
  refine total_upd .x10 (v := Model.clmulLow t.p0 t.f0) (by
    rv_mem; rw [clmulLow_zm]; simp only [qe0]
    simp only [zm, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl) ?_
  rv_symTH hp stop [1806]
  refine total_upd .x14 (v := t.p1) (by rv_mem; exact sb0') ?_
  refine total_upd .x13 (v := cls t.p1 0) (by rv_mem; rw [sb0', qe8, cls, classMask_0]) ?_
  refine total_upd .x7 (v := cls t.p1 1) (by rv_mem; rw [sb0', qf0, cls, classMask_1]) ?_
  refine total_upd .x28 (v := cls t.p1 2) (by rv_mem; rw [sb0', qf8, cls, classMask_2]) ?_
  refine total_upd .x29 (v := cls t.p1 3) (by rv_mem; rw [sb0', qe0, cls, classMask_3]) ?_
  refine total_upd .x30 (v := cls t.f1 0) (by rv_mem; rw [qe8, cls, classMask_0, It.f1]) ?_
  refine total_upd .x31 (v := cls t.f1 1) (by rv_mem; rw [qf0, cls, classMask_1, It.f1]) ?_
  refine total_upd .x8 (v := cls t.f1 2) (by rv_mem; rw [qf8, cls, classMask_2, It.f1]) ?_
  refine total_upd .x9 (v := cls t.f1 3) (by rv_mem; rw [qe0, cls, classMask_3, It.f1]) ?_
  rv_symTH hp stop [1844]
  refine total_upd .x12 (v := (Model.clmulLow t.p0.reverse t.f0.reverse).reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev (Model.clmulLow t.p0.reverse t.f0.reverse)) ?_
  rv_symTH hp stop [1870]
  refine total_upd .x5 (v := t.p1) (by rv_mem; rfl) ?_
  rv_symTH hp stop [1954]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC ?_ ?_ ?_, ?_⟩
  · repeat' (first | exact FrameW.refl _ _ | refine FrameW.setMem ?_ ?_)
    all_goals (unfold SW2; rw [hH.sp_add_toNat (by norm_num)]; omega)
  · simp only [MachineState.code_setMem]
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · gzc (itOf s X.x qw qs k j).p1
  · gzc (itOf s X.x qw qs k j).p1
  · gzc (itOf s X.x qw qs k j).p1
  · gzc (itOf s X.x qw qs k j).p1
  · gzc (itOf s X.x qw qs k j).p1
  · simp only [qd0, q100, qd8, q108]; simp only [sw2, sw4, swapBits, bswap]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact sc0

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i6_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i6_proof

end Rv64mc.ProofF.Whir.GluedEval
