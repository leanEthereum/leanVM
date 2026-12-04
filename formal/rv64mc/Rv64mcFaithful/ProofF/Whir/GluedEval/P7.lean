/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P7

  **`I7Goal`** (labels 977 to 1087): `clmul_low(p1, f1)`'s pieces and its reversed product, from the cut I6 to the cut
  I7.

  ## Main results

  * `i7_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i7_proof : I7Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h6, h7, h10, h11, h12, h13, h15, h16, h17, sa0, sb8, sc0⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h10 (And.intro h11 (And.intro h12
    (And.intro h13 (And.intro h15 (And.intro h16 h17)))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [2054]
  refine total_upd .x13 (v := t.p1.reverse) (by rv_mem; exact rev_sw2 _) ?_
  refine total_upd .x28 (v := t.f1.reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; rw [It.f1]; grev (Model.baseMul t.c1 t.k)) ?_
  rv_symTH hp stop [2086]
  refine total_upd .x29 (v := cls t.p1.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x30 (v := cls t.p1.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x31 (v := cls t.p1.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x13 (v := cls t.p1.reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  refine total_upd .x8 (v := cls t.f1.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x9 (v := cls t.f1.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x18 (v := cls t.f1.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x28 (v := cls t.f1.reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [2176]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · rfl
  · simp only [qe8, qf0]; simp only [zm, classMask_0, classMask_1]
  · gzc (itOf s X.x qw qs k j).p1
  · simp only [qe8, qf0, qf8, qe0]
    simp only [Model.clmulLow, cls, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  · rfl
  · rfl
  · rfl
  · exact sa0
  · exact sb8
  · exact sc0

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i7_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i7_proof

end Rv64mc.ProofF.Whir.GluedEval
