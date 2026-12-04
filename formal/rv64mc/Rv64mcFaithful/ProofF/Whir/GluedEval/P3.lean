/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P3

  **`I3Goal`** (labels 438 to 574): `base_mul(c0, k)`; `clmul_low(c1, k)`, from the cut I2 to the cut I3.

  ## Main results

  * `i3_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i3_proof : I3Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h6, h10, h11, h15, h16, h17, h28, h29, h30, h31, sb0, sb8, sc0⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  have sb8' : M.getMem (X.sp + 184#64) = cls (itOf s X.x qw qs k j).k 1 := sb8
  clear sb8
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h5 (And.intro h6 (And.intro h10 (And.intro h11 (And.intro h15
    (And.intro h16 (And.intro h17 (And.intro h28 (And.intro h29 (And.intro h30 h31))))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [900]
  refine total_upd .x13 (v := cls t.c1 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x12 (v := cls t.c1 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x11 (v := cls t.c1 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x1 (v := cls t.c1 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [1046]
  refine total_upd .x7 (v := Model.baseMul t.c0 t.k) (by rv_mem; rw [baseMul_vv]) ?_
  refine total_upd .x17 (v := t.c1.reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev t.c1) ?_
  rv_symTH hp stop [1062]
  refine total_upd .x5 (v := cls t.c1.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x6 (v := cls t.c1.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x8 (v := cls t.c1.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x17 (v := cls t.c1.reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [1150]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · simp only [sb8']; gz
  · simp only [sb8']; gz
  · simp only [sb8']; gz
  · simp only [qe8, qf0, qf8, qe0]
    simp only [Model.clmulLow, cls, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  · simp only [sb8']; gz
  · rfl
  · exact sb0
  · exact sc0

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i3_proof

end Rv64mc.ProofF.Whir.GluedEval
