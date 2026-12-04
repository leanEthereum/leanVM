/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P5

  **`I5Goal`** (labels 721 to 839): `clmul_low(p0, f0)`'s masked classes and its reversed product, from the cut I4 to
  the cut I5.

  ## Main results

  * `i5_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i5_proof : I5Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h7, h10, h11, h12, h13, h14, h15, h16, h17, sb0, sc0⟩ := hG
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
  have hR := And.intro h2 (And.intro h5 (And.intro h7 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13
    (And.intro h14 (And.intro h15 (And.intro h16 h17)))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [1556]
  refine total_upd .x14 (v := t.p0.reverse) (by rv_mem; simp only [q108]; exact rev_sw2 _) ?_
  refine total_upd .x6 (v := t.f0.reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev t.f0) ?_
  rv_symTH hp stop [1588]
  refine total_upd .x7 (v := cls t.p0.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x28 (v := cls t.p0.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x29 (v := cls t.p0.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x14 (v := cls t.p0.reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  refine total_upd .x30 (v := cls t.f0.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x31 (v := cls t.f0.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x8 (v := cls t.f0.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x6 (v := cls t.f0.reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [1680]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rw [qf8, zm, classMask_2]
  · rw [qf0, zm, classMask_1]
  · gzc (itOf s X.x qw qs k j).p0
  · rw [qe8, zm, classMask_0]
  · simp only [qe8, qf0, qf8, qe0]
    simp only [Model.clmulLow, cls, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  · rfl
  · rfl
  · rfl
  · exact sb0
  · exact sc0

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i5_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i5_proof

end Rv64mc.ProofF.Whir.GluedEval
