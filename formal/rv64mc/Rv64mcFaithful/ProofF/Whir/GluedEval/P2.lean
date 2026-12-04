/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P2

  **`I2Goal`** (labels 318 to 437): `clmul(c0, k)`, from the cut I1 to the cut I2.

  ## Main results

  * `i2_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i2_proof : I2Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h1, h5, h6, h7, h13, h15, h16, h17, h18, h26, h30, s90, s98, sa0, sb0, sb8, sc0⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  have s90' : M.getMem (X.sp + 144#64) = zp (itOf s X.x qw qs k j).c0 (itOf s X.x qw qs k j).k 1 3 := s90
  have s98' : M.getMem (X.sp + 152#64) = zp (itOf s X.x qw qs k j).c0 (itOf s X.x qw qs k j).k 0 3 := s98
  have sa0' : M.getMem (X.sp + 160#64) = zp (itOf s X.x qw qs k j).c0 (itOf s X.x qw qs k j).k 2 3 := sa0
  clear s90 s98 sa0
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h1 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h13 (And.intro h15
    (And.intro h16 (And.intro h17 (And.intro h18 (And.intro h26 h30))))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [664]
  refine total_upd .x9 (v := cls t.c0.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x19 (v := cls t.c0.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x20 (v := cls t.c0.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x13 (v := cls t.c0.reverse 3) (by rv_mem; rw [cls, classMask_3]) ?_
  refine total_upd .x28 (v := cls t.k.reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x29 (v := cls t.k.reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x31 (v := cls t.k.reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x30 (v := cls t.k.reverse 3) (by rv_mem; rw [cls, classMask_3]) ?_
  rv_symTH hp stop [748]
  refine total_upd .x10 (v := Model.clmulLow t.c0.reverse t.k.reverse) (by
    rv_mem; simp only [qe8, qf0, qf8, qe0]
    simp only [Model.clmulLow, cls, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl) ?_
  refine total_upd .x11 (v := zp t.c0 t.k 3 3) (by rv_mem; gz) ?_
  rv_symTH hp stop [864]
  refine total_upd .x10 (v := (Model.clmulLow t.c0.reverse t.k.reverse).reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev (Model.clmulLow t.c0.reverse t.k.reverse)) ?_
  rv_symTH hp stop [876]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · rfl
  · rw [vv_code]
  · rw [clmulLow_zm]; simp only [s90', s98', sa0', qe8, qf0, qf8, qe0]
    simp only [zm, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  all_goals try rfl
  · exact sb0
  · exact sb8
  · exact sc0

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i2_proof

end Rv64mc.ProofF.Whir.GluedEval
