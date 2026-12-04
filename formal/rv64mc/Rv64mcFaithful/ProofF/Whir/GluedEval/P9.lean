/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P9

  **`I9Goal`** (labels 1221 to 1339): the middle product's reversed product and pieces, `P0`'s high word, the masks
  reloaded, from the cut I8 to the cut I9.

  ## Main results

  * `i9_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i9_proof : I9Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h6, h7, h12, h14, h15, h17, h28, h29, h30, sa0, sb8⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  have sa0' : M.getMem (X.sp + 160#64) =
      (Model.clmulLow (itOf s X.x qw qs k j).p0.reverse (itOf s X.x qw qs k j).f0.reverse).reverse := sa0
  clear sa0
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h12 (And.intro h14 (And.intro h15
    (And.intro h17 (And.intro h28 (And.intro h29 h30)))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [2542]
  refine total_upd .x12 (v := (t.p0 ^^^ t.p1).reverse) (by rv_mem; exact rev_sw2 _) ?_
  refine total_upd .x13 (v := (t.f0 ^^^ t.f1).reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev (t.f0 ^^^ t.f1)) ?_
  rv_symTH hp stop [2574]
  refine total_upd .x16 (v := cls (t.p0 ^^^ t.p1).reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x29 (v := cls (t.p0 ^^^ t.p1).reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x31 (v := cls (t.p0 ^^^ t.p1).reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x12 (v := cls (t.p0 ^^^ t.p1).reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  refine total_upd .x8 (v := cls (t.f0 ^^^ t.f1).reverse 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x9 (v := cls (t.f0 ^^^ t.f1).reverse 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x18 (v := cls (t.f0 ^^^ t.f1).reverse 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x13 (v := cls (t.f0 ^^^ t.f1).reverse 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [2680]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · rfl
  · rfl
  · exact q108
  · simp only [qe8, qf0, qf8, qe0]
    simp only [Model.clmulLow, cls, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  · rfl
  · rw [sa0', hiv]
  · simp only [qe8, qf0]; simp only [zm, classMask_0, classMask_1]
  · rfl
  · rfl
  · rfl
  · exact qe0
  · exact qe8
  · exact qf0
  · exact qd0
  · exact qf8
  · exact q100
  · exact qd8
  · rfl
  · exact sb8

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i9_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i9_proof

end Rv64mc.ProofF.Whir.GluedEval
