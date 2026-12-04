/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P8

  **`I8Goal`** (labels 1088 to 1220): `P1`'s low word; the middle product's classes, from the cut I7 to the cut I8.

  ## Main results

  * `i8_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i8_proof : I8Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h5, h10, h11, h12, h13, h15, h16, h17, sa0, sb8, sc0⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode := hIC.code
  have h2 := hIC.x2
  obtain ⟨qe0, qf8, qf0, qe8, qd0, qd8, q108, q100, -⟩ := mks_sp hIC.mks
  have sc0' : M.getMem (X.sp + 192#64) = (itOf s X.x qw qs k j).p0 := sc0
  clear sc0
  generalize ht : itOf s X.x qw qs k j = t at *
  have hR := And.intro h2 (And.intro h5 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13
    (And.intro h15 (And.intro h16 h17)))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [2264]
  refine total_upd .x12 (v := t.p0 ^^^ t.p1) (by rv_mem; rw [sc0']) ?_
  refine total_upd .x29 (v := t.f0 ^^^ t.f1) (by rv_mem; rfl) ?_
  rv_symTH hp stop [2296]
  refine total_upd .x16 (v := cls (t.p0 ^^^ t.p1) 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x17 (v := cls (t.p0 ^^^ t.p1) 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x31 (v := cls (t.p0 ^^^ t.p1) 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x13 (v := cls (t.p0 ^^^ t.p1) 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  refine total_upd .x28 (v := cls (t.f0 ^^^ t.f1) 0) (by rv_mem; rw [qe8, cls, classMask_0]) ?_
  refine total_upd .x8 (v := cls (t.f0 ^^^ t.f1) 1) (by rv_mem; rw [qf0, cls, classMask_1]) ?_
  refine total_upd .x9 (v := cls (t.f0 ^^^ t.f1) 2) (by rv_mem; rw [qf8, cls, classMask_2]) ?_
  refine total_upd .x18 (v := cls (t.f0 ^^^ t.f1) 3) (by rv_mem; rw [qe0, cls, classMask_3]) ?_
  rv_symTH hp stop [2442]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rw [clmulLow_zm]; simp only [qf8, qe0]
    simp only [zm, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl
  · rw [qe0, zm, classMask_3]
  · gzc ((itOf s X.x qw qs k j).p0 ^^^ (itOf s X.x qw qs k j).p1)
  · simp only [q100, qd0, qd8, q108]; simp only [sw2, sw4, swapBits, bswap]
  · simp only [q100, qd0, qd8, q108]; simp only [sw2, sw4, swapBits, bswap]
  · rfl
  · gzc ((itOf s X.x qw qs k j).p0 ^^^ (itOf s X.x qw qs k j).p1)
  · gzc ((itOf s X.x qw qs k j).p0 ^^^ (itOf s X.x qw qs k j).p1)
  · rfl
  · gzc ((itOf s X.x qw qs k j).p0 ^^^ (itOf s X.x qw qs k j).p1)
  · exact sa0
  · exact sb8

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i8_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i8_proof

end Rv64mc.ProofF.Whir.GluedEval
