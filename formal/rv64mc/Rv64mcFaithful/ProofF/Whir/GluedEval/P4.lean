/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P4

  **`I4Goal`** (labels 575 to 720): `base_mul(c1, k)`, `f`; `clmul_low(p0, f0)`'s classes, from the cut I3 to the
  cut I4.

  ## Main results

  * `i4_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem i4_proof : I4Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIC, hG⟩ := hG
  dsimp only at hG
  obtain ⟨h7, h10, h11, h12, h13, h14, h15, sb0, sc0⟩ := hG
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
  have hR := And.intro h2 (And.intro h7 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13
    (And.intro h14 h15))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [1258]
  refine total_upd .x12 (v := (Model.clmulLow t.c1.reverse t.k.reverse).reverse) (by
    rv_mem; simp only [q100, qd0, qd8, q108]; grev (Model.clmulLow t.c1.reverse t.k.reverse)) ?_
  rv_symTH hp stop [1272]
  refine total_upd .x13 (v := vv t.c1 t.k) (by rv_mem; rw [vv_code]) ?_
  refine total_upd .x10 (v := Model.clmulLow t.c1 t.k) (by
    rv_mem; rw [clmulLow_zm]; simp only [qe8, qf0, qf8, qe0]
    simp only [zm, classMask_0, classMask_1, classMask_2, classMask_3]; ac_rfl) ?_
  rv_symTH hp stop [1292]
  refine total_upd .x14 (v := cls t.p0 1) (by rv_mem; rw [sc0', qf0, cls, classMask_1]) ?_
  refine total_upd .x5 (v := cls t.p0 2) (by rv_mem; rw [sc0', qf8, cls, classMask_2]) ?_
  refine total_upd .x17 (v := cls t.f0 2) (by rv_mem; rw [qf8, It.f0, cls_f2]) ?_
  refine total_upd .x28 (v := cls t.f0 3) (by rv_mem; rw [qe0, It.f0, cls_f3]) ?_
  rv_symTH hp stop [1322]
  refine total_upd .x31 (v := cls t.p0 0) (by rv_mem; rw [sc0', qe8, cls, classMask_0]) ?_
  refine total_upd .x12 (v := cls t.p0 3) (by rv_mem; rw [sc0', qe0, cls, classMask_3]) ?_
  refine total_upd .x6 (v := cls t.f0 0) (by rv_mem; rw [qe8, cls, It.f0, classMask_0, BitVec.xor_comm]) ?_
  refine total_upd .x8 (v := cls t.f0 1) (by rv_mem; rw [qf0, It.f0, cls_f1]) ?_
  refine total_upd .x16 (v := t.f0) (by rv_mem; rw [It.f0, BitVec.xor_comm]) ?_
  rv_symTH hp stop [1442]
  subst ht
  refine hk _ _ ⟨ic_keep hH hIC (FrameW.refl _ _) rfl ?_, ?_⟩
  · rv_mem; rfl
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · gzc (itOf s X.x qw qs k j).p0
  · rfl
  · gzc (itOf s X.x qw qs k j).p0
  · gzc (itOf s X.x qw qs k j).p0
  · exact BitVec.mul_comm _ _
  · gzc (itOf s X.x qw qs k j).p0
  · simp only [sc0', qd8, q100, qd0]; simp only [sw4, swapBits, bswap]
  · rfl
  · rfl
  · rw [baseMul_vv]
  · exact sb0
  · exact sc0'

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i4_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i4_proof

end Rv64mc.ProofF.Whir.GluedEval
