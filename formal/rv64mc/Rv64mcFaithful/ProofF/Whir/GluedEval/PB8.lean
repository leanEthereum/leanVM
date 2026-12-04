/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB8

  **`B8Goal`** (labels 1479 to 1493): the epilogue, from the cut GX to the return through `GluedEvalC`'s return
  continuation (`Rets`).

  ## Main results

  * `b8_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

theorem allocAt_perm' {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

set_option rv_sym.heap true in
theorem b8_proof : B8Goal env p i L n need := by
  intro X Q ret top rest hH hk r M hX
  obtain ⟨hFr, hRes, hHp⟩ := hX
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h2, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hFM, hstM, -⟩ := hFr
  unfold AtV
  unfold Rets at hk
  rv_introT h2
  rv_symTH hp stop [] with [hL]
  · rw [Tactic.rf_get_x1]
    exact s1.trans hH.2.2.1.1.1.1
  · simp only [AbiRegs, Tactic.rf]
    exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2], s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, s27⟩
  · exact fun a h => h
  · obtain ⟨h, lv, hA, hperm, -, -⟩ := hHp
    refine ⟨h, X.live, allocAt_perm' hA (hperm.trans (by simp)), PostRel.refl _ _ _ _, rfl, ?_⟩
    exact hRes

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b8_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b8_proof

end Rv64mc.ProofF.Whir.GluedEval
