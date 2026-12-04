/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.PR

  **Part PR of `RingWeight::evaluate`** (labels 1030 to 1046): from R, the total moved to `a0`, `a1`, the saved
  registers reloaded, the return with `RingEvalC`'s post.

  ## Main results

  * `evaluate_passes`: the Model's value is the total after every pass.
  * `pr_proof`: `PRGoal`.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- With the lengths agreeing, the Model's value is the total after every coefficient's pass. -/
theorem evaluate_passes {X : Ctx} (h : X.x.length = X.n) : X.w.evaluate X.x = some (X.passes X.nc).1 := by
  unfold Model.RingWeightRust.evaluate Model.ringWeightRust Ctx.passes Ctx.nc
  rw [ite_eq_left (by rw [h]; rfl), List.take_length]

set_option rv_sym.heap true in
theorem pr_proof : PRGoal env p i L n need := by
  intro X Q ret top rest hH hk r M hX
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  obtain ⟨hFr, hl, ⟨g, hA⟩, h8, h19⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hroom := F.room
  have hal := F.al
  have hW := F.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hspn : X.sp.toNat = top.toNat - 0x180 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 0x180) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcM
  have hR := And.intro hFr.1 (And.intro h8 h19)
  obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hFM, hstM, -⟩ := hFr
  clear h8 h19
  unfold AtV
  rv_introT hR
  rv_symT hp stop [] with [hL]
  · rw [Tactic.rf_get_x1]
    exact s1.trans hE.1.1.1
  refine hk _ _ ⟨⟨?_, hFM, hstM, ?_⟩, hcM⟩
  · simp only [AbiRegs, Tactic.rf]
    exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2], s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, s27⟩
  refine ⟨g, X.live, hA, PostRel.refl _ _ _ _, rfl, (X.passes X.nc).1, evaluate_passes hl, ?_, ?_⟩
  · rw [Tactic.rf_get_x10]
  · rw [Tactic.rf_get_x11]

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.pr_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.pr_proof
