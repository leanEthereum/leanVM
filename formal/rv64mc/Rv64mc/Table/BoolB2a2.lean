/-
  Rv64mc.Table.BoolB2a2

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 2, at the image, each over every `env` with
  environment facts that do not read the heap's end, with its `within` corollary:

  * `eqAboveSafeW`: `Placement::eq_above`'s safety with no abort and its heap use (`StackWeightEvaluateB.eqAboveSafeB`
    over `BoolB1bI.eqAboveB`).
  * `stackWeightEvaluateB`, `stackWeightEvaluateW`: `StackWeight::evaluate` with no abort where the weight fits the
    point (`StackClaimsOkB.WeightOk`), budget `wBudget`.
  * `ringTargetB`, `ringTargetW`: `ring_target` with no abort, budget `rtBudget`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB2a
import Rv64mc.Table.BoolB1bI
import Rv64mc.Proof.Whir.StackWeightEvaluateB
import Rv64mc.Proof.Whir.RingTargetB
import Rv64mc.Table.WhirT6d

namespace Rv64mc.Table.BoolB2a2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

theorem eqAboveSafeW :
    StackWeightEvaluateB.EqAboveSafeB env (liftProg fns) Idx.Verifier.Multilinear.Placement.EqAbove
      Needs.Verifier.Multilinear.Placement.EqAbove :=
  HoldsT.within (B := Proof.Multilinear.EqAboveB.eqAboveBudget)
    (Pre := fun e (regs : RiscvZkvm.Rv64.Reg → Word) m =>
      Proof.Multilinear.OwnSliceT.OwnSlice e m (regs .x2) (regs .x12) (regs .x13).toNat ∧
      (regs .x10).toNat ≤ (regs .x13).toNat ∧ Fits e Proof.Multilinear.EqAboveB.eqAboveBudget regs m)
    (StackWeightEvaluateB.eqAboveSafeB (BoolB1bI.eqAboveB env hnext hd))
    (fun hE => StackWeightEvaluateB.eqAboveSafeB (BoolB1bI.eqAboveB (env.lowerHeap hE) hnext hd))
    fun hE _ _ _ _ ⟨⟨⟨_, ht⟩, hs, _, hn, ⟨ho, hv, hf⟩, _⟩, _⟩ hle => by
      have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
      refine ⟨Proof.Multilinear.OwnSliceB.lower ho (by rw [ht]; omega) hn (by omega), hv, ?_⟩
      unfold Fits
      rw [Env.lowerHeap_heapEnd hhE]
      exact Nat.le_of_eq hle

theorem stackWeightEvaluateB :
    StackWeightEvaluateB.specB env (liftProg fns) Idx.Verifier.StackWeight.Evaluate
      Needs.Verifier.StackWeight.Evaluate :=
  StackWeightEvaluateB.total env _ _ _ Verifier.StackWeight.Evaluate.tmpl_eq Verifier.StackWeight.Evaluate.wf
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2a.ringWeightEvaluateB env hd hnext) (BoolB1b.eqEvalSafeB env hd) (eqAboveSafeW env hd hnext)
    (FieldT.eMul env hd) (RuntimeT.sliceIndexFail env)

theorem stackWeightEvaluateW :
    HoldsT env (liftProg fns) Idx.Verifier.StackWeight.Evaluate Needs.Verifier.StackWeight.Evaluate
      (StackWeightEvaluateB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + StackClaimsOkB.wBudget (regs .x12).toNat) :=
  StackWeightEvaluateB.within (stackWeightEvaluateB env hd hnext) fun hE =>
    stackWeightEvaluateB (env.lowerHeap hE) hd hnext

theorem ringTargetB :
    RingTargetB.specB env (liftProg fns) Idx.Verifier.RingSwitch.RingTarget Needs.Verifier.RingSwitch.RingTarget :=
  RingTargetB.total env _ _ _ Verifier.RingSwitch.RingTarget.tmpl_eq Verifier.RingSwitch.RingTarget.wf
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needS := Needs.Verifier.RingSwitch.RingPsi)
    (needF := Needs.Verifier.RingSwitch.Frobenius8) (needP := Needs.Verifier.Multilinear.PolyEval)
    (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (RuntimeT.handleError env) (BoolB1a.reserveEW env hnext)
    (MultilinearT.ringPsi env hd) (WhirT.frobenius8 env) (MultilinearT.polyEval env hd) (FieldT.eMul env hd)

theorem ringTargetW :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingTarget Needs.Verifier.RingSwitch.RingTarget
      (RingTargetB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + RingTargetB.rtBudget regs m) :=
  RingTargetB.within (ringTargetB env hd hnext) fun hE => ringTargetB (env.lowerHeap hE) hd hnext

end Rv64mc.Table.BoolB2a2

/-- info: 'Rv64mc.Table.BoolB2a2.eqAboveSafeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a2.eqAboveSafeW

/-- info: 'Rv64mc.Table.BoolB2a2.stackWeightEvaluateB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a2.stackWeightEvaluateB

/-- info: 'Rv64mc.Table.BoolB2a2.stackWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a2.stackWeightEvaluateW

/-- info: 'Rv64mc.Table.BoolB2a2.ringTargetB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a2.ringTargetB

/-- info: 'Rv64mc.Table.BoolB2a2.ringTargetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a2.ringTargetW
