/-
  Rv64mc.Table.BoolB2a3

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 3, at the image, each over every `env` with
  environment facts that do not read the heap's end, with its `within` corollary:

  * `frobenius8W`: `frobenius_8`'s safety keeps `NEXT` (budget `0`), `Frobenius8SafeT.frobSafe` through
    `HoldsT.within`.
  * `ringCoefficientsB`, `ringCoefficientsW`: `ring_coefficients` with no abort, to its total postcondition, budget
    `rcBudget`.
  * `inducedWeightB`, `inducedWeightW`: `induced_weight` with no abort, budget `iwBudget`.
  * `gluedWeightEvaluateB`, `gluedWeightEvaluateW`: `GluedWeight::evaluate` with no abort, an `Ood` point as long as
    `x`, budget `gwBudget` (`induced_weight`'s at a `Queries` weight's sizes).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB2a2
import Rv64mc.Table.BoolB1c4
import Rv64mc.Proof.Whir.RingCoefficientsB
import Rv64mc.Proof.Whir.InducedWeightB
import Rv64mc.Proof.Whir.GluedWeightEvaluateB

namespace Rv64mc.Table.BoolB2a3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env)

theorem frobenius8W :
    RingCoefficientsB.FrobW env (liftProg fns) Idx.Verifier.RingSwitch.Frobenius8
      Needs.Verifier.RingSwitch.Frobenius8 :=
  HoldsT.within (Pre := fun _ (regs : RiscvZkvm.Rv64.Reg → Word) _ => 8 * (regs .x12).toNat < 2 ^ 64)
    (B := fun _ _ => 0) (Frobenius8SafeT.frobSafe (WhirT.frobenius8 env))
    (fun hE => Frobenius8SafeT.frobSafe (WhirT.frobenius8 (env.lowerHeap hE)))
    fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ => h

variable (hd : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hnext

theorem ringCoefficientsB :
    RingCoefficientsB.specB env (liftProg fns) Idx.Verifier.RingSwitch.RingCoefficients
      Needs.Verifier.RingSwitch.RingCoefficients :=
  RingCoefficientsB.total env _ _ _ Verifier.RingSwitch.RingCoefficients.tmpl_eq
    Verifier.RingSwitch.RingCoefficients.wf
    (needR := Needs.Alloc.Vec.VecE.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (needF := Needs.Verifier.RingSwitch.Frobenius8) (needM := Needs.Memcpy)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.reserveEW env hnext) (BoolB1a.allocW env hnext) (RuntimeT.handleError env) (BoolB1c4.eMulW env hd)
    (frobenius8W env) (BoolB0.memcpyW env)

theorem ringCoefficientsW :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingCoefficients Needs.Verifier.RingSwitch.RingCoefficients
      (RingCoefficientsB.PreB env)
      (fun regs m r' m' => RingCoefficientsT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + RingCoefficientsB.rcBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  RingCoefficientsB.within (ringCoefficientsB env hd hnext) fun hE => ringCoefficientsB (env.lowerHeap hE) hd hnext

theorem inducedWeightB :
    InducedWeightB.specB env (liftProg fns) Idx.Verifier.Whir.InducedWeight Needs.Verifier.Whir.InducedWeight :=
  InducedWeightB.total env _ _ _ Verifier.Whir.InducedWeight.tmpl_eq Verifier.Whir.InducedWeight.wf
    (needN := Needs.Verifier.Whir.Subspace.New) (needA := Needs.Verifier.Whir.Subspace.At)
    (needB := Needs.Verifier.Field.BaseMul) (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (by decide) (by decide) (by decide) (by decide) (BoolB2a.subspaceNewW env hd hnext)
    (BoolB2a.subspaceAtW env hd hnext) (BoolB1a.baseMulW env hd) (BoolB1c4.eMulW env hd)

theorem inducedWeightW :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.InducedWeight Needs.Verifier.Whir.InducedWeight
      (InducedWeightB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + InducedWeightB.iwBudget regs m)
      (Spec.Whir.SretOut Layouts.ResultE.byteSize) :=
  InducedWeightB.within (inducedWeightB env hd hnext) fun hE => inducedWeightB (env.lowerHeap hE) hd hnext

theorem gluedWeightEvaluateB :
    GluedWeightEvaluateB.specB env (liftProg fns) Idx.Verifier.Whir.GluedWeight.Evaluate
      Needs.Verifier.Whir.GluedWeight.Evaluate :=
  GluedWeightEvaluateB.total env _ _ _ Verifier.Whir.GluedWeight.Evaluate.tmpl_eq
    Verifier.Whir.GluedWeight.Evaluate.wf (by decide) (by decide) (inducedWeightB env hd hnext)
    (BoolB1b.eqEvalSafeB env hd)

theorem gluedWeightEvaluateW :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.GluedWeight.Evaluate Needs.Verifier.Whir.GluedWeight.Evaluate
      (GluedWeightEvaluateB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + GluedWeightEvaluateB.gwBudget regs m)
      (Spec.Whir.SretOut Layouts.ResultE.byteSize) :=
  GluedWeightEvaluateB.within (gluedWeightEvaluateB env hd hnext) fun hE =>
    gluedWeightEvaluateB (env.lowerHeap hE) hd hnext

end Rv64mc.Table.BoolB2a3

/-- info: 'Rv64mc.Table.BoolB2a3.frobenius8W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.frobenius8W

/-- info: 'Rv64mc.Table.BoolB2a3.ringCoefficientsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.ringCoefficientsB

/-- info: 'Rv64mc.Table.BoolB2a3.ringCoefficientsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.ringCoefficientsW

/-- info: 'Rv64mc.Table.BoolB2a3.inducedWeightB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.inducedWeightB

/-- info: 'Rv64mc.Table.BoolB2a3.inducedWeightW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.inducedWeightW

/-- info: 'Rv64mc.Table.BoolB2a3.gluedWeightEvaluateB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.gluedWeightEvaluateB

/-- info: 'Rv64mc.Table.BoolB2a3.gluedWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a3.gluedWeightEvaluateW
