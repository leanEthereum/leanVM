/-
  Rv64mc.Table.BoolB2a4

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 4, at the image, each over every `env` with
  environment facts that do not read the heap's end, with its `within` corollary:

  * `ringSwitchB`, `ringSwitchW`: `ring_switch` with no abort from no ground challenge waiting, the stream and `s`
    `Placed`, budget `rsBudget`; on `Ok` no ground challenge left waiting.
  * `evaluateBasisB`, `evaluateBasisW`: `verify_stacked_opening`'s closure `evaluate_basis` (88) with no abort where
    every claim's weight fits the point (`StackClaimsOk`), budget `ebBudget`.
  * `lanesOfB`, `lanesOfW`: `verify_whir`'s closure `lanes_of` (86) with no abort, budget `loBudget`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB2a3
import Rv64mc.Table.BoolB1c
import Rv64mc.Proof.Whir.RingSwitchB
import Rv64mc.Proof.Whir.EvaluateBasisB
import Rv64mc.Proof.Whir.LanesOfB

namespace Rv64mc.Table.BoolB2a4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem lanesOfB :
    LanesOfB.specB env (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 :=
  LanesOfB.total env _ _ _ Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0.tmpl_eq
    Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0.wf
    (needE := Needs.Verifier.Whir.ExtRow) (needR := Needs.Alloc.Vec.VecE.Reserve)
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (by decide) (by decide) (by decide) (by decide) (BoolB2a.extRowW env hnext) (BoolB1a.reserveEW env hnext)
    (BoolB1a.allocW env hnext) (RuntimeT.handleError env)

theorem lanesOfW :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (LanesOfB.PreB env)
      (fun regs m r' m' => LanesOfT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + LanesOfB.loBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) :=
  LanesOfB.within (lanesOfB env hnext) fun hE => lanesOfB (env.lowerHeap hE) hnext

variable (hd : FieldT.ClmulTable env)
include hd

theorem evaluateBasisB :
    EvaluateBasisB.specB env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisB.total env _ _ _ Verifier.VerifyStackedOpening.Closure1.tmpl_eq
    Verifier.VerifyStackedOpening.Closure1.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1a.reserveEW env hnext) (RuntimeT.handleError env)
    (BoolB2a2.stackWeightEvaluateW env hd hnext) (BoolB1b.dotSliceB env hd)

theorem evaluateBasisW :
    HoldsT env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1 Needs.Verifier.VerifyStackedOpening.Closure1
      (EvaluateBasisB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateBasisB.ebBudget regs m) :=
  EvaluateBasisB.within (evaluateBasisB env hnext hd) fun hE => evaluateBasisB (env.lowerHeap hE) hnext hd

variable (hk : HashT.KeccakTables env)
include hk

theorem ringSwitchB :
    RingSwitchB.specB env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch Needs.Verifier.RingSwitch.RingSwitch :=
  RingSwitchB.total env _ _ _ Verifier.RingSwitch.RingSwitch.tmpl_eq Verifier.RingSwitch.RingSwitch.wf
    (needG := Needs.Verifier.Transcript.Transcript.GrindCheck) (needS := Needs.Verifier.Transcript.Transcript.Samples)
    (needC := Needs.Verifier.RingSwitch.RingCoefficients) (needT := Needs.Verifier.RingSwitch.RingTarget)
    (by decide) (by decide) (by decide) (by decide) (BoolB1c.grindCheckW env hk) (BoolB1c.samplesW env hk hnext)
    (BoolB2a3.ringCoefficientsW env hd hnext) (BoolB2a2.ringTargetW env hd hnext)

theorem ringSwitchW :
    HoldsT env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch Needs.Verifier.RingSwitch.RingSwitch
      (RingSwitchB.PreB env)
      (fun regs m r' m' => RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + RingSwitchB.rsBudget regs m)
      RingSwitchT.Out :=
  RingSwitchB.within (ringSwitchB env hnext hd hk) fun hE => ringSwitchB (env.lowerHeap hE) hnext hd hk

end Rv64mc.Table.BoolB2a4

/-- info: 'Rv64mc.Table.BoolB2a4.ringSwitchB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.ringSwitchB

/-- info: 'Rv64mc.Table.BoolB2a4.ringSwitchW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.ringSwitchW

/-- info: 'Rv64mc.Table.BoolB2a4.evaluateBasisB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.evaluateBasisB

/-- info: 'Rv64mc.Table.BoolB2a4.evaluateBasisW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.evaluateBasisW

/-- info: 'Rv64mc.Table.BoolB2a4.lanesOfB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.lanesOfB

/-- info: 'Rv64mc.Table.BoolB2a4.lanesOfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.lanesOfW
