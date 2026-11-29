/-
  Rv64mc.Table.BoolB2a4

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 4, at the image, each over every `env` with
  environment facts that do not read the heap's end, with its `within` corollary:

  * `ringSwitchB`, `ringSwitchW`: `ring_switch` with no abort from no ground challenge waiting, the stream and `s`
    `Placed`, budget `rsBudget`; on `Ok` no ground challenge left waiting.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB2a3
import Rv64mc.Table.BoolB1c
import Rv64mc.Proof.Whir.RingSwitchB

namespace Rv64mc.Table.BoolB2a4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir Rv64mc.Proof.Runtime

variable (env : Env) (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hd hk hnext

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
  RingSwitchB.within (ringSwitchB env hd hk hnext) fun hE => ringSwitchB (env.lowerHeap hE) hd hk hnext

end Rv64mc.Table.BoolB2a4

/-- info: 'Rv64mc.Table.BoolB2a4.ringSwitchB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.ringSwitchB

/-- info: 'Rv64mc.Table.BoolB2a4.ringSwitchW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a4.ringSwitchW
