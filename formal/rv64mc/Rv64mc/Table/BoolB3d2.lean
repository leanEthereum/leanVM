/-
  Rv64mc.Table.BoolB3d2

  Wave 8 track B3d batch 2, at the image (`liftProg Gen.fns`):

  * `ringSwitchPt`: `ring_switch` (function 61) moves its point into the weight (`WalkB.HRsPt`, owed by `walk`'s part
    `S7X`), from `RingSwitchPt.pt` with the callees' total theorems as in `WhirT6f.ringSwitch`
    (`TranscriptT3.grindCheck`, `TranscriptT3.samples`, `WhirT6d.ringCoefficients`, `WhirT6d.ringTarget`). Open:
    `clmul_low`'s table (`FieldT.ClmulTable`), the keccak tables (`HashT.KeccakTables`), `NEXT`'s data reference and
    the heap's end (`env`): environment facts.

  ## Main results

  * `ringSwitchPt`
-/

import Rv64mc.Table.WhirT6f
import Rv64mc.Proof.Whir.RingSwitchPt
import Rv64mc.Proof.WalkB.S7XDefs

namespace Rv64mc.Table.BoolB3d2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env)

/-- **`ring_switch` moves its point into the weight** (function 61). -/
theorem ringSwitchPt (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    WalkB.HRsPt env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch Needs.Verifier.RingSwitch.RingSwitch :=
  Whir.RingSwitchPt.pt env _ _ _ Verifier.RingSwitch.RingSwitch.tmpl_eq Verifier.RingSwitch.RingSwitch.wf
    (needG := Needs.Verifier.Transcript.Transcript.GrindCheck) (needS := Needs.Verifier.Transcript.Transcript.Samples)
    (needC := Needs.Verifier.RingSwitch.RingCoefficients) (needT := Needs.Verifier.RingSwitch.RingTarget)
    (by decide) (by decide) (by decide) (by decide) (TranscriptT3.grindCheck env hk)
    (TranscriptT3.samples env hk hnext hend) (WhirT6d.ringCoefficients env hd hnext hend)
    (WhirT6d.ringTarget env hd hnext hend)

end Rv64mc.Table.BoolB3d2

/-- info: 'Rv64mc.Table.BoolB3d2.ringSwitchPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3d2.ringSwitchPt
