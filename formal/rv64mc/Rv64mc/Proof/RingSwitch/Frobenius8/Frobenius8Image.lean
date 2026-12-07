/-
  Rv64mc.Proof.RingSwitch.Frobenius8.Frobenius8Image

  **`frobenius_8` of the faithful image meets `Frobenius8C`** (`total_image`), from the mask `0xaaaa…` at its
  address in `env.data`.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.RingSwitch.Frobenius8.Frobenius8
import Rv64mc.Gen.Link.Verifier.RingSwitch

namespace Rv64mc.Proof.RingSwitch.Frobenius8

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`frobenius_8` of the faithful image meets `Frobenius8C`**, for every `need`, from the mask `0xaaaa…` in
`env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat} :
    Shared.Frobenius8C env (liftProg Gen.fns) Gen.Idx.Verifier.RingSwitch.Frobenius8 need :=
  total Gen.Verifier.RingSwitch.Frobenius8.tmpl_eq Gen.Verifier.RingSwitch.Frobenius8.wf hd

end Rv64mc.Proof.RingSwitch.Frobenius8

/-- info: 'Rv64mc.Proof.RingSwitch.Frobenius8.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.RingSwitch.Frobenius8.total_image
