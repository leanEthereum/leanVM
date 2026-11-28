/-
  Rv64mc.Table.RuntimeP8P2c

  Track P2c's partial contracts of the guest's input reader at the image: `Input::word` (function 4) keeping `NEXT`
  (`Spec.Runtime.InputWordSpecN`, `Proof.Runtime.InputWordN.ok`), and `Input::digest` (function 5) against its
  corrected contract `Spec.Runtime.InputDigestSpecS` (`Proof.Runtime.InputDigestP.ok`) over it.

  ## Main results

  * `inputWordN`, `inputDigestS`
-/

import Rv64mc.Proof.Runtime.InputWordN
import Rv64mc.Proof.Runtime.InputDigestP
import Rv64mc.Table.Runtime
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Table.RuntimeP8P2c

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env)

/-- **`Input::word` at the image** (function 4), keeping `NEXT`. -/
theorem inputWordN :
    Spec.Runtime.InputWordSpecN env (liftProg fns) Idx.VerifierRv64.Input.Word Needs.VerifierRv64.Input.Word :=
  Proof.Runtime.InputWordN.ok VerifierRv64.Input.Word.link VerifierRv64.Input.Word.tmpl_eq VerifierRv64.Input.Word.wf
    (Table.Runtime.halt env)

/-- **`Input::digest` at the image** (function 5), against its corrected contract. -/
theorem inputDigestS :
    Spec.Runtime.InputDigestSpecS env (liftProg fns) Idx.VerifierRv64.Input.Digest Needs.VerifierRv64.Input.Digest :=
  Proof.Runtime.InputDigestP.ok VerifierRv64.Input.Digest.tmpl_eq VerifierRv64.Input.Digest.wf (inputWordN env)

end Rv64mc.Table.RuntimeP8P2c

/-- info: 'Rv64mc.Table.RuntimeP8P2c.inputWordN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P2c.inputWordN

/-- info: 'Rv64mc.Table.RuntimeP8P2c.inputDigestS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P2c.inputDigestS
