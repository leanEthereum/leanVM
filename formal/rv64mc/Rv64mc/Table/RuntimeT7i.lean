/-
  Rv64mc.Table.RuntimeT7i

  `Input::digest`'s total contract with `ReaderB` at the image (`liftProg Gen.fns`): `InputDigestT.totalB` at its
  index, with the generated link, the stack `Gen.Needs` gives (a bound over `Input::word`'s by `decide`), and
  `Input::word`'s total theorem (`RuntimeT.inputWord`). No hypothesis is left.

  ## Main results

  * `inputDigestB`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.InputDigestBT
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Table.RuntimeT7i

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

/-- `Input::digest` (5), with `ReaderB`. -/
theorem inputDigestB :
    InputDigestT.InputDigestBSpecT env (liftProg fns) Idx.VerifierRv64.Input.Digest Needs.VerifierRv64.Input.Digest :=
  InputDigestT.totalB VerifierRv64.Input.Digest.link _ _ VerifierRv64.Input.Digest.tmpl_eq
    VerifierRv64.Input.Digest.wf (by decide) (RuntimeT.inputWord env)

end Rv64mc.Table.RuntimeT7i

/-- info: 'Rv64mc.Table.RuntimeT7i.inputDigestB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeT7i.inputDigestB
