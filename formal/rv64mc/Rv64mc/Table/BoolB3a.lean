/-
  Rv64mc.Table.BoolB3a

  `MainSpecB`'s second contracts of wave 8's track B3a at the image, batch 1, `main`'s input reader:

  * `inputWordB`, `inputWordW`: `Input::word` (4) with no abort on a nonempty slice, and with `NEXT` kept (budget
    `0`) and `WordPost`.
  * `inputDigestB`, `inputDigestW`: `Input::digest` (5) with no abort with four words left, and with `NEXT` kept
    (budget `0`), `ReaderB` and its partial postcondition `InputDigestPostS`.
  * `inputDigestBS`: `Input::digest` from `InputDigestBSpecT`'s precondition, ending the run only with fewer than four
    words left (`DigestStop`), else as `inputDigestW`: the contract `main`'s no-abort proof calls it by.

  No hypothesis is left.

  ## Main results

  * the theorems above
-/

import Rv64mc.Proof.Runtime.InputDigestB
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.RuntimeP8P2c
import Rv64mc.Table.RuntimeT7i
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Table.BoolB3a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

/-- `Input::word` (4) does not abort on a nonempty slice. -/
theorem inputWordB :
    InputWordB.InputWordSpecB env (liftProg fns) Idx.VerifierRv64.Input.Word Needs.VerifierRv64.Input.Word :=
  InputWordB.noAbort (RuntimeT.inputWord env)

/-- `Input::word` (4) keeps `NEXT`. -/
theorem inputWordW :
    HoldsT env (liftProg fns) Idx.VerifierRv64.Input.Word Needs.VerifierRv64.Input.Word (InputWordB.WordPreB env)
      (fun regs m r' m' => Spec.Runtime.WordPost regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Runtime.WordOut :=
  InputWordB.keepsNext (inputWordB env) (RuntimeP8P2c.inputWordN env)

/-- `Input::digest` (5) does not abort with four words left. -/
theorem inputDigestB :
    InputDigestB.InputDigestSpecB env (liftProg fns) Idx.VerifierRv64.Input.Digest
      Needs.VerifierRv64.Input.Digest :=
  InputDigestB.noAbort VerifierRv64.Input.Digest.link _ _ VerifierRv64.Input.Digest.tmpl_eq
    VerifierRv64.Input.Digest.wf (by decide) (inputWordB env)

/-- `Input::digest` (5) keeps `NEXT`, with `ReaderB` and its partial postcondition. -/
theorem inputDigestW :
    HoldsT env (liftProg fns) Idx.VerifierRv64.Input.Digest Needs.VerifierRv64.Input.Digest
      (InputDigestB.DigestPreB env) (InputDigestB.PostW env) Spec.Runtime.DigestOut :=
  InputDigestB.keepsNext (inputDigestB env) (RuntimeP8P2c.inputDigestS env)

/-- `Input::digest` (5) ends the run only with fewer than four words left, else as `inputDigestW`. -/
theorem inputDigestBS :
    HoldsT env (liftProg fns) Idx.VerifierRv64.Input.Digest Needs.VerifierRv64.Input.Digest
      (fun regs m => InputDigestT.DigestPreT env regs m ∧ InputDigestT.ReaderB env (regs .x11) m)
      (InputDigestB.PostW env) Spec.Runtime.DigestOut InputDigestB.DigestStop :=
  InputDigestB.shortStop (RuntimeT7i.inputDigestB env) (inputDigestB env) (RuntimeP8P2c.inputDigestS env)

end Rv64mc.Table.BoolB3a

/-- info: 'Rv64mc.Table.BoolB3a.inputWordB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3a.inputWordB

/-- info: 'Rv64mc.Table.BoolB3a.inputWordW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3a.inputWordW

/-- info: 'Rv64mc.Table.BoolB3a.inputDigestB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3a.inputDigestB

/-- info: 'Rv64mc.Table.BoolB3a.inputDigestW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3a.inputDigestW

/-- info: 'Rv64mc.Table.BoolB3a.inputDigestBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3a.inputDigestBS
