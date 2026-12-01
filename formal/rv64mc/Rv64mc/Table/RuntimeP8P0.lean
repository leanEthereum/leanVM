/-
  Rv64mc.Table.RuntimeP8P0

  The hybrid route's conjunction bridge at the image, checked on a function with a partial functional contract and a
  total contract of safety alone: `Input::word`'s total contract weakened to safety (`HoldsTOfHoldsUse.inputWord_safe`,
  postcondition and memory frame `True`, stopping with `a0 = 2` on an empty reader) and its partial contract
  (`Table.Runtime.inputWord`) give its windowed partial contract with the partial one's postcondition `WordPost` and
  memory frame `WordOut` (`HoldsT.holds_and_out`).

  ## Main results

  * `inputWordW`
-/

import Rv64mc.Final.HoldsTOfHoldsUse
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Table.RuntimeP8P0

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.InputWordT

/-- **`Input::word`'s windowed partial contract at the image**, from its safety and its partial contract. -/
theorem inputWordW (env : Env) :
    HoldsW env (liftProg fns) Idx.VerifierRv64.Input.Word Needs.VerifierRv64.Input.Word
      (fun regs m => WordPreT env regs m ∧ WordPre env regs m) (fun regs m r' m' => True ∧ WordPost regs m r' m')
      WordOut :=
  (Final.HoldsTOfHoldsUse.inputWord_safe env).holds_and_out (Table.Runtime.inputWord env)
    fun _ _ _ _ _ (h : _ ∧ _) => by rw [h.1]; decide

end Rv64mc.Table.RuntimeP8P0

/-- info: 'Rv64mc.Table.RuntimeP8P0.inputWordW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P0.inputWordW
