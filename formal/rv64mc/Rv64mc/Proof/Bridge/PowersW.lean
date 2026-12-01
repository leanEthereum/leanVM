/-
  Rv64mc.Proof.Bridge.PowersW

  `powers`'s windowed partial contract (`HoldsW`, `Core/HoldsOfHoldsTStop.lean`), from its total contract
  (`PowersT.SpecT`), whose postcondition already carries the partial one (`Spec.Field.Powers.Post`): the hybrid route's
  worked example of a function whose total proof needs no partial proof beside it. The precondition is the total
  one's (`PowersT.PreT`: `Powers.Pre`, and the result's slot in a window and 8-byte aligned); the postcondition is
  `Powers.Post` and the code map kept; the memory frame is `Powers.spec`'s (`SretOut`).

  ## Main definitions

  * `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Field.PowersT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bridge.PowersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Field

/-- **The windowed partial contract of `powers`**: `Powers.Post` from `PowersT.PreT` and `Windows`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PowersT.PreT env) (Spec.Field.Powers.Post env) (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `powers`'s total contract gives its windowed partial one. -/
theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PowersT.SpecT env p i need) :
    specW env p i need :=
  h.holds_abort_code.mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.1, h.2⟩) fun _ _ _ _ h => h

end Rv64mc.Proof.Bridge.PowersW

/-- info: 'Rv64mc.Proof.Bridge.PowersW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bridge.PowersW.ofT
