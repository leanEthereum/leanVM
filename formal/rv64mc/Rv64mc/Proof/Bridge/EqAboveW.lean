/-
  Rv64mc.Proof.Bridge.EqAboveW

  `Placement::eq_above`'s windowed partial contract (`HoldsW`, `Core/HoldsOfHoldsTStop.lean`), from its total
  contract (`EqAboveT.specT`), whose postcondition is the partial one (`Spec.Multilinear.EqAbove.Post`). The
  precondition is the total one's (`EqAboveT.PreT`: the point's elements, and the point none or owned by the caller,
  in a window and 8-byte aligned, in place of `EqAbove.Pre`'s `Live`, a heap object, so that callers
  passing stack slices are covered too); the postcondition is `EqAbove.Post` and the code map kept.

  ## Main definitions

  * `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Multilinear.EqAboveT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bridge.EqAboveW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear

/-- **The windowed partial contract of `Placement::eq_above`**, for every point: `EqAbove.Post` from
    `EqAboveT.PreT` and `Windows`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt : List E, HoldsW env p i need (EqAboveT.PreT env pt) (Spec.Multilinear.EqAbove.Post pt)

/-- `eq_above`'s total contract gives its windowed partial one. -/
theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EqAboveT.specT env p i need) :
    specW env p i need :=
  fun pt => (h pt).holds_abort_code

end Rv64mc.Proof.Bridge.EqAboveW

/-- info: 'Rv64mc.Proof.Bridge.EqAboveW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bridge.EqAboveW.ofT
