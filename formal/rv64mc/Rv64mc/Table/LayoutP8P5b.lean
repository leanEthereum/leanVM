/-
  Rv64mc.Table.LayoutP8P5b

  The layout's functional contracts at the image (wave 8, track P5, batch 2): each a total contract whose
  postcondition is the value `Model`'s mirror computes (`…F`), and the windowed partial contract it gives (`…W`).

  `qkeccak_slot` and `is_output_lane` need no new proof: their total contracts (`LayoutLeafT`) already carry the
  class-A partial postcondition (`QkeccakSlot.Post`, `IsOutputLane.Post`), so `HoldsT.of_holds` with the partial
  contracts would add nothing.

  ## Main results

  * `qkeccakSlotF`, `qkeccakSlotW`, `isOutputLaneF`, `isOutputLaneW`
-/

import Rv64mc.Table.LayoutLeafT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Table.LayoutP8P5b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `qkeccak_slot` (function 184) returns `Model.qkeccakSlotRust column`, total. -/
theorem qkeccakSlotF :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.QkeccakSlot Needs.Verifier.Layout.QkeccakSlot (fun _ _ => True)
      Spec.Layout.QkeccakSlot.Post :=
  LayoutLeafT.qkeccakSlot env

/-- **Its windowed partial contract.** -/
theorem qkeccakSlotW :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.QkeccakSlot Needs.Verifier.Layout.QkeccakSlot (fun _ _ => True)
      Spec.Layout.QkeccakSlot.Post :=
  (qkeccakSlotF env).holds_stop_code fun _ _ _ _ _ h => h.elim

/-- `is_output_lane` (function 185) returns `Model.isOutputLaneRust column`, total. -/
theorem isOutputLaneF :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.IsOutputLane Needs.Verifier.Layout.IsOutputLane (fun _ _ => True)
      Spec.Layout.IsOutputLane.Post :=
  LayoutLeafT.isOutputLane env

/-- **Its windowed partial contract.** -/
theorem isOutputLaneW :
    HoldsW env (liftProg fns) Idx.Verifier.Layout.IsOutputLane Needs.Verifier.Layout.IsOutputLane (fun _ _ => True)
      Spec.Layout.IsOutputLane.Post :=
  (isOutputLaneF env).holds_stop_code fun _ _ _ _ _ h => h.elim

end Rv64mc.Table.LayoutP8P5b

/-- info: 'Rv64mc.Table.LayoutP8P5b.qkeccakSlotF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.qkeccakSlotF

/-- info: 'Rv64mc.Table.LayoutP8P5b.qkeccakSlotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.qkeccakSlotW

/-- info: 'Rv64mc.Table.LayoutP8P5b.isOutputLaneF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.isOutputLaneF

/-- info: 'Rv64mc.Table.LayoutP8P5b.isOutputLaneW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5b.isOutputLaneW
