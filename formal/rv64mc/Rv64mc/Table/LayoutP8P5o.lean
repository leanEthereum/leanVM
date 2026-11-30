/-
  Rv64mc.Table.LayoutP8P5o

  `GenericShunt::next` over `build_layout`'s placements (function 183) at the image (`liftProg Gen.fns`),
  functionally: its total theorem whose postcondition is `Model.placementRust` of the offsets (`PlacementNextF`), at
  its index with the generated link, the stack `Gen.Needs` gives and its callees' theorems (`qkeccak_slot` and
  `is_output_lane`, whose total contracts are already functional, and `panic_bounds_check`), and the windowed partial
  contract from it by `ofF`. No hypothesis beyond the environment.

  ## Main results

  * `placementNextF`, `placementNextW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.LayoutLeafT
import Rv64mc.Proof.Layout.PlacementNextF
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.LayoutP8P5o

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `GenericShunt::next` over `build_layout`'s placements (function 183) computes `Model.placementRust`, total. -/
theorem placementNextF :
    PlacementNextF.SpecF env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next :=
  PlacementNextF.totalF env _ _ Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.link
    Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.tmpl_eq
    Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next.wf (by decide) (by decide) (by decide)
    (Table.LayoutLeafT.qkeccakSlot env) (Table.LayoutLeafT.isOutputLane env) (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem placementNextW :
    PlacementNextF.specW env (liftProg fns) Idx.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next
      Needs.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next :=
  PlacementNextF.ofF (placementNextF env)

end Rv64mc.Table.LayoutP8P5o

/-- info: 'Rv64mc.Table.LayoutP8P5o.placementNextF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5o.placementNextF

/-- info: 'Rv64mc.Table.LayoutP8P5o.placementNextW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5o.placementNextW
