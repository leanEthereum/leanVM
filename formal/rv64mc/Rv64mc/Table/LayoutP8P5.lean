/-
  Rv64mc.Table.LayoutP8P5

  The layout leaves' functional contracts at the image (wave 8, track P5): each a total contract whose postcondition
  is the value `Model`'s mirror computes (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `keccakCellLanesF`, `keccakCellLanesW`
-/

import Rv64mc.Proof.Layout.KeccakCellLanesW
import Rv64mc.Gen.Needs
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutP8P5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `keccak_cell_lanes` (function 208) returns `Model.keccakCellLanesRust odd`. -/
theorem keccakCellLanesF : KeccakCellLanesW.CellLanesF env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes
    Needs.Verifier.Layout.KeccakCellLanes :=
  fun odd => HoldsT.mono_need (KeccakCellLanesW.total Verifier.Layout.KeccakCellLanes.tmpl_eq odd) (by decide)

/-- **Its windowed partial contract.** -/
theorem keccakCellLanesW : KeccakCellLanesW.specW env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes
    Needs.Verifier.Layout.KeccakCellLanes :=
  KeccakCellLanesW.ofT (keccakCellLanesF env)

end Rv64mc.Table.LayoutP8P5

/-- info: 'Rv64mc.Table.LayoutP8P5.keccakCellLanesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.keccakCellLanesF

/-- info: 'Rv64mc.Table.LayoutP8P5.keccakCellLanesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.keccakCellLanesW
