/-
  Rv64mc.Table.BoolB1e5

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 5:

  * `cellLanesW`: `keccak_cell_lanes` (208, no abort already: `LayoutP8P5.keccakCellLanesF`) with its lanes and
    `NEXT` kept, from the returned array `Placed`.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.LayoutP8P5
import Rv64mc.Proof.Layout.KeccakCellLanesB

namespace Rv64mc.Table.BoolB1e5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `keccak_cell_lanes` returns `Model.keccakCellLanesRust odd` and keeps `NEXT`. -/
theorem cellLanesW (odd : Bool) :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes Needs.Verifier.Layout.KeccakCellLanes
      (KeccakCellLanesB.PreBP env odd) (fun r m r' m' => KeccakCellLanesW.PostF odd r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) KeccakCellLanesT.CellOut :=
  HoldsT.within (Pre := fun e => KeccakCellLanesB.PreBP e odd) (B := fun _ _ => 0)
    (KeccakCellLanesB.totalP (LayoutP8P5.keccakCellLanesF env) odd)
    (fun hE => KeccakCellLanesB.totalP (LayoutP8P5.keccakCellLanesF (env.lowerHeap hE)) odd)
    fun _ _ _ _ _ h _ => KeccakCellLanesB.preBP_lower h (by omega)

end Rv64mc.Table.BoolB1e5

/-- info: 'Rv64mc.Table.BoolB1e5.cellLanesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e5.cellLanesW
