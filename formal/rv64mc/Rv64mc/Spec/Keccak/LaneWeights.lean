/-
  Rv64mc.Spec.Keccak.LaneWeights

  The contract of `core::array::try_from_fn` as the image has it: `verify_layer`'s
  `std::array::from_fn(|lane| eq_lane[lane] + beta * (shifted(4) + beta * shifted(3)))`, the 25 lane weights of
  `Model.nextWeightsRust` (`laneWeights`; `nextWeightsRust_eq` splits the model's step 5 at it). The array's slot
  (`sret`, 400 bytes) in `a0`, `eq_lane` as a slice `(a1, a2)` (pointer, length), `beta`'s limbs in `a3`, `a4`. Where
  it returns, the slot holds the weights; it panics where a lane or a shifted lane is past the slice (none is at the
  image, whose `eq_lane` has 32 elements), so the contract asks nothing of the length. `eq_lane` is owned (below
  `NEXT` or in a caller's frame): the prologue and the loop write the callee's own frame before reading it.
-/

import Rv64mc.Core.Repr
import Rv64mc.Model.KeccakGkr

namespace Rv64mc.Spec.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The 25 lane weights: `eq_lane[lane] + beta * (eq_lane[along(64 lane, 4) / 64] + beta * eq_lane[along(64 lane, 3)
    / 64])`. -/
def laneWeights (eqLane : List E) (beta : E) : List E :=
  (List.range 25).map fun lane =>
    eqLane.getD lane 0 + beta * (eqLane.getD (Model.alongRust (64 * lane) 4 / 64) 0 +
      beta * eqLane.getD (Model.alongRust (64 * lane) 3 / 64) 0)

/-- **The model's step 5 at the lane weights.** -/
theorem nextWeightsRust_eq (eqZ eqLane : List E) (beta : E) :
    Model.nextWeightsRust eqZ eqLane beta =
      (List.range 1600).map fun j => (laneWeights eqLane beta).getD (j / 64) 0 * eqZ.getD (j % 64) 0 := rfl

end Rv64mc.Spec.Keccak.LaneWeights
