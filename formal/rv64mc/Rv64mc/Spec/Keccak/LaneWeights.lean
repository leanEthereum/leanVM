/-
  Rv64mc.Spec.Keccak.LaneWeights

  `verify_layer`'s `std::array::from_fn(|lane| eq_lane[lane] + beta * (shifted(4) + beta * shifted(3)))`, the 25 lane
  weights of `Model.nextWeightsRust` (`laneWeights`), and the model's step 5 split at it (`nextWeightsRust_eq`).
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
