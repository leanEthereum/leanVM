/-
  Rv64mc.Spec.Keccak.NextWeights

  `verify_layer`'s `(s..e).map(|i| lane_weights[i / 64] * eq_z[i % 64])` (`products`). At the image (`s = 0`,
  `e = 1600`, the array `LaneWeights.laneWeights`) the products are `Model.nextWeightsRust` (`products_eq`).
-/

import Rv64mc.Spec.Keccak.LaneWeights

namespace Rv64mc.Spec.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The products over `[s, e)`. -/
def products (ws zs : List E) (s e : Nat) : List E :=
  (List.range' s (e - s)).map fun i => ws.getD (i / 64) 0 * zs.getD (i % 64) 0

/-- **At the image's range they are the model's next weights.** -/
theorem products_eq (eqZ eqLane : List E) (beta : E) :
    products (LaneWeights.laneWeights eqLane beta) eqZ 0 1600 = Model.nextWeightsRust eqZ eqLane beta := by
  rw [LaneWeights.nextWeightsRust_eq, products, Nat.sub_zero, ← List.range_eq_range']

end Rv64mc.Spec.Keccak.NextWeights
