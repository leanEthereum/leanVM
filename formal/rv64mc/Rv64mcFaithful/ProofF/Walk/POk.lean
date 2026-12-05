/-
  Rv64mcFaithful.ProofF.Walk.POk

  **The `Ok` return** (labels 1197 to 1264, 522 to 536): `GOk`, the segments of `POkB` and `POkA` composed, from
  `COk` through the frees and drops of what is left and the epilogue to `Rets`'s `some` arm.

  ## Main results

  * `gOk`
-/

import Rv64mcFaithful.ProofF.Walk.POkA
import Rv64mcFaithful.ProofF.Walk.POkB

namespace Rv64mc.ProofF.Walk

/-- **`COk` to the return**: the segments composed. -/
theorem gOk : GOk := fun _ _ _ hO =>
  pok1197 hO (pok1209 hO (pok1221 hO (pok1224 hO (pok1236 hO (pok1249 hO (pok1252 hO (pok522 hO)))))))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gOk

end Rv64mc.ProofF.Walk
