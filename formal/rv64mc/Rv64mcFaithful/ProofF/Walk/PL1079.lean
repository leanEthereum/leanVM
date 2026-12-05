/-
  Rv64mcFaithful.ProofF.Walk.PL1079

  **`E1079`** (labels 1079 to 1137): the claims, the evaluations, `xi`'s powers and the bus result's rest dropped, the
  OOD point's capacity tested (1136), to `E479` or `E488`. The seven segments composed.

  ## Main results

  * `gE1079`
-/

import Rv64mcFaithful.ProofF.Walk.PL1079A
import Rv64mcFaithful.ProofF.Walk.PL1079B
import Rv64mcFaithful.ProofF.Walk.PL1079C

namespace Rv64mc.ProofF.Walk

/-- **`E1079` to `E479` and `E488`**: the seven segments composed. -/
theorem gE1079 : GE1079 := fun _ _ _ hO h479 h488 =>
  pl1079 hO (pl1082 hO (pl1085 hO (pl1096 hO (pl1107 hO (pl1118 hO (pl1121 hO (pl1132 hO h479 h488)))))))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE1079' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE1079

end Rv64mc.ProofF.Walk
