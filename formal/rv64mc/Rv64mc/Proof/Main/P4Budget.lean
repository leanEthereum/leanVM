/-
  Rv64mc.Proof.Main.P4Budget

  **`WalkFits`** (`BoolVerdict` only: no safety part imports this module): on a decodable input whose bytecode
  `Bytecode::new` prepares, what decoding allocated plus `verifyBound` is `decodeP` (`Budget.decodeP_done`).

  ## Main results

  * `walkFits`
-/

import Rv64mc.Proof.Main.Parts
import Rv64mc.Proof.Main.Budget

namespace Rv64mc.Proof.Main

/-- **`walk`'s allowance fits `main`'s peak.** -/
theorem walkFits : WalkFits := fun _ _ _ _ hd hb => (Budget.decodeP_done hd hb).le

/-- info: 'Rv64mc.Proof.Main.walkFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkFits

end Rv64mc.Proof.Main
