/-
  Rv64mc.Proof.Bus.VerifyBusBalance.BlkGoals

  **Part B37's first run as `total_of_parts`' goal** (wave B2): `Vx.b37a` instantiates `GoalB37a`.

  ## Main results

  * `goalB37a`
-/

import Rv64mc.Proof.Bus.VerifyBusBalance.SideAcc
import Rv64mc.Proof.Bus.VerifyBusBalance.TotalOfParts

namespace Rv64mc.Proof.Bus.VerifyBusBalance

/-- **`GoalB37a`** from `Vx.b37a`: the callees and the static data unused. -/
theorem goalB37a : GoalB37a := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Blk.Vx.b37a V

/-- info: 'Rv64mc.Proof.Bus.VerifyBusBalance.goalB37a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goalB37a

end Rv64mc.Proof.Bus.VerifyBusBalance
