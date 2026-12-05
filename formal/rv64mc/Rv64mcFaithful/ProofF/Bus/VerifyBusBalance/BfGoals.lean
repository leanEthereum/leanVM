/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfGoals

  **Part B35 of `verify_bus_balance` as `TotalOfParts`' goal** (wave B2): its run with `clmul`'s contract taken from
  `Callees`.

  ## Main results

  * `goalB35`: `GoalB35`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfPad

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **Part B35** (labels 3156 to 3252): `Vx.b35` with `clmul`'s contract from `Callees`. -/
theorem goalB35 : GoalB35 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V hC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  have ⟨_, hCl, hn⟩ := hC.clmul
  Vx.b35 V hCl hn

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.goalB35' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms goalB35

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
