/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkGoals2

  **Part B37's second run as `total_of_parts`' goal** (wave B2): `Vx.b37_sum`, `Vx.b37_push`, `Vx.b37_fsh`,
  `Vx.b37_frc` and `Vx.b37_exit` composed instantiate `GoalB37b`.

  ## Main results

  * `goalB37b`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideGrow
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **`GoalB37b`** from the selectors' sum, the push, the two frees and the exit; the callees `E::sum`, the totals'
`grow_one` and `deallocate`. -/
theorem goalB37b : GoalB37b := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hk1 hk2
  obtain ⟨nS, hS, hnS⟩ := C.sumChain
  obtain ⟨nG, hG, hnG⟩ := C.growTotals
  obtain ⟨nD, hD, hnD⟩ := C.dealloc
  exact Blk.Vx.b37_sum V hS hnS h fun _ _ _ T hx =>
    Blk.Vx.b37_push V hG hnG T hx fun _ _ _ _ _ hsp T2 hx13 =>
      Blk.Vx.b37_fsh V hD hnD T2 hx13 fun _ _ _ T3 =>
        Blk.Vx.b37_frc V hD hnD T3 fun _ _ _ T4 => Blk.Vx.b37_exit V T4 hsp hk1 hk2

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.goalB37b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goalB37b

end Rv64mc.ProofF.Bus.VerifyBusBalance
