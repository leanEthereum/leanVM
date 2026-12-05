/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsGoal

  **Part B26 as `total_of_parts`' goal** (wave B2): `b26c` instantiates `GoalB26`, its two static-data facts
  (`d_c96_2ea9ab91`'s words and its end below the stack limit) taken from `EnvData`.

  ## Main results

  * `goalB26`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartH

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **`GoalB26`** from `b26c`, with `EnvData`'s `d96` and `d96_nb`. -/
theorem goalB26 : GoalB26 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V hC hE
  exact b26c V hC hE hE.d96 hE.d96_nb

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.goalB26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goalB26

end Rv64mc.ProofF.Bus.VerifyBusBalance
