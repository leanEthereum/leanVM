/-
  Rv64mcFaithful.ProofF.Walk.P5

  **P5** (labels 432 to 585): from `C4`, the grind's verdict, `sample`, `xi`'s powers (`seg5S`), the length check
  and `dot` (`seg5D`), `table_sumcheck`'s arguments (`seg5T1`) and the call (`seg5T2`), to `C5`. No `Err` path is
  live: the grind's bits are `0` and the powers number `n_constraints + 3`.

  ## Main results

  * `g5`
-/

import Rv64mcFaithful.ProofF.Walk.P5C

namespace Rv64mc.ProofF.Walk

/-- **P5.** -/
theorem g5 : G5 := by
  intro V L need hO hK _ v k lv r M hC
  refine seg5S hO (fun v k lv r M hS => seg5D hO (fun v k lv r M hS => ?_) v k lv r M hS) v k lv r M hC
  exact seg5T1 hO v k lv r M (fun r M hS => seg5T2 hO v k lv r M (fun k lv r M hC => hK v k lv r M hC) hS) hS

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.g5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g5

end Rv64mc.ProofF.Walk
