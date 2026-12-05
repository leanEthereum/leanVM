/-
  Rv64mcFaithful.ProofF.Walk.P7

  **P7** (labels 632 to 708): the values' head from `C7` at value `j`: the claim's store (`seg662`), then the next
  value's clone (`seg674`) to `C7` at `j + 1`, or the next table (`seg632`).

  ## Main results

  * `gC7`
-/

import Rv64mcFaithful.ProofF.Walk.P7Clone

namespace Rv64mc.ProofF.Walk

/-- **P7, the values' head.** -/
theorem gC7 : GC7 := by
  intro V L need hO v t j h7 h6 hT k bN lv r M hC
  exact seg662 hO hC (fun hj _ _ hS => seg674 hO hS (fun bN' lv' r' M' hC' => h7 hj _ bN' lv' r' M' hC'))
    (fun hj _ _ hS => seg632 hO hS (h6 hj) (hT hj))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gC7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gC7

end Rv64mc.ProofF.Walk
