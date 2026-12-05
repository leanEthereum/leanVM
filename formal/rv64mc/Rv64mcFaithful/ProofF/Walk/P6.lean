/-
  Rv64mcFaithful.ProofF.Walk.P6

  **P6** (labels 586 to 638, 823 to 839): from `C5`, by cases on `table_sumcheck`'s result, its `Ok` to `C6` at
  table `0` (`seg6K`) or its `Err` to `E437` (`seg6E`).

  ## Main results

  * `g6`
-/

import Rv64mcFaithful.ProofF.Walk.P6Run
import Rv64mcFaithful.ProofF.Walk.P6Err

namespace Rv64mc.ProofF.Walk

/-- **P6.** -/
theorem g6 : G6 := by
  intro V L need hO hK hE v k lv r M hC
  rcases hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
    ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop (nConstraintsOf v.l))
    v.bus.point v.target).run v.tx with _ | ⟨evs, t5⟩
  · exact seg6E hO hE hC hts
  · exact seg6K hO hK hC hts

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.g6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g6

end Rv64mc.ProofF.Walk
