/-
  Rv64mcFaithful.ProofF.Main.FitsBudget

  **`main`'s budget facts hold** (`BoolVerdict` side: this module imports the budget modules). Each field of
  `MainFits` is proved in its part's budget module from `Main/Budget`'s lemmas.

  ## Main results

  * `mainFits`
-/

import Rv64mcFaithful.ProofF.Main.Fits
import Rv64mcFaithful.ProofF.Main.P1Budget
import Rv64mcFaithful.ProofF.Main.P2Budget
import Rv64mcFaithful.ProofF.Main.P3Budget
import Rv64mcFaithful.ProofF.Main.P4Budget

namespace Rv64mc.ProofF.Main

/-- **`main`'s budget facts hold.** -/
theorem mainFits : MainFits :=
  ⟨newFits, streamFits, phasesFits, pathsFits, leafFits, sibsFits, walkFits⟩

/-- info: 'Rv64mc.ProofF.Main.mainFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mainFits

end Rv64mc.ProofF.Main
