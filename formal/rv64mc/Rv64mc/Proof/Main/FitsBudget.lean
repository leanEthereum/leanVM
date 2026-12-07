/-
  Rv64mc.Proof.Main.FitsBudget

  **`main`'s budget facts hold** (`BoolVerdict` side: this module imports the budget modules). Each field of
  `MainFits` is proved in its part's budget module from `Main/Budget`'s lemmas.

  ## Main results

  * `mainFits`
-/

import Rv64mc.Proof.Main.Fits
import Rv64mc.Proof.Main.P1Budget
import Rv64mc.Proof.Main.P2Budget
import Rv64mc.Proof.Main.P3Budget
import Rv64mc.Proof.Main.P4Budget

namespace Rv64mc.Proof.Main

/-- **`main`'s budget facts hold.** -/
theorem mainFits : MainFits :=
  ⟨newFits, streamFits, phasesFits, pathsFits, leafFits, sibsFits, walkFits⟩

/-- info: 'Rv64mc.Proof.Main.mainFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mainFits

end Rv64mc.Proof.Main
