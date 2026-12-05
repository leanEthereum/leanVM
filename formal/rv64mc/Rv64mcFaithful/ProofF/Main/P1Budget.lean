/-
  Rv64mcFaithful.ProofF.Main.P1Budget

  **`NewFits`** (`BoolVerdict` only: no safety part imports this module): on the image's allocator, `Room` for
  `Bytecode::new`'s peak on the fresh heap below `2^24` words (`Budget.room_newP`) and its drift within `newSpent`
  (`Budget.newD_le_newSpent`).

  ## Main results

  * `newFits`
-/

import Rv64mcFaithful.ProofF.Main.Parts
import Rv64mcFaithful.ProofF.Main.Budget

namespace Rv64mc.ProofF.Main

/-- **`Bytecode::new` fits the fresh heap and its share.** -/
theorem newFits : NewFits := fun ws hl =>
  ⟨Budget.room_newP Rv64mc.AllocEnv.image_guest hl, Budget.newD_le_newSpent ws⟩

/-- info: 'Rv64mc.ProofF.Main.newFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newFits

end Rv64mc.ProofF.Main
