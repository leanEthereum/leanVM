/-
  Rv64mc.Final.CompleteOfGoals

  **Completeness from the completeness tracks' goals.** `ModelComplete` (`Final/Complete.lean`) is track D's
  `Model.AssemblyGoal` applied to the tracks' goals (`Model.TrackGoals`, `Model/Complete/Goals.lean`), so
  `CompleteVerdict image` follows from them by `rv64_completeVerdict_of`.

  ## Main results

  * `modelComplete_of`, `rv64_completeVerdict_of_goals`
-/

import Rv64mc.Final.Complete
import Rv64mc.Model.Complete.D8

namespace Rv64mc

/-- **The Model is complete on programs' bytecodes** if the completeness tracks' goals hold. -/
theorem modelComplete_of (hT : Model.TrackGoals) : ModelComplete :=
  Model.assembly hT

/-- **Completeness on programs' bytecodes** if the completeness tracks' goals hold: on every input of fewer than
    `maxInputWords` words that decodes to a program's bytecode, a public input and a proof `verify` accepts, the
    loaded image halts with exit code `0`. -/
theorem rv64_completeVerdict_of_goals (hT : Model.TrackGoals) : CompleteVerdict image :=
  rv64_completeVerdict_of (modelComplete_of hT)

end Rv64mc

/-- info: 'Rv64mc.modelComplete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.modelComplete_of

/-- info: 'Rv64mc.rv64_completeVerdict_of_goals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_completeVerdict_of_goals
