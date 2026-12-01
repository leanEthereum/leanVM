/-
  Rv64mc.Final.CompleteImage

  **Completeness at the image, with no hypothesis.** The completeness tracks prove every goal of
  `Model.TrackGoals` (`Model/Complete/A2` to `A5`, `B6`, `B7a`, `C7bClaims`, `C7bOpening`), so
  `rv64_completeVerdict_of_goals` (`Final/CompleteOfGoals.lean`) gives `CompleteVerdict image`.

  ## Main results

  * `Model.trackGoals`, `modelComplete`, `rv64_completeVerdict_image`
-/

import Rv64mc.Final.CompleteOfGoals
import Rv64mc.Model.Complete.A2
import Rv64mc.Model.Complete.A3
import Rv64mc.Model.Complete.A4
import Rv64mc.Model.Complete.A5
import Rv64mc.Model.Complete.B6
import Rv64mc.Model.Complete.B7a
import Rv64mc.Model.Complete.C7bClaims
import Rv64mc.Model.Complete.C7bOpening

namespace Rv64mc

/-- Every completeness track's goal, proved. -/
theorem Model.trackGoals : Model.TrackGoals where
  commit := Model.commit_goal
  busComp := Model.busComp_goal
  busReturns := Model.busReturns_goal
  tablePhaseComp := Model.tablePhaseComp_goal
  tableReturns := Model.tableReturns_goal
  tableClaimsSized := Model.tableClaimsSized_goal
  publicInputComp := Model.publicInputComp_goal
  publicReturns := Model.publicReturns_goal
  keccakPhaseComp := Model.keccakPhaseComp
  keccakReturns := Model.keccakReturns
  ringSwitchComp := Model.ringSwitchComp
  stackEq := Model.stackClaimCompEq
  stackOod := Model.stackClaimCompOod
  stackRing := Model.stackClaimCompRing
  stackedOpening := Model.stackedOpeningComp

/-- **The Rust verifier's Lean mirror accepts what the statement's verifier accepts**, on programs' bytecodes. -/
theorem modelComplete : ModelComplete :=
  modelComplete_of Model.trackGoals

/-- **Completeness, with no hypothesis**: on every input of fewer than `maxInputWords` words that decodes to a
    program's bytecode, a public input and a proof `verify` accepts, the loaded image halts with exit code `0`. -/
theorem rv64_completeVerdict_image : CompleteVerdict image :=
  rv64_completeVerdict_of_goals Model.trackGoals

end Rv64mc

/-- info: 'Rv64mc.Model.trackGoals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Model.trackGoals

/-- info: 'Rv64mc.modelComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.modelComplete

/-- info: 'Rv64mc.rv64_completeVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_completeVerdict_image
