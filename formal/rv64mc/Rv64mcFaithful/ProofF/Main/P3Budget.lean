/-
  Rv64mcFaithful.ProofF.Main.P3Budget

  **`PhasesFits`, `PathsFits`, `LeafFits`, `SibsFits`** (`BoolVerdict` only: no safety part imports this module): at
  the phases' count, the stream's allocations and the outer vector are within `decodeP` (`Budget.phases_le` with no
  phase built); at a phase's paths, a leaf and a path's siblings, what decoding allocated through them
  (`Budget.paths_le`, `Budget.leaf_le`, `Budget.sibs_le`).

  ## Main results

  * `phasesFits`, `pathsFits`, `leafFits`, `sibsFits`
-/

import Rv64mcFaithful.ProofF.Main.P3Defs
import Rv64mcFaithful.ProofF.Main.Budget

namespace Rv64mc.ProofF.Main

/-- **The outer vector fits `main`'s peak.** -/
theorem phasesFits : PhasesFits := fun _ _ nph _ _ hT hb hd =>
  Budget.phases_le (acc := []) (nph := nph) (by simpa using hT) hb (by simp) hd

/-- info: 'Rv64mc.ProofF.Main.phasesFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phasesFits

/-- **A phase's paths' vector fits `main`'s peak.** -/
theorem pathsFits : PathsFits := fun _ _ _ _ _ _ _ hT hb hq hnph hnpa hd => Budget.paths_le hT hb hq hnph hnpa hd

/-- **A leaf fits `main`'s peak.** -/
theorem leafFits : LeafFits := fun _ _ _ _ _ _ _ _ _ hT hb hq hnph hnpa hd => Budget.leaf_le hT hb hq hnph hnpa hd

/-- **A path's siblings fit `main`'s peak.** -/
theorem sibsFits : SibsFits := fun _ _ _ _ _ _ _ _ _ _ _ hT hb hq hnph hnpa hn hd =>
  Budget.sibs_le hT hb hq hnph hnpa hn hd

/-- info: 'Rv64mc.ProofF.Main.pathsFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pathsFits

/-- info: 'Rv64mc.ProofF.Main.leafFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leafFits

/-- info: 'Rv64mc.ProofF.Main.sibsFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sibsFits

end Rv64mc.ProofF.Main
