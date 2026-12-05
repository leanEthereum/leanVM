/-
  Rv64mcFaithful.ProofF.Main.P2Budget

  **`StreamFits`** (`BoolVerdict` only: no safety part imports this module): at the stream's count, `Bytecode::new`'s
  share and the stream's buffer are within `decodeP` (`Budget.stream_le` with no scalar read).

  ## Main results

  * `streamFits`
-/

import Rv64mcFaithful.ProofF.Main.P2Defs
import Rv64mcFaithful.ProofF.Main.Budget

namespace Rv64mc.ProofF.Main

/-- **The stream's buffer fits `main`'s peak.** -/
theorem streamFits : StreamFits := fun _ _ _ k _ _ hT hb hd => by
  simpa using Budget.stream_le (k := k) hT hb hd

/-- info: 'Rv64mc.ProofF.Main.streamFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms streamFits

end Rv64mc.ProofF.Main
