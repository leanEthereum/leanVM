/-
  Rv64mcFaithful.ProofF.Walk.P8C

  **P8's public claims' loop** (labels 756 to 810): from `C8` at claim `n`, the claim's point and value
  (`seg8cA`), the grow when the claims are full (`seg8cG`), the push and `next` (`seg8cB`), to `C8` at claim
  `n + 1` or `C8x` past the last.

  ## Main results

  * `gC8`
-/

import Rv64mcFaithful.ProofF.Walk.P8CA
import Rv64mcFaithful.ProofF.Walk.P8CB
import Rv64mcFaithful.ProofF.Walk.P8CG

namespace Rv64mc.ProofF.Walk

/-- **`GC8`**: `seg8cA`, then `seg8cB` with room, or `seg8cG` then `seg8cB` when full. -/
theorem gC8 : GC8 := fun _ _ _ hO _ _ hK hX _ _ _ _ _ _ hC =>
  seg8cA hO hC (fun _ _ _ _ h => seg8cB hO h hK hX)
    (fun _ _ _ _ h => seg8cG hO h fun _ _ _ _ h' => seg8cB hO h' hK hX)

/-- info: 'Rv64mc.ProofF.Walk.gC8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gC8

end Rv64mc.ProofF.Walk
