/-
  Rv64mcFaithful.ProofF.Walk.P8T

  **P8's head** (labels 709 to 755 and 811 to 822): `CT` to `C8` at claim 0, or to `E1079` on `committed(0)`'s
  `None`, or the panic at label 1334.

  ## Main results

  * `gT`
-/

import Rv64mcFaithful.ProofF.Walk.P8TAr
import Rv64mcFaithful.ProofF.Walk.P8TB
import Rv64mcFaithful.ProofF.Walk.P8TE

namespace Rv64mc.ProofF.Walk

/-- **`GT`**: `seg8Ar`, then `seg8B` to `C8` or `seg8E` to `E1079`. -/
theorem gT : GT := fun _ _ _ hO hK hE _ _ _ _ _ hC =>
  seg8Ar hO (fun _ _ _ _ _ h => seg8B hO hK h)
    (fun _ _ _ _ _ h => seg8E hO hE ⟨h.fix, h.model, h.none, h.claims, h.slotReg, h.heap⟩ h.allocReg) hC

/-- info: 'Rv64mc.ProofF.Walk.gT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gT

end Rv64mc.ProofF.Walk
