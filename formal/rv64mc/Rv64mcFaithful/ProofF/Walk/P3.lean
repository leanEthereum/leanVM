/-
  Rv64mcFaithful.ProofF.Walk.P3

  **P3** (labels 215 to 300, 323 to 345): from `C2` to `C3`, the segments composed: the layout's move (`segLay`),
  `next_scalars(2)` and the root (`segN2`), `read_ood` (`segOod`), `verify_bus_balance` (`segVbb`), the bus
  result's move and the tables' fold (`segFold`); the `Err` exits to `E501`, `E498`, `E488`, `E477`.

  ## Main results

  * `g3`
-/

import Rv64mcFaithful.ProofF.Walk.P3Front
import Rv64mcFaithful.ProofF.Walk.P3Ns
import Rv64mcFaithful.ProofF.Walk.P3Ood
import Rv64mcFaithful.ProofF.Walk.P3Vbb
import Rv64mcFaithful.ProofF.Walk.P3Fold

namespace Rv64mc.ProofF.Walk

/-- **P3** (labels 215 to 300): from `C2` to `C3`, or an `Err` exit. -/
theorem g3 : G3 := by
  intro V L need hO hK3 hE1 hE2 hE3 hE4 v
  exact segLay hO (fun _ _ _ _ _ hS => segN2 hO (fun _ _ _ _ _ hS => segOod hO (fun _ _ _ _ _ hS =>
    segVbb hO (fun _ _ _ _ _ hS => segFold hO hK3 _ _ _ _ _ hS) hE4 _ _ _ _ _ hS) hE3 _ _ _ _ _ hS)
    hE2 _ _ _ _ _ hS) hE1 hE2 v

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.g3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.g3
