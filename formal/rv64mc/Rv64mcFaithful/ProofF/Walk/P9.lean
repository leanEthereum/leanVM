/-
  Rv64mcFaithful.ProofF.Walk.P9

  **P9** (labels 840 to 907, 1003 to 1009, 1265 to 1270): from `C8x`, the Keccak row's checks and `verify_keccak`
  (`segA9`), then by cases on its Model run: `none` forwards the callee's `Err` to `E1068` (`seg9E`); `some` reads the
  openings (`seg9OkA`), pushes the output claim when there is one (`seg9P`, after the grow `seg9G` when the claims
  are full), and calls `ring_switch` (`seg9R`), to `C9`.

  ## Main results

  * `g9`
-/

import Rv64mcFaithful.ProofF.Walk.P9A
import Rv64mcFaithful.ProofF.Walk.P9E
import Rv64mcFaithful.ProofF.Walk.P9OkA
import Rv64mcFaithful.ProofF.Walk.P9OkG
import Rv64mcFaithful.ProofF.Walk.P9OkP
import Rv64mcFaithful.ProofF.Walk.P9Ring

namespace Rv64mc.ProofF.Walk

/-- **`G9`**: `segA9`, then `seg9E` on `verify_keccak`'s `none`; on its `some`, `seg9OkA`, the push (`seg9P`, after
`seg9G` when the claims are full) or none, and `seg9R`. -/
theorem g9 : G9 := fun _ _ _ hO hK hE _ _ _ _ _ hC =>
  segA9 hO (fun v _ pv _ _ _ hS => by
    rcases hk : (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 with _ | ⟨o, t⟩
    · exact seg9E hO hE hS hk
    · exact seg9OkA hO hS hk (fun _ _ _ _ _ _ _ _ h => seg9P hO h fun _ _ _ h' => seg9R hO (hK _) h')
        (fun _ _ _ _ _ _ _ _ h => seg9G hO h fun _ _ _ _ h' => seg9P hO h' fun _ _ _ h'' => seg9R hO (hK _) h'')
        (fun _ _ _ _ _ h => seg9R hO (hK _) h)) hC

/-- info: 'Rv64mc.ProofF.Walk.g9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g9

end Rv64mc.ProofF.Walk
