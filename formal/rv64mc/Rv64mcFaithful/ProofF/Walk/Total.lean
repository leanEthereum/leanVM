/-
  Rv64mcFaithful.ProofF.Walk.Total

  **`verifier::walk` meets `WalkC`** over any program holding its template: `total_of_parts` (`Parts.lean`) applied to
  the parts' theorems (`g1` to `g11`, `gC6`, `gC7`, `gT`, `gC8`, `gOk` and the `Err` ladder's `gE522` to `gE1079`).
  The run's fixed facts `Fx` come from the entry's `HoldsTH` precondition (`fx_of_pre`), given the template, its link,
  the image's allocator, the two addresses of its static (`ALLOCATOR`, `ALLOCATOR_1`) and the stack need.

  ## Main results

  * `total`: `WalkC` over any program holding the template, given the callees
-/

import Rv64mcFaithful.ProofF.Walk.P1
import Rv64mcFaithful.ProofF.Walk.P2
import Rv64mcFaithful.ProofF.Walk.P3
import Rv64mcFaithful.ProofF.Walk.P4
import Rv64mcFaithful.ProofF.Walk.P5
import Rv64mcFaithful.ProofF.Walk.P6
import Rv64mcFaithful.ProofF.Walk.P7Six
import Rv64mcFaithful.ProofF.Walk.P7
import Rv64mcFaithful.ProofF.Walk.P8T
import Rv64mcFaithful.ProofF.Walk.P8C
import Rv64mcFaithful.ProofF.Walk.P9
import Rv64mcFaithful.ProofF.Walk.P10
import Rv64mcFaithful.ProofF.Walk.P11
import Rv64mcFaithful.ProofF.Walk.POk
import Rv64mcFaithful.ProofF.Walk.PE437
import Rv64mcFaithful.ProofF.Walk.PE477
import Rv64mcFaithful.ProofF.Walk.PE488
import Rv64mcFaithful.ProofF.Walk.PE498
import Rv64mcFaithful.ProofF.Walk.PE501
import Rv64mcFaithful.ProofF.Walk.PE522
import Rv64mcFaithful.ProofF.Walk.PL1053
import Rv64mcFaithful.ProofF.Walk.PL1068
import Rv64mcFaithful.ProofF.Walk.PL1079

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

/-- **`walk` is total** (`WalkC`) over any program holding its template, on the image's allocator, given the link's
two addresses of the allocator's static (`ALLOCATOR`, `ALLOCATOR_1`), a stack need at least the generated one and its
frozen callees (`Callees`). -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64) (hn : GenF.Needs.Verifier.Walk ≤ need)
    (hC : Callees env p L need) : WalkC env p i need :=
  total_of_parts env p i need L hC
    (fun V he hpi hi hsp h => by
      subst he
      exact fx_of_pre hp hL hA hA1 hn V hae hpi hi hsp h)
    g1 g2 g3 g4 g5 g6 gC6 gC7 gT gC8 g9 g10 g11 gOk gE1053 gE1068 gE1079 gE437 gE477 gE479 gE488 gE498 gE501
    gE511 gE522

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Walk.total
