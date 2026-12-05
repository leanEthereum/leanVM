/-
  Rv64mcFaithful.ProofF.Main.Total

  **`main`'s contract from its parts** (`Rv64mc.GenF.Main`, `maps/main.md`): over any program holding `main`'s
  template, on the image's allocator, from the frozen callees' contracts (`Callees`), the two static words `main`
  loads and the budget facts the parts take (`MainFits`), `main` meets `MainC`. The entry's `HoldsTH` precondition
  gives `Ok` (`fx_of_pre`), and the heads chain from the verdict back to the entry: `k577`, `k414`, `k400`, the
  openings' head `k173`, `seg136`, `loop123`, `seg72`, `seg38`, `p1`.

  ## Main results

  * `total`: `MainC` from the callees and the budget facts
-/

import Rv64mcFaithful.ProofF.Main.Defs
import Rv64mcFaithful.ProofF.Main.P1
import Rv64mcFaithful.ProofF.Main.P2Loop
import Rv64mcFaithful.ProofF.Main.P3Head
import Rv64mcFaithful.ProofF.Main.P3Heads
import Rv64mcFaithful.ProofF.Main.Fits
import Rv64mcFaithful.ProofF.Main.P4
import Rv64mcFaithful.ProofF.Main.P5S
import Rv64mcFaithful.ProofF.Main.P5V

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.MainDecode
open Rv64mc.GenF.Main (Link tmpl)

/-- **`main` meets `MainC`**, over any program holding its template at `i`, with `GenF.Needs.Main` bytes of stack,
from its callees' contracts, the static words at `d_c8_d6dfd6bc` and `d_c8_b47f51f3` and the budget facts. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hn : GenF.Needs.Main ≤ need)
    (hd1 : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data)
    (hd2 : (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo, 0x0249249249249249#64) ∈ env.data)
    (hC : Callees env p L need) (hF : MainFits) :
    MainC env p i need := by
  intro he words hlen Q ret top rest regs m hpre hstop hk
  let V : Ent := ⟨env, p, i, Q, ret, top, rest, regs, m, words⟩
  have hO : Ok V L need := ⟨fx_of_pre hp hL hA hn V he hd1 hd2 rfl rfl hlen hpre, hC, hpre, hstop, hk⟩
  have h400 : K400 V := k400 hO hF.walk (k414 hO (k577 hO))
  have h136 : K136 V := seg136 hO hF.phases (k173 V hO hF.paths hF.leaf hF.sibs h400) h400
  exact p1 hO hF.new (seg38 hO (seg72 hO hF.stream (loop123 hO h136) h136))

/-- info: 'Rv64mc.ProofF.Main.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total

end Rv64mc.ProofF.Main
