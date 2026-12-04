/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScTag

  **`sumcheck`'s result tested** (labels 93 to 97): its tag word (the frame's `0x198`) the `Err` niche `-1`, to the
  `Err` exit (label 124) with the error's words in `a0`, `s1`, `a1`.

  ## Main results

  * `sc_tag`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScErr

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 40000 in -- one short executor stretch, two arms
/-- **Labels 93 to 97**, the tag `-1`: to label 124 with `a0 = -1` and the error's words `s1`, `a1` (the frame's
`0x1a0`, `0x1a8`). -/
theorem sc_tag (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (htag : M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x10 = 18446744073709551615#64 →
      r' .x9 = M.getMem (top + 18446744073709551456#64) → r' .x11 = M.getMem (top + 18446744073709551464#64) →
      r' .x18 = r .x18 → r' .x26 = r .x26 → At p i Q ret top rest 248 r' M) :
    At p i Q ret top rest 186 r M := by
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [248, 196]
  · exact hk _ rfl rfl rfl rfl rfl rfl
  · exact absurd htag hc

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.sc_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sc_tag

end Rv64mc.ProofF.Bus.TableSumcheck
