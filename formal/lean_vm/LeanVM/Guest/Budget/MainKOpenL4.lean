/-
  LeanVM.Guest.Budget.MainKOpenL4

  `MainKHyp`'s `main_loop3` field at the deployed instance: `main_loop3`'s trees exact and `KOF` with its segment of
  the honest pushes.
-/

module

public import LeanVM.Guest.Budget.ClosedPEK
import LeanVM.Guest.B1.Main.SphKOF
import LeanVM.Guest.Count.Instances

/-!
# `main_loop3`'s field

`mainKOpen_l4`: `MainKHyp`'s `main_loop3` field, by `mainGoalsRKF_l4` at the deployed statics, `main_loop3` popping
the raw leanSPHINCS signatures' entries.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.B1.Main (hm iterK hLmain)
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`MainKHyp`'s `main_loop3` field**: `main_loop3` on the honest run, every node exact, its trees `KOF` with the raw leanSPHINCS
signatures' hints. -/
theorem mainKOpen_l4 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (hm B2C.fs 0 iv s w).nrs ≠ 0 →
    CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop3» (hLmain B2C.fs 0 iv s w)
      [1, gen ^ (hm B2C.fs 0 iv s w).nrs, gen ^ ((hm B2C.fs 0 iv s w).nls + (hm B2C.fs 0 iv s w).nsd),
        (hm B2C.fs 0 iv s w).a117 * gen ^ ((hm B2C.fs 0 iv s w).nlx + (hm B2C.fs 0 iv s w).nxd),
        gen ^ (hm B2C.fs 0 iv s w).nrx, (hm B2C.fs 0 iv s w).a80, (hm B2C.fs 0 iv s w).a119] (B1.Returns [])
      (kPreds iv s w).P3
      ((hm B2C.fs 0 iv s w).nrs * iterK B2C.fs Count.wSK fn_idx% «main_loop3» + B2C.fs fn_idx% «main_loop3») :=
  fun _ _ _ hr hl _ => B1.Main.mainGoalsRKF_l4 hr hl Count.mainStatics.main fun _ => rfl

end
end LeanVM.Guest.Budget
