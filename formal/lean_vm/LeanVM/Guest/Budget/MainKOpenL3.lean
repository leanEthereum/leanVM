/-
  LeanVM.Guest.Budget.MainKOpenL3

  `MainKHyp`'s `main_loop2` field at the deployed instance: `main_loop2`'s trees exact and `KOF` with its segment of
  the honest pushes.
-/

module

public import LeanVM.Guest.Budget.ClosedPEKL5
import LeanVM.Guest.B1.Main.XmssKO
import LeanVM.Guest.Count.Instances

/-!
# `main_loop2`'s field

`mainKOpen_l3`: `MainKHyp`'s `main_loop2` field, by `mainGoalsRKF_l3` at the deployed statics, `main_loop2` popping
the raw leanXMSS signatures' entries.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode)
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.B1.Main (hm iterK hLmain)
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`MainKHyp`'s `main_loop2` field**: `main_loop2` on the honest run, every node exact, its trees `KOF` with the raw
leanXMSS signatures' hints. -/
theorem mainKOpen_l3 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (hm B2C.fs 0 iv s w).nrx ≠ 0 →
    CompleteAtDTBR B2C.fs B2C.cert 23 fn_idx% «main_loop2» (hLmain B2C.fs 0 iv s w)
      ([1, gen ^ (hm B2C.fs 0 iv s w).nrx, gen ^ ((hm B2C.fs 0 iv s w).nlx + (hm B2C.fs 0 iv s w).nxd),
        (hm B2C.fs 0 iv s w).a117, (hm B2C.fs 0 iv s w).a77]) (B1.Returns []) (kPreds iv s w).P2
      ((hm B2C.fs 0 iv s w).nrx * iterK B2C.fs Count.wSK fn_idx% «main_loop2» + B2C.fs fn_idx% «main_loop2») :=
  fun _ _ _ hr hl _ => B1.Main.mainGoalsRKF_l3 hr hl Count.mainStatics.main fun _ => rfl

end
end LeanVM.Guest.Budget
