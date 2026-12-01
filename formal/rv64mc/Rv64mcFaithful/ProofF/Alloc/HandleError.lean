/-
  Rv64mcFaithful.ProofF.Alloc.HandleError

  **`alloc::raw_vec::handle_error` on `CapacityOverflow`** (`a0 = 0`, the only error `finish_grow` returns on the
  image, which halts itself where the allocator fails): it calls `capacity_overflow`, a `panic` ending the run with
  `a0 = 2` (`AbortsH`, a hypothesis). Every grow's overflow path ends here.

  ## Main definitions

  * `HandleErrH`

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge
import Rv64mc.GenF.Link.Alloc.RawVec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Alloc.HandleError

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.Alloc.Deallocate (AbortsH)
open Rv64mc.GenF.Alloc.RawVec.HandleError (Link tmpl)

/-- **`handle_error` on `CapacityOverflow`**: from `a0 = 0` it never returns and stops only with `a0 = 2`. -/
def HandleErrH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun regs _ => regs .x10 = 0) (fun _ _ _ _ => False) (fun _ _ _ => False)
    (fun _ _ r' _ => r' .x10 = 2)

set_option rv_sym.heap true in
/-- **`handle_error` on `CapacityOverflow` aborts**, from `capacity_overflow`'s `AbortsH`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : AbortsH env p L.capacityOverflow.idx need) : HandleErrH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hC]

open MachineChecked.RiscV.Lift in
/-- **`handle_error` of the faithful image on `CapacityOverflow` aborts**, from `capacity_overflow`'s `AbortsH`. -/
theorem total_image (env : EnvH) {need : Nat}
    (hC : AbortsH env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.CapacityOverflow need) :
    HandleErrH env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.HandleError need :=
  total GenF.Alloc.RawVec.HandleError.tmpl_eq GenF.Alloc.RawVec.HandleError.wf hC

end Rv64mc.ProofF.Alloc.HandleError

/-- info: 'Rv64mc.ProofF.Alloc.HandleError.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.HandleError.total_image
