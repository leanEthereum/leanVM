/-
  Rv64mc.Proof.Alloc.HandleError

  **`alloc::raw_vec::handle_error` on `CapacityOverflow`** (`a0 = 0`, the only error `finish_grow` returns on the
  image, which halts itself where the allocator fails): it calls `capacity_overflow`, a `panic` ending the run with
  `a0 = 2` (`AbortsH`, a hypothesis). Every grow's overflow path ends here.

  ## Main definitions

  * `HandleErrH`

  ## Main results

  * `total`, `total_image`
-/

import Rv64mc.Proof.Alloc.Deallocate.Merge
import Rv64mc.Gen.Link.Alloc.RawVec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.Proof.Alloc.HandleError

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Gen.Alloc.RawVec.HandleError (Link tmpl)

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
    (hC : AbortsH env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.CapacityOverflow need) :
    HandleErrH env (liftProg Gen.fns) Gen.Idx.Alloc.RawVec.HandleError need :=
  total Gen.Alloc.RawVec.HandleError.tmpl_eq Gen.Alloc.RawVec.HandleError.wf hC

end Rv64mc.Proof.Alloc.HandleError

/-- info: 'Rv64mc.Proof.Alloc.HandleError.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Alloc.HandleError.total_image
