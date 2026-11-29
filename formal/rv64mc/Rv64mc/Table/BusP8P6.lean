/-
  Rv64mc.Table.BusP8P6

  `verify_bus_balance`'s leaves at the image (`liftProg Gen.fns`): each functional total theorem at its index with
  the generated link, the stack `Gen.Needs` gives and its callees' total theorems, and the windowed partial contract
  from it by `ofT`. Left as hypotheses: the allocator's two facts (`NEXT`'s data reference and the heap's end),
  environment facts.

  ## Main results

  * `columnClaimF`, `columnClaimW`, `claimsFromF`, `claimsFromW`, `onStackW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Bus.ColumnClaimW
import Rv64mc.Proof.Bus.ClaimsFromW
import Rv64mc.Proof.Bus.OnStackW
import Rv64mc.Table.BusT7c
import Rv64mc.Table.Runtime
import Rv64mc.Table.MultilinearP8P6
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.BusP8P6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `verify_bus_balance::{closure#0}` (function 155) builds the column claim. -/
theorem columnClaimF :
    ColumnClaimW.FnT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure0
      Needs.Verifier.Bus.VerifyBusBalance.Closure0 :=
  ColumnClaimW.total env _ _ Verifier.Bus.VerifyBusBalance.Closure0.link
    Verifier.Bus.VerifyBusBalance.Closure0.tmpl_eq Verifier.Bus.VerifyBusBalance.Closure0.wf (by decide) (by decide)
    (by decide) (RuntimeT.alloc env hnext hend) (CopyUseT.memcpy env) (RuntimeT.handleError env)

/-- `verify_bus_balance::{closure#0}`'s windowed partial contract. -/
theorem columnClaimW :
    ColumnClaimW.specW env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure0
      Needs.Verifier.Bus.VerifyBusBalance.Closure0 :=
  ColumnClaimW.ofT (columnClaimF env hnext hend)

/-- `Vec<ColumnClaim>::from([ColumnClaim; 2])` (function 154) makes a vector of the array's claims. -/
theorem claimsFromF :
    ClaimsFromW.FnT env (liftProg fns) Idx.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From
      Needs.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From :=
  ClaimsFromW.total env _ _ Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.link
    Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.tmpl_eq Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.wf
    (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend) (CopyUseT.memcpy env)
    (RuntimeT.panicNounwindFmt env)

/-- `Vec<ColumnClaim>::from`'s windowed partial contract. -/
theorem claimsFromW :
    ClaimsFromW.specW env (liftProg fns) Idx.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From
      Needs.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From :=
  ClaimsFromW.ofT (claimsFromF env hnext hend)

/-- `ColumnClaim::on_stack` (function 130) writes `Model.onStackRust`'s answer, windowed, over `stack_point`'s
    windowed contract (`MultilinearP8P6.stackPointW`). -/
theorem onStackW :
    OnStackW.specW env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack :=
  OnStackW.ofT (BusT7c.onStack env hnext hend)
    (OnStackW.okW env _ _ _ Verifier.Bus.ColumnClaim.OnStack.tmpl_eq Verifier.Bus.ColumnClaim.OnStack.wf (by decide)
      (MultilinearP8P6.stackPointW env hnext hend) (Table.Runtime.panicBoundsCheck env))

end Rv64mc.Table.BusP8P6

/-- info: 'Rv64mc.Table.BusP8P6.columnClaimF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6.columnClaimF

/-- info: 'Rv64mc.Table.BusP8P6.columnClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6.columnClaimW

/-- info: 'Rv64mc.Table.BusP8P6.claimsFromF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6.claimsFromF

/-- info: 'Rv64mc.Table.BusP8P6.claimsFromW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6.claimsFromW

/-- info: 'Rv64mc.Table.BusP8P6.onStackW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6.onStackW
