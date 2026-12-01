/-
  Rv64mc.Table.BoolB2c

  Wave 8's track B2c (the bus), first batch, at the image (`liftProg Gen.fns`), over `NEXT`'s data reference
  (`hnext`) and, where `E` is multiplied, the carry-less multiplication table (`hd`), each with its heap use
  (`HoldsT.within`, `...W`):

  * `columnClaimB`: `verify_bus_balance::{closure#0}` with no abort (`ColumnClaimB.ClaimSpecB`);
  * `onStackB`: `ColumnClaim::on_stack` with no abort (`OnStackB.specB`), over `BoolB1b3.stackPointB`;
  * `frameworkB`: `verify_bus_balance::{closure#2}` with no abort (`FrameworkB.specB`), over `BoolB1b.dotSafeB`.

  ## Main results

  * `columnClaimB`, `columnClaimW`, `onStackB`, `onStackW`, `frameworkB`, `frameworkW`
-/

import Rv64mc.Table.BoolB0
import Rv64mc.Table.BoolB1b
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.LayoutT
import Rv64mc.Proof.Bus.ColumnClaimB
import Rv64mc.Proof.Bus.OnStackB
import Rv64mc.Proof.Bus.FrameworkB

namespace Rv64mc.Table.BoolB2c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

/-- **`verify_bus_balance::{closure#0}` with no abort** (function 155). -/
theorem columnClaimB :
    ColumnClaimB.ClaimSpecB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure0
      Needs.Verifier.Bus.VerifyBusBalance.Closure0 :=
  ColumnClaimB.total env _ _ Verifier.Bus.VerifyBusBalance.Closure0.link
    Verifier.Bus.VerifyBusBalance.Closure0.tmpl_eq Verifier.Bus.VerifyBusBalance.Closure0.wf (by decide)
    (by decide) (by decide) (BoolB0.allocB env hnext) (CopyUseT.memcpy env) (RuntimeT.handleError env)

theorem columnClaimW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure0
      Needs.Verifier.Bus.VerifyBusBalance.Closure0 (ColumnClaimB.ClaimPreB env)
      (fun regs m r' m' => ColumnClaimT.ClaimPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ColumnClaimB.claimBudget regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) :=
  ColumnClaimB.within (columnClaimB env hnext) fun hE => columnClaimB (env.lowerHeap hE) hnext

/-- **`ColumnClaim::on_stack` with no abort** (function 130). -/
theorem onStackB :
    OnStackB.specB env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack :=
  OnStackB.totalB env _ _ _ Verifier.Bus.ColumnClaim.OnStack.tmpl_eq Verifier.Bus.ColumnClaim.OnStack.wf
    (by decide) (by decide) (BoolB1b3.stackPointB env hnext) (RuntimeT.panicBoundsCheck env)

theorem onStackW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack
      (OnStackB.PreB env)
      (fun regs m r' m' => OnStackT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + OnStackB.osBudget regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) :=
  OnStackB.within (onStackB env hnext) fun hE => onStackB (env.lowerHeap hE) hnext

variable (hd : FieldT.ClmulTable env)
include hd

/-- **`verify_bus_balance::{closure#2}` with no abort** (function 158). -/
theorem frameworkB :
    FrameworkB.specB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure2
      Needs.Verifier.Bus.VerifyBusBalance.Closure2 :=
  FrameworkB.totalB env _ _ _ Verifier.Bus.VerifyBusBalance.Closure2.tmpl_eq
    Verifier.Bus.VerifyBusBalance.Closure2.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (BoolB0.allocB env hnext) (LayoutT.gpow env hd) (BoolB1b.dotSafeB env hd)
    (RuntimeT.panicNounwindFmt env) (RuntimeT.sliceIndexFail env) (RuntimeT.panicBoundsCheck env)

theorem frameworkW :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure2
      Needs.Verifier.Bus.VerifyBusBalance.Closure2 (FrameworkB.PreB env)
      (fun regs m r' m' => FrameworkT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FrameworkB.fwBudget regs m) FrameworkT.Out :=
  FrameworkB.within (frameworkB env hnext hd) fun hE => frameworkB (env.lowerHeap hE) hnext hd

end Rv64mc.Table.BoolB2c

/-- info: 'Rv64mc.Table.BoolB2c.columnClaimB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.columnClaimB

/-- info: 'Rv64mc.Table.BoolB2c.columnClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.columnClaimW

/-- info: 'Rv64mc.Table.BoolB2c.onStackB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.onStackB

/-- info: 'Rv64mc.Table.BoolB2c.onStackW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.onStackW

/-- info: 'Rv64mc.Table.BoolB2c.frameworkB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.frameworkB

/-- info: 'Rv64mc.Table.BoolB2c.frameworkW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c.frameworkW
