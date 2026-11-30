/-
  Rv64mc.Table.BusP8P6c

  `verify_bus_balance::{closure#2}` (function 158) at the image (`liftProg Gen.fns`): its functional total theorem
  at its index with the generated link, the stack `Gen.Needs` gives and its callees' total theorems (as
  `Table/BusT2.framework`), and the windowed partial contract from it by `ofT`. Left as hypotheses: the allocator's
  two facts (`NEXT`'s data reference and the heap's end) and `clmul_low`'s constant in the image's static data
  (`FieldT.ClmulTable`), environment facts.

  ## Main results

  * `frameworkF`, `frameworkW`
-/

import Rv64mc.Table.LayoutT
import Rv64mc.Table.DotT2
import Rv64mc.Proof.Bus.FrameworkW
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.BusP8P6c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env)
include hnext hend hd

/-- `verify_bus_balance::{closure#2}` (function 158) computes `Model.frameworkRust`. -/
theorem frameworkF :
    FrameworkW.FnT env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure2
      Needs.Verifier.Bus.VerifyBusBalance.Closure2 :=
  FrameworkW.total env _ _ _ Verifier.Bus.VerifyBusBalance.Closure2.tmpl_eq
    Verifier.Bus.VerifyBusBalance.Closure2.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (RuntimeT.alloc env hnext hend) (LayoutT.gpow env hd) (DotT2.dotOwn env hd)
    (RuntimeT.panicNounwindFmt env) (RuntimeT.sliceIndexFail env) (RuntimeT.panicBoundsCheck env)

/-- Its windowed partial contract. -/
theorem frameworkW :
    FrameworkW.specW env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance.Closure2
      Needs.Verifier.Bus.VerifyBusBalance.Closure2 :=
  FrameworkW.ofT (frameworkF env hnext hend hd)

end Rv64mc.Table.BusP8P6c

/-- info: 'Rv64mc.Table.BusP8P6c.frameworkF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6c.frameworkF

/-- info: 'Rv64mc.Table.BusP8P6c.frameworkW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6c.frameworkW
