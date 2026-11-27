/-
  Rv64mc.Table.BusT7c

  Wave 7, track T3's total contracts of the bus's functions at the image (`liftProg Gen.fns`): `ColumnClaim::on_stack`
  (`OnStackT.specT`), over `stack_point`'s safety contract (`MultilinearT6e.stackPoint`) and the bounds check's panic,
  so over the environment's two facts about the allocator only.

  ## Main results

  * `onStack`
-/

import Rv64mc.Table.MultilinearT6e
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Bus.OnStackT
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.BusT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env)

/-- `ColumnClaim::on_stack`'s total contract. -/
theorem onStack (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    OnStackT.specT env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack :=
  OnStackT.total env _ _ _ Verifier.Bus.ColumnClaim.OnStack.tmpl_eq Verifier.Bus.ColumnClaim.OnStack.wf (by decide)
    (by decide) (MultilinearT6e.stackPoint env hnext hend) (RuntimeT.panicBoundsCheck env)

end Rv64mc.Table.BusT7c

/-- info: 'Rv64mc.Table.BusT7c.onStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusT7c.onStack
