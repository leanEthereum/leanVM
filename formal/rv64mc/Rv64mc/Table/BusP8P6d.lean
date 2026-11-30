/-
  Rv64mc.Table.BusP8P6d

  `bus_layout` (function 150) at the image (`liftProg Gen.fns`): its functional total theorem at its index with the
  generated link, the stack `Gen.Needs` gives and its callees' total theorems (as `Table/BusT6c.busLayout`, with
  `stack_offsets`' functional one, `Table/MultilinearP8P6d.stackOffsetsF`), and the windowed partial contract from
  it by `ofT`. Left as hypotheses: the allocator's two facts (`NEXT`'s data reference and the heap's end),
  environment facts.

  ## Main results

  * `busLayoutF`, `busLayoutW`
-/

import Rv64mc.Table.BusT6c
import Rv64mc.Table.MultilinearP8P6d
import Rv64mc.Proof.Bus.BusLayoutW

namespace Rv64mc.Table.BusP8P6d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `bus_layout` (function 150) returns `Model.busLayoutRust`, total. -/
theorem busLayoutF :
    BusLayoutW.SpecF env (liftProg fns) Idx.Verifier.Bus.BusLayout Needs.Verifier.Bus.BusLayout :=
  BusLayoutW.total env _ _ Verifier.Bus.BusLayout.link Verifier.Bus.BusLayout.tmpl_eq Verifier.Bus.BusLayout.wf
    (by decide) (by decide) (by decide) (by decide) (Table.RuntimeT.memcpy env (Table.MemT.memcpyT env)) (by decide)
    (Table.RuntimeT.splitOffAssertFailed env) (by decide) (Table.MultilinearP8P6d.stackOffsetsF env hnext hend)
    (Table.RuntimeT.handleError env) (Table.RuntimeT.alloc env hnext hend) (Table.AllocT.reserveUsize env hnext hend)

/-- Its windowed partial contract. -/
theorem busLayoutW :
    BusLayoutW.specW env (liftProg fns) Idx.Verifier.Bus.BusLayout Needs.Verifier.Bus.BusLayout :=
  BusLayoutW.ofT (busLayoutF env hnext hend)

end Rv64mc.Table.BusP8P6d

/-- info: 'Rv64mc.Table.BusP8P6d.busLayoutF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6d.busLayoutF

/-- info: 'Rv64mc.Table.BusP8P6d.busLayoutW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6d.busLayoutW
