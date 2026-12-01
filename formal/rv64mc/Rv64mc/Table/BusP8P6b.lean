/-
  Rv64mc.Table.BusP8P6b

  `verify_bus_balance`'s `try_map` (function 153) at the image (`liftProg Gen.fns`): its functional total theorem at
  its index with the generated link, the stack `Gen.Needs` gives and its callees' total theorems, and the windowed
  partial contract from it by `ofT`. Left as hypotheses: the allocator's two facts (`NEXT`'s data reference and the
  heap's end), environment facts.

  ## Main results

  * `tryMapF`, `tryMapW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Bus.TryMapW
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.BusP8P6b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<[usize; 2]>::try_map` with the claim closure (function 153) builds the two claims. -/
theorem tryMapF :
    TryMapW.FnT env (liftProg fns) Idx.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3
      Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 :=
  TryMapW.total env _ _ Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.link
    Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.tmpl_eq
    Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3.wf (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (CopyUseT.memcpy env) (RuntimeT.handleError env) (RuntimeT.panicBoundsCheck env)

/-- `try_map`'s windowed partial contract. -/
theorem tryMapW :
    TryMapW.specW env (liftProg fns) Idx.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3
      Needs.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 :=
  TryMapW.ofT (tryMapF env hnext hend)

end Rv64mc.Table.BusP8P6b

/-- info: 'Rv64mc.Table.BusP8P6b.tryMapF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6b.tryMapF

/-- info: 'Rv64mc.Table.BusP8P6b.tryMapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BusP8P6b.tryMapW
