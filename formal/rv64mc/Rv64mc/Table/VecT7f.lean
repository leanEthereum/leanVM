/-
  Rv64mc.Table.VecT7f

  `Vec<(StackWeight, E)>::extend_desugared`'s second total contract (`ExtendDesugaredWT.specW`: each element a weight
  `WeightT` given the entry's, the entry's elements kept) at the image (`liftProg Gen.fns`), over the same callees'
  theorems as `VecT7c.extendStackWeights`, so over the environment's two facts about the allocator only.

  ## Main results

  * `extendStackWeightsW`
-/

import Rv64mc.Table.BusT7c
import Rv64mc.Table.MemT
import Rv64mc.Table.AllocT
import Rv64mc.Proof.Runtime.ExtendDesugaredWT
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.VecT7f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

/-- `Vec<(StackWeight, E)>::extend_desugared`'s second total contract. -/
theorem extendStackWeightsW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ExtendDesugaredWT.specW env (liftProg fns) Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  ExtendDesugaredWT.total env _ _ _ Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf (by decide) (by decide) (by decide)
    (BusT7c.onStack env hnext hend) (RuntimeT.memcpy env (MemT.memcpyT env))
    (AllocT.doReserve env hnext hend)

end Rv64mc.Table.VecT7f

/-- info: 'Rv64mc.Table.VecT7f.extendStackWeightsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.VecT7f.extendStackWeightsW
