/-
  Rv64mc.Table.VecT7c

  Wave 7, track T3's total contracts of `Vec` functions at the image (`liftProg Gen.fns`):
  `Vec<(StackWeight, E)>::extend_desugared` over `walk`'s claims (`ExtendDesugaredT.specT`), over `on_stack`'s
  (`BusT7c.onStack`), `memcpy`'s and `do_reserve_and_handle`'s total theorems, so over the environment's two facts
  about the allocator only.

  ## Main results

  * `extendStackWeights`
-/

import Rv64mc.Table.BusT7c
import Rv64mc.Table.MemT
import Rv64mc.Table.AllocT
import Rv64mc.Proof.Runtime.ExtendDesugaredT
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.VecT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env)

/-- `Vec<(StackWeight, E)>::extend_desugared`'s total contract. -/
theorem extendStackWeights (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    ExtendDesugaredT.specT env (liftProg fns) Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  ExtendDesugaredT.total env _ _ _ Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf (by decide) (by decide) (by decide)
    (BusT7c.onStack env hnext hend) (RuntimeT.memcpy env (MemT.memcpyT env))
    (AllocT.doReserve env hnext hend)

end Rv64mc.Table.VecT7c

/-- info: 'Rv64mc.Table.VecT7c.extendStackWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.VecT7c.extendStackWeights
