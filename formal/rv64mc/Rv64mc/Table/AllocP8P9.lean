/-
  Rv64mc.Table.AllocP8P9

  `Vec<(StackWeight, E)>::extend_desugared` over `walk`'s `filter_map` of the column claims through
  `ColumnClaim::on_stack` (function 64) at the image (`liftProg Gen.fns`): its functional total contract
  (`ExtendDesugaredF.FnT`: the pushed elements are `cs.filterMap (Model.onStackRust l)`) and the windowed partial one
  from it by `ofT`, over `on_stack`'s functional total contract (function 130, `OnStackF.FnT`: the total one
  combined with the windowed partial proof). Left as hypotheses: the allocator's two facts (`NEXT`'s data reference
  and the heap's end), environment facts.

  ## Main results

  * `onStackF`, `extendStackWeightsF`, `extendStackWeightsFW`
-/

import Rv64mc.Table.BusT7c
import Rv64mc.Table.MemT
import Rv64mc.Table.AllocT
import Rv64mc.Table.Runtime
import Rv64mc.Table.MultilinearP8P6
import Rv64mc.Proof.Runtime.ExtendDesugaredF
import Rv64mc.Gen.Link.Alloc.Vec
import Rv64mc.Gen.Link.Verifier.Bus

namespace Rv64mc.Table.AllocP8P9

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `ColumnClaim::on_stack` (function 130) writes `Model.onStackRust`'s answer, total, over `stack_point`'s windowed
    contract (`MultilinearP8P6.stackPointW`). -/
theorem onStackF :
    Bus.OnStackF.FnT env (liftProg fns) Idx.Verifier.Bus.ColumnClaim.OnStack Needs.Verifier.Bus.ColumnClaim.OnStack :=
  Bus.OnStackF.ofW (BusT7c.onStack env hnext hend)
    (Bus.OnStackW.okW env _ _ _ Verifier.Bus.ColumnClaim.OnStack.tmpl_eq Verifier.Bus.ColumnClaim.OnStack.wf (by decide)
      (MultilinearP8P6.stackPointW env hnext hend) (Table.Runtime.panicBoundsCheck env))

/-- `Vec<(StackWeight, E)>::extend_desugared` (function 64) pushes `cs.filterMap (Model.onStackRust l)`, total. -/
theorem extendStackWeightsF :
    Runtime.ExtendDesugaredF.FnT env (liftProg fns)
      Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  Runtime.ExtendDesugaredF.total env _ _ _ Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf (by decide) (by decide) (by decide)
    (onStackF env hnext hend) (RuntimeT.memcpy env (MemT.memcpyT env)) (AllocT.doReserve env hnext hend)

/-- **Its windowed partial contract.** -/
theorem extendStackWeightsFW :
    Runtime.ExtendDesugaredF.specW env (liftProg fns)
      Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  Runtime.ExtendDesugaredF.ofT (extendStackWeightsF env hnext hend)

end Rv64mc.Table.AllocP8P9

/-- info: 'Rv64mc.Table.AllocP8P9.onStackF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P9.onStackF

/-- info: 'Rv64mc.Table.AllocP8P9.extendStackWeightsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P9.extendStackWeightsF

/-- info: 'Rv64mc.Table.AllocP8P9.extendStackWeightsFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P9.extendStackWeightsFW
