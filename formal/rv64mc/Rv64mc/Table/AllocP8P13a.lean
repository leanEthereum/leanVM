/-
  Rv64mc.Table.AllocP8P13a

  Wave 8, track P13a: `Vec<(StackWeight, E)>::extend_desugared` over `walk`'s `filter_map` of the column claims
  (function 64) at the image (`liftProg Gen.fns`), its second functional contract (`ExtendDesugaredF.FnTA`):
  `AllocP8P9.extendStackWeightsF`'s with each pushed point's buffer apart from the returned vector's buffer
  (`ExtendDesugaredF.PostA`), total (`extendStackWeightsFA`) and windowed (`extendStackWeightsFAW`), over `on_stack`'s
  functional total contract (`AllocP8P9.onStackF`). Left as hypotheses: the allocator's two facts.

  ## Main results

  * `extendStackWeightsFA`, `extendStackWeightsFAW`
-/

import Rv64mc.Table.AllocP8P9
import Rv64mc.Proof.Runtime.ExtendDesugaredFA

namespace Rv64mc.Table.AllocP8P13a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`extend_desugared` (function 64) pushes `cs.filterMap (Model.onStackRust l)`, their points apart from the
    returned buffer**, total. -/
theorem extendStackWeightsFA :
    Runtime.ExtendDesugaredF.FnTA env (liftProg fns)
      Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  Runtime.ExtendDesugaredF.totalA env _ _ _ Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.tmpl_eq
    Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45.wf (by decide) (by decide) (by decide)
    (AllocP8P9.onStackF env hnext hend) (RuntimeT.memcpy env (MemT.memcpyT env)) (AllocT.doReserve env hnext hend)

/-- **Its windowed partial contract.** -/
theorem extendStackWeightsFAW :
    Runtime.ExtendDesugaredF.specWA env (liftProg fns)
      Idx.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45
      Needs.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 :=
  Runtime.ExtendDesugaredF.ofTA (extendStackWeightsFA env hnext hend)

end Rv64mc.Table.AllocP8P13a

/-- info: 'Rv64mc.Table.AllocP8P13a.extendStackWeightsFA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P13a.extendStackWeightsFA

/-- info: 'Rv64mc.Table.AllocP8P13a.extendStackWeightsFAW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.AllocP8P13a.extendStackWeightsFAW
