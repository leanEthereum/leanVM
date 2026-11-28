/-
  Rv64mc.Table.MultilinearP8P1

  `selector_point` at the image with `Vec<E>::reserve` proved (`Table/AllocP8P1.reserveE`): `Table/Multilinear`'s
  theorem with no hypothesis but `alloc`'s two facts about the image (`hnext`, `hend`).

  ## Main results

  * `selectorPoint`
-/

import Rv64mc.Table.Multilinear
import Rv64mc.Table.AllocP8P1

namespace Rv64mc.Table.MultilinearP8P1

open MachineChecked.RiscV.Lift Rv64mc.Gen

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`selector_point` at the image** (function 102). -/
theorem selectorPoint :
    Spec.Multilinear.SelectorPoint.spec env (liftProg fns) Idx.Verifier.Multilinear.SelectorPoint
      Needs.Verifier.Multilinear.SelectorPoint :=
  Table.Multilinear.selectorPoint env (Table.Runtime.alloc env hnext hend) (AllocP8P1.reserveE env hnext hend)
    (Table.Runtime.handleError env)

end Rv64mc.Table.MultilinearP8P1

/-- info: 'Rv64mc.Table.MultilinearP8P1.selectorPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MultilinearP8P1.selectorPoint
