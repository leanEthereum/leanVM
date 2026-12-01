/-
  Rv64mc.Table.RuntimeP8P3p

  Wave 8, track P3p: `<Vec<E> as Clone>::clone` (function 55) at the image (`liftProg Gen.fns`) copies its source's
  elements into a fresh buffer of capacity its length, total (`cloneEF`, `CloneEF.CloneSpecF`) and windowed
  (`cloneEW`), over `alloc`'s, `memcpy`'s and `handle_error`'s total theorems. Left as hypotheses: the allocator's two
  facts.

  ## Main results

  * `cloneEF`, `cloneEW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.CloneEF
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.RuntimeP8P3p

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<E> as Clone>::clone` copies its source's elements** (function 55), total. -/
theorem cloneEF :
    CloneEF.CloneSpecF env (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone :=
  CloneEF.e_totalF env _ _ Alloc.Vec.VecE.AsClone.Clone.link Alloc.Vec.VecE.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecE.AsClone.Clone.wf (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (CopyUseT.memcpy env) (RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem cloneEW :
    CloneEF.specW env (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone :=
  CloneEF.ofF (cloneEF env hnext hend)

end Rv64mc.Table.RuntimeP8P3p

/-- info: 'Rv64mc.Table.RuntimeP8P3p.cloneEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3p.cloneEF

/-- info: 'Rv64mc.Table.RuntimeP8P3p.cloneEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P3p.cloneEW
