/-
  Rv64mc.Table.RuntimeP8P13a

  Wave 8, track P13a: `<Vec<E> as Clone>::clone` (function 55) at the image (`liftProg Gen.fns`), its second
  functional contract (`CloneEFP.CloneSpecP`): `RuntimeP8P3p.cloneEF`'s with the result's pointer the dangling `8`,
  below `NEXT`, for an empty source (`CloneEFP.Ptr0`), total (`cloneEP`) and windowed (`cloneEPW`), over `alloc`'s,
  `memcpy`'s and `handle_error`'s total theorems. Left as hypotheses: the allocator's two facts.

  ## Main results

  * `cloneEP`, `cloneEPW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.CloneEFP
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.RuntimeP8P13a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<E> as Clone>::clone` copies its source's elements, an empty one's result at `8`** (function 55), total. -/
theorem cloneEP :
    CloneEFP.CloneSpecP env (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone :=
  CloneEFP.e_totalP env _ _ Alloc.Vec.VecE.AsClone.Clone.link Alloc.Vec.VecE.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecE.AsClone.Clone.wf (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (CopyUseT.memcpy env) (RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem cloneEPW :
    CloneEFP.specWP env (liftProg fns) Idx.Alloc.Vec.VecE.AsClone.Clone Needs.Alloc.Vec.VecE.AsClone.Clone :=
  CloneEFP.ofP (cloneEP env hnext hend)

end Rv64mc.Table.RuntimeP8P13a

/-- info: 'Rv64mc.Table.RuntimeP8P13a.cloneEP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P13a.cloneEP

/-- info: 'Rv64mc.Table.RuntimeP8P13a.cloneEPW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.RuntimeP8P13a.cloneEPW
