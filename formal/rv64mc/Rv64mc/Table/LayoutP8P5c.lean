/-
  Rv64mc.Table.LayoutP8P5c

  Functional contracts at the image (wave 8, track P5, batch 3): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `cloneUsizeF`, `cloneUsizeW`: `<Vec<usize> as Clone>::clone` copies its source's words
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.CloneUsizeF

namespace Rv64mc.Table.LayoutP8P5c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<Vec<usize> as Clone>::clone` (function 165) copies its source's words, total. -/
theorem cloneUsizeF :
    CloneUsizeF.CloneSpecF env (liftProg fns) Idx.Alloc.Vec.VecUsize.AsClone.Clone
      Needs.Alloc.Vec.VecUsize.AsClone.Clone :=
  CloneUsizeF.usize_totalF env _ _ Alloc.Vec.VecUsize.AsClone.Clone.link Alloc.Vec.VecUsize.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecUsize.AsClone.Clone.wf (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (CopyUseT.memcpy env) (RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem cloneUsizeW :
    CloneUsizeF.specW env (liftProg fns) Idx.Alloc.Vec.VecUsize.AsClone.Clone
      Needs.Alloc.Vec.VecUsize.AsClone.Clone :=
  CloneUsizeF.ofF (cloneUsizeF env hnext hend)

end Rv64mc.Table.LayoutP8P5c

/-- info: 'Rv64mc.Table.LayoutP8P5c.cloneUsizeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.cloneUsizeF

/-- info: 'Rv64mc.Table.LayoutP8P5c.cloneUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.cloneUsizeW
