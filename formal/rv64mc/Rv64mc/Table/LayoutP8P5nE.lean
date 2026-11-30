/-
  Rv64mc.Table.LayoutP8P5nE

  Functional contracts at the image (wave 8, track P5, batch 14): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`). Left as hypotheses, environment facts:
  `alloc`'s two and `Vec<Form>::clone`'s two bounds' words in the static data.

  ## Main results

  * `cloneFormsF`, `cloneFormsW`: `<Vec<Form> as Clone>::clone` clones its source's `Form`s
-/

import Rv64mc.Proof.Layout.CloneFormsFTotal
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Gen.Link.Alloc.Vec

namespace Rv64mc.Table.LayoutP8P5nE

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<Form> as Clone>::clone` at the image** (function 168) clones its source's `Form`s, total, given its two
    bounds' words in the static data. -/
theorem cloneFormsF (hd : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    CloneFormsF.SpecF env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone :=
  CloneFormsF.totalF env _ _ Alloc.Vec.VecForm.AsClone.Clone.link Alloc.Vec.VecForm.AsClone.Clone.tmpl_eq
    Alloc.Vec.VecForm.AsClone.Clone.wf hd (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (LayoutP8P5c.cloneUsizeF env hnext hend) (RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem cloneFormsW (hd : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    CloneFormsF.specW env (liftProg fns) Idx.Alloc.Vec.VecForm.AsClone.Clone Needs.Alloc.Vec.VecForm.AsClone.Clone :=
  CloneFormsF.ofF (cloneFormsF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5nE

/-- info: 'Rv64mc.Table.LayoutP8P5nE.cloneFormsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5nE.cloneFormsF

/-- info: 'Rv64mc.Table.LayoutP8P5nE.cloneFormsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5nE.cloneFormsW
