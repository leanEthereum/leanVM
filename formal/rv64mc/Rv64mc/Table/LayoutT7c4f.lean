/-
  Rv64mc.Table.LayoutT7c4f

  The second total contract of `<Vec<Form> as SpecFromElem>::from_elem` (function 160, `FromElemVecFormFreshT`:
  the elements' buffers at or above `NEXT` at the call or the argument's) at the image (`liftProg Gen.fns`), with
  the generated link, the stack `Gen.Needs` gives, and its callees' total theorems. Left as hypotheses, environment
  facts: `alloc`'s two (`RuntimeT.alloc`) and `Vec<Form>::clone`'s two bounds' words in the static data, as for
  `FormT6a.fromElemVecForm`.

  ## Main results

  * `fromElemVecFormFresh`
-/

import Rv64mc.Table.FormT6a
import Rv64mc.Proof.Layout.FromElemVecFormFreshT

namespace Rv64mc.Table.LayoutT7c4f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<Form> as SpecFromElem>::from_elem` at the image with the second contract** (function 160), given
    `Vec<Form>::clone`'s two bounds' words in the static data. -/
theorem fromElemVecFormFresh (hd : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    FromElemVecFormFreshT.SpecT env (liftProg fns)
      Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal :=
  FromElemVecFormFreshT.total env _ _ Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (FormT6a.cloneFormsFresh env hnext hend hd) (RuntimeT.dropVecForm env)
    (RuntimeT.handleError env)

end Rv64mc.Table.LayoutT7c4f

/-- info: 'Rv64mc.Table.LayoutT7c4f.fromElemVecFormFresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7c4f.fromElemVecFormFresh
