/-
  Rv64mc.Table.LayoutP8P6g

  The third total contract of `<Vec<Form> as SpecFromElem>::from_elem` (function 160, `FromElemVecFormL`: the second
  with every element as long as the argument and the result's buffer live) at the image (`liftProg Gen.fns`), with
  the generated link, the stack `Gen.Needs` gives, and its callees' total theorems, as for
  `LayoutT7c4f.fromElemVecFormFresh`. It is `verify_bus_balance`'s `Mid.FvL` (the same `HoldsT`). Left as
  hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`) and `Vec<Form>::clone`'s two bounds' words in the
  static data.

  ## Main results

  * `fromElemVecFormL`
-/

import Rv64mc.Table.FormT6a
import Rv64mc.Proof.Layout.FromElemVecFormL

namespace Rv64mc.Table.LayoutP8P6g

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`<Vec<Form> as SpecFromElem>::from_elem` at the image with the third contract** (function 160), given
    `Vec<Form>::clone`'s two bounds' words in the static data. -/
theorem fromElemVecFormL (hd : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)]) :
    FromElemVecFormL.SpecL env (liftProg fns)
      Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal :=
  FromElemVecFormL.total env _ _ Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (FormT6a.cloneFormsFresh env hnext hend hd) (RuntimeT.dropVecForm env)
    (RuntimeT.handleError env)

end Rv64mc.Table.LayoutP8P6g

/-- info: 'Rv64mc.Table.LayoutP8P6g.fromElemVecFormL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P6g.fromElemVecFormL
