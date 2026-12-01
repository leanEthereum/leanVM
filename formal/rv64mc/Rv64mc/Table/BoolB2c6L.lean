/-
  Rv64mc.Table.BoolB2c6L

  `MainSpecB`'s second contract of `<Vec<Form> as SpecFromElem>::from_elem` (160) at the image, for wave 8's track
  B2c batch 6, at a plain `env` with `alloc`'s `hnext`: `fromElemVecFormWL`, `BoolB2c5.fromElemVecFormW` with the
  copies' lengths (`BusBalB.PB.FvWL`: every element as long as the argument), over the same callees
  (`BoolB1a.allocW`, `BoolB1e18.cloneFormsW`, `RuntimeT.dropVecForm`, `RuntimeT.handleError`).

  ## Main results

  * `fromElemVecFormBL`, `fromElemVecFormWL`
-/

import Rv64mc.Table.BoolB2c5
import Rv64mc.Proof.Layout.FromElemVecFormBL
import Rv64mc.Proof.Bus.BusBalB.PBSealF

namespace Rv64mc.Table.BoolB2c6L

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdc : DataRef.InData env
    [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
      (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
include hnext hdc

/-- `<Vec<Form> as SpecFromElem>::from_elem` with no abort, every copy the argument's length. -/
theorem fromElemVecFormBL :
    FromElemVecFormBL.SpecBL env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal :=
  FromElemVecFormBL.total env _ _ Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.link
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.tmpl_eq
    Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.allocW env hnext) (BoolB1e18.cloneFormsW env hnext hdc) (RuntimeT.dropVecForm env)
    (RuntimeT.handleError env)

/-- Its heap use, in `verify_bus_balance`'s form `FvWL`. -/
theorem fromElemVecFormWL :
    Proof.Bus.BusBalB.PB.FvWL env (liftProg fns) Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal :=
  FromElemVecFormBL.within (fromElemVecFormBL env hnext hdc) fun hE => fromElemVecFormBL (env.lowerHeap hE) hnext hdc

end Rv64mc.Table.BoolB2c6L

/-- info: 'Rv64mc.Table.BoolB2c6L.fromElemVecFormBL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6L.fromElemVecFormBL

/-- info: 'Rv64mc.Table.BoolB2c6L.fromElemVecFormWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6L.fromElemVecFormWL
