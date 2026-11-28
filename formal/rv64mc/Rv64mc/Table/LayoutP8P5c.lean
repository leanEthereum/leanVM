/-
  Rv64mc.Table.LayoutP8P5c

  Functional contracts at the image (wave 8, track P5, batch 3): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `cloneUsizeF`, `cloneUsizeW`: `<Vec<usize> as Clone>::clone` copies its source's words
  * `addScaledF`, `addScaledW`: `Form::add_scaled` computes `Model.addScaledRust` (given `clmul_low`'s constant)
  * `formAddF`, `formAddW`: `<Form as Add>::add` computes `Model.addRust`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.CloneUsizeF
import Rv64mc.Proof.Layout.AddScaledF
import Rv64mc.Proof.Layout.FormAddF
import Rv64mc.Table.AllocT
import Rv64mc.Table.FieldT
import Rv64mc.Table.MemT6a
import Rv64mc.Gen.Link.Verifier.Layout.Form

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

/-- `Form::add_scaled` (function 163) computes `Model.addScaledRust`, total, given `clmul_low`'s constant. -/
theorem addScaledF (hd : FieldT.ClmulTable env) :
    Proof.Layout.AddScaledF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled
      Needs.Verifier.Layout.Form.AddScaled :=
  Proof.Layout.AddScaledF.totalF env _ _ Verifier.Layout.Form.AddScaled.link Verifier.Layout.Form.AddScaled.tmpl_eq
    Verifier.Layout.Form.AddScaled.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.memcmp env) (FieldT.eMul env hd) (cloneUsizeF env hnext hend)
    (AllocT.growOneVecUsizeE env hnext hend) (MemT6a.memmoveWrapT env)

/-- **Its windowed partial contract.** -/
theorem addScaledW (hd : FieldT.ClmulTable env) :
    Proof.Layout.AddScaledF.specW env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled
      Needs.Verifier.Layout.Form.AddScaled :=
  Proof.Layout.AddScaledF.ofF (addScaledF env hnext hend hd)

/-- `<Form as Add>::add` (function 193) computes `Model.addRust`, total, given `clmul_low`'s constant. -/
theorem formAddF (hd : FieldT.ClmulTable env) :
    Proof.Layout.FormAddF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add
      Needs.Verifier.Layout.Form.AsAdd.Add :=
  Proof.Layout.FormAddF.totalF env _ _ _ Verifier.Layout.Form.AsAdd.Add.tmpl_eq Verifier.Layout.Form.AsAdd.Add.wf
    (by decide) (addScaledF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem formAddW (hd : FieldT.ClmulTable env) :
    Proof.Layout.FormAddF.specW env (liftProg fns) Idx.Verifier.Layout.Form.AsAdd.Add
      Needs.Verifier.Layout.Form.AsAdd.Add :=
  Proof.Layout.FormAddF.ofF (formAddF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5c

/-- info: 'Rv64mc.Table.LayoutP8P5c.cloneUsizeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.cloneUsizeF

/-- info: 'Rv64mc.Table.LayoutP8P5c.cloneUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.cloneUsizeW

/-- info: 'Rv64mc.Table.LayoutP8P5c.addScaledF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.addScaledF

/-- info: 'Rv64mc.Table.LayoutP8P5c.addScaledW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.addScaledW

/-- info: 'Rv64mc.Table.LayoutP8P5c.formAddF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.formAddF

/-- info: 'Rv64mc.Table.LayoutP8P5c.formAddW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5c.formAddW
