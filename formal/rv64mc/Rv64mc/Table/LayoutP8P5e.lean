/-
  Rv64mc.Table.LayoutP8P5e

  Functional contracts at the image (wave 8, track P5, batch 5): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `sumFlatF`, `sumFlatW`: `<Form>::sum` over the flattened `Option<[Option<Form>; 3]>` computes
    `Model.formSumRust` of the present `Form`s of the alive range (given `clmul_low`'s constant)
  * `sumChainF`, `sumChainW`: `<Form>::sum` over the chained `array::IntoIter<Form, 3>` and `array::IntoIter<Form, 2>`
    computes `Model.formSumRust` of the two alive ranges (given `clmul_low`'s constant)
  * `layoutLimbF`, `layoutLimbW`: `layout_limb` computes `Model.layoutLimbRust` (given `clmul_low`'s constant)
-/

import Rv64mc.Table.FormT7a
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SumFlatF
import Rv64mc.Proof.Layout.SumChainF
import Rv64mc.Proof.Layout.LayoutLimbF
import Rv64mc.Table.LayoutP8P5d
import Rv64mc.Table.FlushesT7a3

namespace Rv64mc.Table.LayoutP8P5e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<Form>::sum` over the flattened `Option<[Option<Form>; 3]>` (function 211) computes `Model.formSumRust` of the
    present `Form`s of the alive range, total, given `clmul_low`'s constant. -/
theorem sumFlatF (hd : FieldT.ClmulTable env) :
    SumFlatF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatF.totalF env _ _ _ Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.tmpl_eq
    Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (Table.RuntimeT.memcpy env (Table.MemT.memcpyT env))
    (Table.LayoutP8P5c.formAddF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem sumFlatW (hd : FieldT.ClmulTable env) :
    SumFlatF.specW env (liftProg fns) Idx.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3
      Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 :=
  SumFlatF.ofF (sumFlatF env hnext hend hd)

/-- `<Form>::sum` over the chained `array::IntoIter<Form, 3>` and `array::IntoIter<Form, 2>` (function 203) computes
    `Model.formSumRust` of the two alive ranges, total, given `clmul_low`'s constant. -/
theorem sumChainF (hd : FieldT.ClmulTable env) :
    SumChainF.SpecF env (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 :=
  SumChainF.totalF env _ _ _ Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.tmpl_eq
    Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2.wf (needA := Needs.Verifier.Layout.Form.AsAdd.Add)
    (needM := Needs.Memcpy) (by decide) (by decide) (Table.RuntimeT.memcpy env (Table.MemT.memcpyT env))
    (Table.LayoutP8P5c.formAddF env hnext hend hd)
    (Rv64mc.Proof.Runtime.DropT.partialDropForm_total env _ _ _
      Core.Array.Iter.IterInner.SliceMaybeUninitForm.AsPartialDrop.PartialDrop.tmpl_eq 0)

/-- **Its windowed partial contract.** -/
theorem sumChainW (hd : FieldT.ClmulTable env) :
    SumChainF.specW env (liftProg fns) Idx.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2
      Needs.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 :=
  SumChainF.ofF (sumChainF env hnext hend hd)

/-- `layout_limb` (function 209) computes `Model.layoutLimbRust`, total, given `clmul_low`'s constant. -/
theorem layoutLimbF (hd : FieldT.ClmulTable env) :
    LayoutLimbF.SpecF env (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb :=
  LayoutLimbF.totalF env _ _ _ Verifier.Layout.LayoutLimb.tmpl_eq Verifier.Layout.LayoutLimb.wf
    (needC := Needs.Verifier.Layout.Col) (needP := Needs.Verifier.Layout.Prod)
    (needS := Needs.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3) (by decide) (by decide) (by decide)
    (by decide) (Table.FormT6e.constantAl env hnext hend) (Table.FormT6e.colAl env hnext hend hd)
    (Table.LayoutP8P5d.colSelfF env hnext hend hd) (Table.FormT6e.prodAl env hnext hend hd)
    (Table.LayoutP8P5d.prodSelfF env hnext hend hd) (sumFlatF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem layoutLimbW (hd : FieldT.ClmulTable env) :
    LayoutLimbF.specW env (liftProg fns) Idx.Verifier.Layout.LayoutLimb Needs.Verifier.Layout.LayoutLimb :=
  LayoutLimbF.ofF (layoutLimbF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5e

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumFlatF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumFlatF

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumFlatW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumFlatW

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumChainF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumChainF

/-- info: 'Rv64mc.Table.LayoutP8P5e.sumChainW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.sumChainW

/-- info: 'Rv64mc.Table.LayoutP8P5e.layoutLimbF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.layoutLimbF

/-- info: 'Rv64mc.Table.LayoutP8P5e.layoutLimbW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5e.layoutLimbW
