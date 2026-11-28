/-
  Rv64mc.Table.LayoutP8P5

  The layout leaves' functional contracts at the image (wave 8, track P5): each a total contract whose postcondition
  is the value `Model`'s mirror computes (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `keccakCellLanesF`, `keccakCellLanesW`, `jumpConstraintsF`, `jumpConstraintsW`, `constraintsF`, `constraintsW`,
    `formEvaluateF` (over track P3's `FieldP8P3.eSumFormF`), `formEvaluateW`; the second contracts with an empty
    monomial's pointer unconstrained: `eSumFormFE`, `eSumFormWE`, `formEvaluateFE`, `formEvaluateWE`
-/

import Rv64mc.Proof.Layout.KeccakCellLanesW
import Rv64mc.Proof.Layout.ConstraintsW
import Rv64mc.Proof.Layout.FormEvaluateWE
import Rv64mc.Table.FieldP8P3
import Rv64mc.Gen.Link.Verifier.Layout.Form
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Gen.Needs
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutP8P5

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `keccak_cell_lanes` (function 208) returns `Model.keccakCellLanesRust odd`. -/
theorem keccakCellLanesF : KeccakCellLanesW.CellLanesF env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes
    Needs.Verifier.Layout.KeccakCellLanes :=
  fun odd => HoldsT.mono_need (KeccakCellLanesW.total Verifier.Layout.KeccakCellLanes.tmpl_eq odd) (by decide)

/-- **Its windowed partial contract.** -/
theorem keccakCellLanesW : KeccakCellLanesW.specW env (liftProg fns) Idx.Verifier.Layout.KeccakCellLanes
    Needs.Verifier.Layout.KeccakCellLanes :=
  KeccakCellLanesW.ofT (keccakCellLanesF env)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64) (hd : Table.FieldT.ClmulTable env)
include hnext hend hd

/-- `jump_constraints` (function 148) returns `Model.jumpConstraintsRust columns`. -/
theorem jumpConstraintsF : JumpConstraintsW.JumpF env (liftProg fns) Idx.Verifier.Layout.JumpConstraints
    Needs.Verifier.Layout.JumpConstraints :=
  JumpConstraintsW.total env _ _ Verifier.Layout.JumpConstraints.link Verifier.Layout.JumpConstraints.tmpl_eq
    Verifier.Layout.JumpConstraints.wf (by decide) (by decide) (by decide) (by decide)
    (Table.RuntimeT.alloc env hnext hend) (Table.FieldT.eMul env hd) (Table.RuntimeT.panicNounwindFmt env)
    (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem jumpConstraintsW : JumpConstraintsW.specW env (liftProg fns) Idx.Verifier.Layout.JumpConstraints
    Needs.Verifier.Layout.JumpConstraints :=
  JumpConstraintsW.ofT (jumpConstraintsF env hnext hend hd)

/-- `Table::constraints` (function 145) returns `Model.TableRust.constraints`. -/
theorem constraintsF : ConstraintsW.ConstraintsF env (liftProg fns) Idx.Verifier.Layout.Table.Constraints
    Needs.Verifier.Layout.Table.Constraints :=
  ConstraintsW.total env _ _ Verifier.Layout.Table.Constraints.link Verifier.Layout.Table.Constraints.tmpl_eq
    Verifier.Layout.Table.Constraints.wf fun cs => (jumpConstraintsF env hnext hend hd cs).mono_need (by decide)

/-- **Its windowed partial contract.** -/
theorem constraintsW : ConstraintsW.specW env (liftProg fns) Idx.Verifier.Layout.Table.Constraints
    Needs.Verifier.Layout.Table.Constraints :=
  ConstraintsW.ofT (constraintsF env hnext hend hd)

end

section
variable (hd : Table.FieldT.ClmulTable env)
include hd

/-- `Form::evaluate` (function 146) returns the form's value (`Model.formEvaluateRust`, by
    `ESumFormModel.eSum_tval_eq`). -/
theorem formEvaluateF : FormEvaluateW.EvalF env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate
    Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateW.total env _ _ _ Verifier.Layout.Form.Evaluate.tmpl_eq Verifier.Layout.Form.Evaluate.wf (by decide)
    (Table.FieldP8P3.eSumFormF env hd)

/-- **Its windowed partial contract.** -/
theorem formEvaluateW : FormEvaluateW.specW env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate
    Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateW.ofT (formEvaluateF env hd)


/-- `Form::evaluate`'s sum (function 33), second contract: an empty monomial's pointer unconstrained. -/
theorem eSumFormFE : Proof.Field.ESumFormWE.SumFnTE env (liftProg fns)
    Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
    Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 :=
  Proof.Field.ESumFormWE.total env _ _ _ Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.tmpl_eq
    Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0.wf (by decide) (by decide)
    (Table.FieldT.eMul env hd) (Table.RuntimeT.panicBoundsCheck env)

/-- **Its windowed partial contract.** -/
theorem eSumFormWE : Proof.Field.ESumFormWE.specWE env (liftProg fns)
    Idx.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0
    Needs.Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0 :=
  Proof.Field.ESumFormWE.ofT (eSumFormFE env hd)

/-- `Form::evaluate` (function 146), second contract: an empty monomial's pointer unconstrained. -/
theorem formEvaluateFE : FormEvaluateWE.EvalF env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate
    Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateWE.total env _ _ _ Verifier.Layout.Form.Evaluate.tmpl_eq Verifier.Layout.Form.Evaluate.wf (by decide)
    (eSumFormFE env hd)

/-- **Its windowed partial contract.** -/
theorem formEvaluateWE : FormEvaluateWE.specW env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate
    Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateWE.ofT (formEvaluateFE env hd)

end

end Rv64mc.Table.LayoutP8P5

/-- info: 'Rv64mc.Table.LayoutP8P5.keccakCellLanesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.keccakCellLanesF

/-- info: 'Rv64mc.Table.LayoutP8P5.keccakCellLanesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.keccakCellLanesW

/-- info: 'Rv64mc.Table.LayoutP8P5.jumpConstraintsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.jumpConstraintsF

/-- info: 'Rv64mc.Table.LayoutP8P5.jumpConstraintsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.jumpConstraintsW

/-- info: 'Rv64mc.Table.LayoutP8P5.constraintsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.constraintsF

/-- info: 'Rv64mc.Table.LayoutP8P5.constraintsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.constraintsW

/-- info: 'Rv64mc.Table.LayoutP8P5.formEvaluateF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.formEvaluateF

/-- info: 'Rv64mc.Table.LayoutP8P5.formEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.formEvaluateW

/-- info: 'Rv64mc.Table.LayoutP8P5.eSumFormFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.eSumFormFE

/-- info: 'Rv64mc.Table.LayoutP8P5.eSumFormWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.eSumFormWE

/-- info: 'Rv64mc.Table.LayoutP8P5.formEvaluateFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.formEvaluateFE

/-- info: 'Rv64mc.Table.LayoutP8P5.formEvaluateWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5.formEvaluateWE
