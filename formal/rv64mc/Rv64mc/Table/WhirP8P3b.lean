/-
  Rv64mc.Table.WhirP8P3b

  WHIR leaves with in-place buffers, functional total contracts and windowed partial contracts at the image
  (`liftProg Gen.fns`): each function's functional total theorem at its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems, and the windowed partial contract from it by `ofT`. Left as
  hypotheses: the environment's facts the callees take.

  ## Main results

  * `foldRowF`, `foldRowW`
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Whir.FoldRowW
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirP8P3b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `fold_row` (function 83) computes `Model.foldRowRust`. -/
theorem foldRowF (hd : FieldT.ClmulTable env) :
    FoldRowW.FnT env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow :=
  FoldRowW.total env _ _ _ Verifier.Whir.FoldRow.tmpl_eq Verifier.Whir.FoldRow.wf (by decide) (by decide) (by decide)
    (by decide) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env) (FieldT.baseMul env hd)
    (RuntimeT.assertFailedUsizeUsize env)

/-- **Its windowed partial contract** (`FoldRow.specR`'s precondition with `FoldRowT.PreT`). -/
theorem foldRowW (hd : FieldT.ClmulTable env) :
    FoldRowW.specW env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow :=
  FoldRowW.ofT (foldRowF env hd)

end Rv64mc.Table.WhirP8P3b

/-- info: 'Rv64mc.Table.WhirP8P3b.foldRowF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.foldRowF

/-- info: 'Rv64mc.Table.WhirP8P3b.foldRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.foldRowW
