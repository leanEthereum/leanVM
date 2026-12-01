/-
  Rv64mc.Table.FormT7c

  Wave 7, track T3's total contracts of `Form`'s functions at the image (`liftProg Gen.fns`): `Form::evaluate`
  (`FormEvaluateT.specT`), over `E::sum`'s total theorem (`SumT6f.eSumForm`) and the clmul table in the static data.

  ## Main results

  * `formEvaluate`
-/

import Rv64mc.Table.SumT6f
import Rv64mc.Proof.Layout.FormEvaluateT
import Rv64mc.Gen.Link.Verifier.Layout.Form

namespace Rv64mc.Table.FormT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

/-- `Form::evaluate`'s total contract. -/
theorem formEvaluate (hd : FieldT.ClmulTable env) :
    FormEvaluateT.specT env (liftProg fns) Idx.Verifier.Layout.Form.Evaluate Needs.Verifier.Layout.Form.Evaluate :=
  FormEvaluateT.total env _ _ _ Verifier.Layout.Form.Evaluate.tmpl_eq Verifier.Layout.Form.Evaluate.wf (by decide)
    (SumT6f.eSumForm env hd)

end Rv64mc.Table.FormT7c

/-- info: 'Rv64mc.Table.FormT7c.formEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FormT7c.formEvaluate
