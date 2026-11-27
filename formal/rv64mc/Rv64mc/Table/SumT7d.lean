/-
  Rv64mc.Table.SumT7d

  The total contract of wave 7's `E::sum` over `verify_layer`'s outer range (32) at the image (`liftProg Gen.fns`):
  its total theorem at its index, with the generated link, the stack `Gen.Needs` gives (bounds over the callees' by
  `decide`), and the callees' total theorems (`SumT6f.eSumProject`, `FieldT.eMul`, `RuntimeT.panicBoundsCheck`).
  Open: `clmul_low`'s table (`FieldT.ClmulTable`) and `RMFE_PROJECT` (`ESumProjectT.Tab`), environment facts.

  ## Main results

  * `eSumRange`
-/

import Rv64mc.Table.SumT6f
import Rv64mc.Proof.Field.ESumRangeT

namespace Rv64mc.Table.SumT7d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Field

variable (env : Env)

/-- `verify_layer`'s projected term (32). -/
theorem eSumRange (hd : FieldT.ClmulTable env)
    (ht : ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link) :
    ESumRangeT.SumSafeT env (liftProg fns) Idx.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0
      Needs.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 :=
  ESumRangeT.total env _ _ _ Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.tmpl_eq
    Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0.wf (by decide) (by decide) (by decide)
    (SumT6f.eSumProject env ht) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env)

end Rv64mc.Table.SumT7d

/-- info: 'Rv64mc.Table.SumT7d.eSumRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.SumT7d.eSumRange
