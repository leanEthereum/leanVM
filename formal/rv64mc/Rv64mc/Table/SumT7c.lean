/-
  Rv64mc.Table.SumT7c

  Wave 7, track T3's `E::sum` closures at the image (`liftProg Gen.fns`): `Bytecode::evaluate`'s sum over its blocks
  (`ESumBlocksT.SumSafeT`, index 23), over the block value's total theorem (`SumT6f.eSumBlock`), `E::mul`'s
  (`FieldT.eMul`) and the clmul table in the static data.

  ## Main results

  * `eSumBlocks`
-/

import Rv64mc.Table.SumT6f
import Rv64mc.Proof.Field.ESumBlocksT
import Rv64mc.Gen.Link.Verifier.Field.E

namespace Rv64mc.Table.SumT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Field

variable (env : Env)

/-- `Bytecode::evaluate`'s sum over its blocks. -/
theorem eSumBlocks (hd : FieldT.ClmulTable env) :
    ESumBlocksT.SumSafeT env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957
      Needs.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 :=
  ESumBlocksT.total env _ _ _ Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.tmpl_eq
    Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.wf (by decide) (by decide) (SumT6f.eSumBlock env hd)
    (FieldT.eMul env hd)

end Rv64mc.Table.SumT7c

/-- info: 'Rv64mc.Table.SumT7c.eSumBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.SumT7c.eSumBlocks
