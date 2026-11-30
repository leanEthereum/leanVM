/-
  Rv64mc.Table.FieldP8P3o

  `Bytecode::evaluate`'s sum over the blocks (function 23) at the image (`liftProg Gen.fns`): its functional total
  contract (`ESumBlocksW.total` at its index with the generated link, the stack `Gen.Needs` gives, the block value's
  functional contract `FieldP8P3.eSumBlockF` and `FieldT.eMul`), and the windowed partial contract from it by `ofT`.
  Left as a hypothesis: the clmul table (`hd`) the callees take.

  ## Main results

  * `eSumBlocksF`, `eSumBlocksW`
-/

import Rv64mc.Table.FieldP8P3
import Rv64mc.Proof.Field.ESumBlocksW

namespace Rv64mc.Table.FieldP8P3o

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Field

variable (env : Env)

/-- `Bytecode::evaluate`'s sum over the blocks (function 23) computes its sum. -/
theorem eSumBlocksF (hd : FieldT.ClmulTable env) :
    ESumBlocksW.SumFnT env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957
      Needs.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 :=
  ESumBlocksW.total env _ _ _ Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.tmpl_eq
    Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.wf (by decide) (by decide) (FieldP8P3.eSumBlockF env hd)
    (FieldT.eMul env hd)

/-- **Its windowed partial contract.** -/
theorem eSumBlocksW (hd : FieldT.ClmulTable env) :
    ESumBlocksW.specW env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957
      Needs.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 :=
  ESumBlocksW.ofT (eSumBlocksF env hd)

end Rv64mc.Table.FieldP8P3o

/-- info: 'Rv64mc.Table.FieldP8P3o.eSumBlocksF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3o.eSumBlocksF

/-- info: 'Rv64mc.Table.FieldP8P3o.eSumBlocksW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FieldP8P3o.eSumBlocksW
