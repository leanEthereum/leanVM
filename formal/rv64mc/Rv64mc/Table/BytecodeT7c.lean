/-
  Rv64mc.Table.BytecodeT7c

  Wave 7, track T3's total contracts of the bytecode's functions at the image (`liftProg Gen.fns`):
  `Bytecode::evaluate` (`EvaluateT.specT`), over `eq_kernel`'s (`MultilinearT7c.eqKernel`) and the blocks' sum's
  (`SumT7c.eSumBlocks`) total theorems, so over environment facts only.

  ## Main results

  * `bytecodeEvaluate`
-/

import Rv64mc.Table.MultilinearT7c
import Rv64mc.Table.SumT7c
import Rv64mc.Proof.Bytecode.EvaluateT
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BytecodeT7c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env)

/-- `Bytecode::evaluate`'s total contract. -/
theorem bytecodeEvaluate (hd : FieldT.ClmulTable env)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    EvaluateT.specT env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.Evaluate
      Needs.Verifier.Bytecode.Bytecode.Evaluate :=
  EvaluateT.total env _ _ _ Verifier.Bytecode.Bytecode.Evaluate.tmpl_eq Verifier.Bytecode.Bytecode.Evaluate.wf
    (by decide) (by decide) (MultilinearT7c.eqKernel env hd hdiv hnext hend) (SumT7c.eSumBlocks env hd)

end Rv64mc.Table.BytecodeT7c

/-- info: 'Rv64mc.Table.BytecodeT7c.bytecodeEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeT7c.bytecodeEvaluate
