/-
  Rv64mc.Table.BytecodeP8P3p

  Wave 8, track P3p: `Bytecode::evaluate` (function 161) at the image (`liftProg Gen.fns`) writes
  `Model.evaluateRust bc pt` at its slot (`Spec.Bytecode.Evaluate.Post`, both the `Ok` and the `Err` case), total
  (`bytecodeEvaluateF`) and windowed (`bytecodeEvaluateW`), over `eq_kernel`'s functional contract
  (`MultilinearP8P2l.eqKernelF`) and the blocks' sum's (`FieldP8P3o.eSumBlocksF`). Left as hypotheses, environment
  facts: the clmul table, `Scaled::new`'s word and the allocator's two facts.

  ## Main results

  * `bytecodeEvaluateF`, `bytecodeEvaluateW`
-/

import Rv64mc.Table.MultilinearP8P2l
import Rv64mc.Table.FieldP8P3o
import Rv64mc.Proof.Bytecode.EvaluateW
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BytecodeP8P3p

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hdiv hnext hend

/-- **`Bytecode::evaluate` at the image, functional and total** (function 161). -/
theorem bytecodeEvaluateF :
    EvaluateW.FnT env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.Evaluate
      Needs.Verifier.Bytecode.Bytecode.Evaluate :=
  EvaluateW.total env _ _ _ Verifier.Bytecode.Bytecode.Evaluate.tmpl_eq Verifier.Bytecode.Bytecode.Evaluate.wf
    (by decide) (by decide) (MultilinearP8P2l.eqKernelF env hd hdiv hnext hend) (FieldP8P3o.eSumBlocksF env hd)

/-- **The same, windowed and partial.** -/
theorem bytecodeEvaluateW :
    EvaluateW.specW env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.Evaluate
      Needs.Verifier.Bytecode.Bytecode.Evaluate :=
  EvaluateW.ofT (bytecodeEvaluateF env hd hdiv hnext hend)

end Rv64mc.Table.BytecodeP8P3p

/-- info: 'Rv64mc.Table.BytecodeP8P3p.bytecodeEvaluateF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3p.bytecodeEvaluateF

/-- info: 'Rv64mc.Table.BytecodeP8P3p.bytecodeEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BytecodeP8P3p.bytecodeEvaluateW
