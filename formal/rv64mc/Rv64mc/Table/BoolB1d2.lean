/-
  Rv64mc.Table.BoolB1d2

  `MainSpecB`'s second contracts of wave 8's track B1d, batch 2 (`Bytecode::evaluate` and its sums) at the image
  (`liftProg Gen.fns`), each over every `env` with environment facts that do not read the heap's end:

  * `eSumBlockB`: the block value (24) with no abort on positions below the weights' length, over
    `BoolB1d.eSumU16B`.
  * `eSumBlocksB`: the sum over the blocks (23) with no abort on the same bound for every block, over `eSumBlockB`.
  * `bytecodeEvaluateB`, `bytecodeEvaluateW`: `Bytecode::evaluate` (161) with no abort under `Fits` of
    `EvaluateB.evBudget`, over `BoolB1bI.eqKernelW`; with its `within` corollary (`HoldsT.within`), its heap use.

  Neither sum allocates, and their one caller allocates nothing after them, so they get no `within` corollary. What
  remains is `NEXT`'s data reference (`hnext`), the clmul table (`hd`) and `Scaled::new`'s divisor (`hdiv`), as at
  the callers.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1d
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.FieldT
import Rv64mc.Proof.Bytecode.EvaluateB
import Rv64mc.Gen.Link.Verifier.Field.E
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BoolB1d2

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Field Rv64mc.Proof.Bytecode

variable (env : Env)

theorem eSumBlockB (hd : FieldT.ClmulTable env) :
    ESumBlockB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813
      Needs.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813 :=
  ESumBlockB.total env _ _ _ Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813.tmpl_eq
    Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813.wf (by decide) (by decide) (BoolB1d.eSumU16B env)
    (FieldT.baseMul env hd)

theorem eSumBlocksB (hd : FieldT.ClmulTable env) :
    ESumBlocksB.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957
      Needs.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 :=
  ESumBlocksB.total env _ _ _ Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.tmpl_eq
    Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957.wf (by decide) (by decide) (eSumBlockB env hd)
    (FieldT.eMul env hd)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hd : FieldT.ClmulTable env)
include hnext hdiv hd

theorem bytecodeEvaluateB :
    EvaluateB.specB env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.Evaluate
      Needs.Verifier.Bytecode.Bytecode.Evaluate :=
  EvaluateB.total env _ _ _ Verifier.Bytecode.Bytecode.Evaluate.tmpl_eq Verifier.Bytecode.Bytecode.Evaluate.wf
    (by decide) (by decide) (BoolB1bI.eqKernelW env hnext hdiv hd) (eSumBlocksB env hd)

theorem bytecodeEvaluateW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.Bytecode.Evaluate Needs.Verifier.Bytecode.Bytecode.Evaluate
      (EvaluateB.PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + EvaluateB.evBudget regs m)
      (Spec.Whir.SretOut 24) :=
  HoldsT.within (Pre := EvaluateB.PreB) (bytecodeEvaluateB env hnext hdiv hd)
    (fun hE => bytecodeEvaluateB (env.lowerHeap hE) hnext hdiv hd) fun _ _ _ _ _ h hE => EvaluateB.preB_lower h hE

end

end Rv64mc.Table.BoolB1d2

/-- info: 'Rv64mc.Table.BoolB1d2.eSumBlockB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d2.eSumBlockB

/-- info: 'Rv64mc.Table.BoolB1d2.eSumBlocksB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d2.eSumBlocksB

/-- info: 'Rv64mc.Table.BoolB1d2.bytecodeEvaluateB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d2.bytecodeEvaluateB

/-- info: 'Rv64mc.Table.BoolB1d2.bytecodeEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d2.bytecodeEvaluateW
