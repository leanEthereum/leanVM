/-
  Rv64mc.Table.WhirT7b

  Wave 7's WHIR total contracts at the image (`liftProg Gen.fns`), next to `WhirT6f.lean`: each function's total
  theorem at its index, with the generated link, the stack `Gen.Needs` gives (a caller's bound over its callee's by
  `decide`), and its callees' total theorems. Left as hypotheses: the carry-less multiplication table
  (`FieldT.ClmulTable`) and the allocator's two facts (`NEXT`'s data reference and the heap's end), environment facts.

  ## Main results

  * `gluedWeightEvaluate`, `stackWeightEvaluate`
-/

import Rv64mc.Table.WhirT6f
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Whir.GluedWeightEvaluateT
import Rv64mc.Proof.Whir.StackWeightEvaluateT
import Rv64mc.Table.WhirT2

namespace Rv64mc.Table.WhirT7b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Whir

variable (env : Env)

/-- **`GluedWeight::evaluate` at the image**, its safety contract. -/
theorem gluedWeightEvaluate (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    GluedWeightEvaluateT.specT env (liftProg fns) Idx.Verifier.Whir.GluedWeight.Evaluate
      Needs.Verifier.Whir.GluedWeight.Evaluate :=
  GluedWeightEvaluateT.total env _ _ _ Verifier.Whir.GluedWeight.Evaluate.tmpl_eq
    Verifier.Whir.GluedWeight.Evaluate.wf (by decide) (by decide) (WhirT6f.inducedWeight env hd hnext hend)
    (MultilinearT6e.eqEvalOwn env hd)

/-- **`StackWeight::evaluate` at the image**, its safety contract. -/
theorem stackWeightEvaluate (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    StackWeightEvaluateT.specT env (liftProg fns) Idx.Verifier.StackWeight.Evaluate
      Needs.Verifier.StackWeight.Evaluate :=
  StackWeightEvaluateT.total env _ _ _ Verifier.StackWeight.Evaluate.tmpl_eq Verifier.StackWeight.Evaluate.wf
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (WhirT2.ringWeightEvaluate env hnext hend hd)
    (MultilinearT6e.eqEvalOwn env hd) (MultilinearT6e.eqAbove env hd hnext hend) (FieldT.eMul env hd)
    (RuntimeT.sliceIndexFail env)

end Rv64mc.Table.WhirT7b

/-- info: 'Rv64mc.Table.WhirT7b.gluedWeightEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirT7b.gluedWeightEvaluate

/-- info: 'Rv64mc.Table.WhirT7b.stackWeightEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirT7b.stackWeightEvaluate
