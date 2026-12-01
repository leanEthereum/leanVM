/-
  Rv64mc.Table.WhirP8P3b

  WHIR leaves with in-place buffers, functional total contracts and windowed partial contracts at the image
  (`liftProg Gen.fns`): each function's functional total theorem at its index with the generated link, the stack
  `Gen.Needs` gives and its callees' total theorems, and the windowed partial contract from it by `ofT`. Left as
  hypotheses: the environment's facts the callees take.

  ## Main results

  * `foldRowF`, `foldRowW`, `ringWeightF`, `ringWeightW`, `ringWeightEvaluateF`, `ringWeightEvaluateW`
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Whir.FoldRowW
import Rv64mc.Proof.Whir.RingWeightEvaluateW
import Rv64mc.Gen.Link.Verifier.RingSwitch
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

/-- `ring_weight` (function 103) computes `Model.ringWeightRust`. -/
theorem ringWeightF (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    RingWeightW.FnT env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight Needs.Verifier.RingSwitch.RingWeight :=
  RingWeightW.total env _ _ _ Verifier.RingSwitch.RingWeight.tmpl_eq Verifier.RingSwitch.RingWeight.wf (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (RuntimeT.handleError env) (CopyUseT.memcpy env) (FieldT.eMul env hd) (FieldT.eSquare env)
    (RuntimeT.assertFailedUsizeUsize env)

/-- **Its windowed partial contract.** -/
theorem ringWeightW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    RingWeightW.specW env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight Needs.Verifier.RingSwitch.RingWeight :=
  RingWeightW.ofT (ringWeightF env hnext hend hd)

/-- `RingWeight::evaluate` (function 100) computes `Model.RingWeightRust.evaluate`. -/
theorem ringWeightEvaluateF (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    RingWeightEvaluateW.FnT env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight.Evaluate
      Needs.Verifier.RingSwitch.RingWeight.Evaluate :=
  RingWeightEvaluateW.total env _ _ _ Verifier.RingSwitch.RingWeight.Evaluate.tmpl_eq
    Verifier.RingSwitch.RingWeight.Evaluate.wf (by decide) (ringWeightF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem ringWeightEvaluateW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    RingWeightEvaluateW.specW env (liftProg fns) Idx.Verifier.RingSwitch.RingWeight.Evaluate
      Needs.Verifier.RingSwitch.RingWeight.Evaluate :=
  RingWeightEvaluateW.ofT (ringWeightEvaluateF env hnext hend hd)

end Rv64mc.Table.WhirP8P3b

/-- info: 'Rv64mc.Table.WhirP8P3b.foldRowF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.foldRowF

/-- info: 'Rv64mc.Table.WhirP8P3b.foldRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.foldRowW

/-- info: 'Rv64mc.Table.WhirP8P3b.ringWeightF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.ringWeightF

/-- info: 'Rv64mc.Table.WhirP8P3b.ringWeightW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.ringWeightW

/-- info: 'Rv64mc.Table.WhirP8P3b.ringWeightEvaluateF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.ringWeightEvaluateF

/-- info: 'Rv64mc.Table.WhirP8P3b.ringWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3b.ringWeightEvaluateW
