/-
  Rv64mc.Table.WhirP8P3c

  WHIR leaves, functional total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each
  function's functional total theorem at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' total theorems, and the windowed partial contract from it by `ofT`. Left as hypotheses: the environment's
  facts the callees take.

  ## Main results

  * `stackWeightEvaluateF`, `stackWeightEvaluateW`, `subspaceAtF`, `subspaceAtW`
-/

import Rv64mc.Table.WhirP8P3b
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Whir.StackWeightEvaluateW
import Rv64mc.Proof.Whir.SubspaceAtW
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.WhirP8P3c

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `StackWeight::evaluate` (function 99) computes `Model.StackWeightRust.evaluate`. -/
theorem stackWeightEvaluateF (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    StackWeightEvaluateW.FnT env (liftProg fns) Idx.Verifier.StackWeight.Evaluate
      Needs.Verifier.StackWeight.Evaluate :=
  StackWeightEvaluateW.total env _ _ _ Verifier.StackWeight.Evaluate.tmpl_eq Verifier.StackWeight.Evaluate.wf
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (WhirP8P3b.ringWeightEvaluateF env hnext hend hd) (MultilinearT6e.eqEvalOwn env hd)
    (MultilinearT6e.eqAbove env hd hnext hend) (FieldT.eMul env hd) (RuntimeT.sliceIndexFail env)

/-- **Its windowed partial contract.** -/
theorem stackWeightEvaluateW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    StackWeightEvaluateW.specW env (liftProg fns) Idx.Verifier.StackWeight.Evaluate
      Needs.Verifier.StackWeight.Evaluate :=
  StackWeightEvaluateW.ofT (stackWeightEvaluateF env hnext hend hd)

/-- `Subspace::at` (function 79) computes `Model.SubspaceRust.at` into a fresh vector. -/
theorem subspaceAtF (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    SubspaceAtW.FnT env (liftProg fns) Idx.Verifier.Whir.Subspace.At Needs.Verifier.Whir.Subspace.At :=
  SubspaceAtW.total env _ _ _ Verifier.Whir.Subspace.At.tmpl_eq Verifier.Whir.Subspace.At.wf
    (needB := Needs.Verifier.Field.BaseMul) (needS := Needs.Verifier.Field.Spread)
    (needR := Needs.Verifier.Field.Reduce) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FieldT.baseMul env hd) (FieldT.spread env) (FieldT.reduce env) (RuntimeT.alloc env hnext hend)
    (RuntimeT.handleError env)

/-- **Its windowed partial contract** (`Subspace.atSpec`'s with `SubspaceAtT.PreT`). -/
theorem subspaceAtW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable env) :
    SubspaceAtW.specW env (liftProg fns) Idx.Verifier.Whir.Subspace.At Needs.Verifier.Whir.Subspace.At :=
  SubspaceAtW.ofT (subspaceAtF env hnext hend hd)

end Rv64mc.Table.WhirP8P3c

/-- info: 'Rv64mc.Table.WhirP8P3c.stackWeightEvaluateF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3c.stackWeightEvaluateF

/-- info: 'Rv64mc.Table.WhirP8P3c.stackWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3c.stackWeightEvaluateW

/-- info: 'Rv64mc.Table.WhirP8P3c.subspaceAtF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3c.subspaceAtF

/-- info: 'Rv64mc.Table.WhirP8P3c.subspaceAtW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3c.subspaceAtW
