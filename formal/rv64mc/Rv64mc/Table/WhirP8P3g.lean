/-
  Rv64mc.Table.WhirP8P3g

  WHIR weights, functional total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each
  function's functional total theorem at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' total theorems, and the windowed partial contract from it by `ofT`. Left as hypotheses: the environment's
  facts the callees take (`clmul_low`'s table through `base_mul` and `K::inv`, the allocator's two facts).

  ## Main results

  * `subspaceAtFT`, `inducedWeightF`, `inducedWeightW`, `gluedWeightEvaluateF`, `gluedWeightEvaluateW`,
    `evaluateBasisF`, `evaluateBasisW`
-/

import Rv64mc.Table.WhirP8P3f
import Rv64mc.Table.MultilinearT6e
import Rv64mc.Proof.Whir.InducedWeightW
import Rv64mc.Proof.Whir.GluedWeightEvaluateW
import Rv64mc.Proof.Whir.EvaluateBasisW
import Rv64mc.Table.WhirP8P3c
import Rv64mc.Table.DotT2

namespace Rv64mc.Table.WhirP8P3g

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `Subspace::at` (function 79) computes `Model.SubspaceRust.at` into a fresh vector, `SubspaceAtT.PostT` kept. -/
theorem subspaceAtFT (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    InducedWeightW.AtFT env (liftProg fns) Idx.Verifier.Whir.Subspace.At Needs.Verifier.Whir.Subspace.At :=
  InducedWeightW.atFT env _ _ _ Verifier.Whir.Subspace.At.tmpl_eq Verifier.Whir.Subspace.At.wf
    (needB := Needs.Verifier.Field.BaseMul) (needS := Needs.Verifier.Field.Spread)
    (needR := Needs.Verifier.Field.Reduce) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FieldT.baseMul env hd) (FieldT.spread env) (FieldT.reduce env) (RuntimeT.alloc env hnext hend)
    (RuntimeT.handleError env)

/-- `induced_weight` (function 97) computes `Model.inducedWeightRust` into the slot. -/
theorem inducedWeightF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    InducedWeightW.FnT env (liftProg fns) Idx.Verifier.Whir.InducedWeight Needs.Verifier.Whir.InducedWeight :=
  InducedWeightW.total env _ _ _ Verifier.Whir.InducedWeight.tmpl_eq Verifier.Whir.InducedWeight.wf
    (needN := Needs.Verifier.Whir.Subspace.New) (needA := Needs.Verifier.Whir.Subspace.At)
    (needB := Needs.Verifier.Field.BaseMul) (needU := Needs.Verifier.Field.E.AsMul.Mul)
    (by decide) (by decide) (by decide) (by decide) (WhirP8P3f.subspaceNewF env hd hnext hend)
    (subspaceAtFT env hd hnext hend) (FieldT.baseMul env hd) (FieldT.eMul env hd)

/-- **Its windowed partial contract** (`InducedWeight.Pre` with `InducedWeightT.PreT`, post `InducedWeight.Post`). -/
theorem inducedWeightW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    InducedWeightW.specW env (liftProg fns) Idx.Verifier.Whir.InducedWeight Needs.Verifier.Whir.InducedWeight :=
  InducedWeightW.ofT (inducedWeightF env hd hnext hend)

/-- `GluedWeight::evaluate` (function 89) computes `Model.GluedWeightRust.evaluate` into the slot. -/
theorem gluedWeightEvaluateF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    GluedWeightEvaluateW.FnT env (liftProg fns) Idx.Verifier.Whir.GluedWeight.Evaluate
      Needs.Verifier.Whir.GluedWeight.Evaluate :=
  GluedWeightEvaluateW.total env _ _ _ Verifier.Whir.GluedWeight.Evaluate.tmpl_eq
    Verifier.Whir.GluedWeight.Evaluate.wf (by decide) (by decide) (inducedWeightF env hd hnext hend)
    (MultilinearT6e.eqEvalOwn env hd)

/-- **Its windowed partial contract** (`GluedWeightEvaluate.Pre` with `GluedWeightEvaluateT.PreT`, post
    `GluedWeightEvaluate.Post`), with no hypothesis on `induced_weight`. -/
theorem gluedWeightEvaluateW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    GluedWeightEvaluateW.specW env (liftProg fns) Idx.Verifier.Whir.GluedWeight.Evaluate
      Needs.Verifier.Whir.GluedWeight.Evaluate :=
  GluedWeightEvaluateW.ofT (gluedWeightEvaluateF env hd hnext hend)

/-- `verify_stacked_opening`'s closure `evaluate_basis` (function 88) computes `StackedOpening.basisRust`. -/
theorem evaluateBasisF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    EvaluateBasisW.FnT env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisW.total env _ _ _ Verifier.VerifyStackedOpening.Closure1.tmpl_eq
    Verifier.VerifyStackedOpening.Closure1.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (AllocT.reserveE env hnext hend) (RuntimeT.handleError env)
    (WhirP8P3c.stackWeightEvaluateF env hnext hend hd) (DotT2.dotOwn env hd)

/-- **Its windowed partial contract** (`StackedOpening.BasisPre` with `EvaluateBasisT.PreT`, post
    `StackedOpening.BasisPost`). -/
theorem evaluateBasisW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    EvaluateBasisW.specW env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisW.ofT (evaluateBasisF env hd hnext hend)

end Rv64mc.Table.WhirP8P3g

/-- info: 'Rv64mc.Table.WhirP8P3g.subspaceAtFT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.subspaceAtFT

/-- info: 'Rv64mc.Table.WhirP8P3g.inducedWeightF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.inducedWeightF

/-- info: 'Rv64mc.Table.WhirP8P3g.inducedWeightW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.inducedWeightW

/-- info: 'Rv64mc.Table.WhirP8P3g.gluedWeightEvaluateF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.gluedWeightEvaluateF

/-- info: 'Rv64mc.Table.WhirP8P3g.gluedWeightEvaluateW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.gluedWeightEvaluateW

/-- info: 'Rv64mc.Table.WhirP8P3g.evaluateBasisF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.evaluateBasisF

/-- info: 'Rv64mc.Table.WhirP8P3g.evaluateBasisW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3g.evaluateBasisW
