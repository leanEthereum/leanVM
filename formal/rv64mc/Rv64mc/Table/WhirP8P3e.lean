/-
  Rv64mc.Table.WhirP8P3e

  WHIR functions, functional total contracts and windowed partial contracts at the image (`liftProg Gen.fns`): each
  function's functional total theorem at its index with the generated link, the stack `Gen.Needs` gives and its
  callees' total theorems, and the windowed partial contract from it by `ofT`. Left as hypotheses: the environment's
  facts the callees take (`clmul_low`'s table through `base_mul`, the allocator's two facts).

  ## Main results

  * `novelBasisF`, `novelBasisW`, `novelEvalF`, `novelEvalW`
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.FieldT
import Rv64mc.Table.AllocT
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.FieldP8P3
import Rv64mc.Proof.Whir.NovelBasisW
import Rv64mc.Proof.Whir.NovelEvalW
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.WhirP8P3e

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env)

/-- `novel_basis` (function 116) computes `Model.novelBasisRust` into a fresh vector. -/
theorem novelBasisF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    NovelBasisW.FnT env (liftProg fns) Idx.Verifier.Whir.NovelBasis Needs.Verifier.Whir.NovelBasis :=
  NovelBasisW.total env _ _ _ Verifier.Whir.NovelBasis.tmpl_eq Verifier.Whir.NovelBasis.wf
    (needR := Needs.Alloc.Vec.VecK.Reserve) (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc)
    (needH := Needs.Alloc.RawVec.HandleError) (needB := Needs.Verifier.Field.BaseMul) (needM := Needs.Memcpy)
    (needP := Needs.Core.Panicking.PanicNounwindFmt) (needQ := Needs.Core.Panicking.PanicFmt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AllocT.reserveK env hnext hend) (RuntimeT.alloc env hnext hend) (RuntimeT.handleError env)
    (FieldT.baseMul env hd) (CopyUseT.memcpy env) (RuntimeT.panicNounwindFmt env) (RuntimeT.panicFmt env)

/-- **Its windowed partial contract** (`Subspace.BasisPost` with `NovelBasisT.PreT` and `PostT`). -/
theorem novelBasisW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    NovelBasisW.specW env (liftProg fns) Idx.Verifier.Whir.NovelBasis Needs.Verifier.Whir.NovelBasis :=
  NovelBasisW.ofT (novelBasisF env hd hnext hend)

/-- `novel_eval` (function 80) computes `Model.novelEvalRust`. -/
theorem novelEvalF (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    NovelEvalW.FnT env (liftProg fns) Idx.Verifier.Whir.NovelEval Needs.Verifier.Whir.NovelEval :=
  NovelEvalW.total env _ _ _ Verifier.Whir.NovelEval.tmpl_eq Verifier.Whir.NovelEval.wf (by decide) (by decide)
    (novelBasisF env hd hnext hend) (FieldP8P3.eSumNovelF env hd)

/-- **Its windowed partial contract** (`Subspace.EvalPost` with `NovelEvalT.PreT`). -/
theorem novelEvalW (hd : FieldT.ClmulTable env)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    NovelEvalW.specW env (liftProg fns) Idx.Verifier.Whir.NovelEval Needs.Verifier.Whir.NovelEval :=
  NovelEvalW.ofT (novelEvalF env hd hnext hend)

end Rv64mc.Table.WhirP8P3e

/-- info: 'Rv64mc.Table.WhirP8P3e.novelBasisF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3e.novelBasisF

/-- info: 'Rv64mc.Table.WhirP8P3e.novelBasisW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3e.novelBasisW

/-- info: 'Rv64mc.Table.WhirP8P3e.novelEvalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3e.novelEvalF

/-- info: 'Rv64mc.Table.WhirP8P3e.novelEvalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3e.novelEvalW
