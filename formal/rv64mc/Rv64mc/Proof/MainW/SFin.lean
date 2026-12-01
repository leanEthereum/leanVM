/-
  Rv64mc.Proof.MainW.SFin

  What `main`'s functional proof reads of `verify_execution`'s result at label 254 (`resultOkAt_iff`): `Ok` exactly
  where its first word is not the `Err` niche. The part `SFinW` itself is proved where `walk`'s functional contract can
  be called: on an input of fewer than `maxInputWords` words that decodes by `Proof/MainWR/SFin.lean` (over the combined
  cuts, which carry `walk`'s `CtxB`), on one that does not decode by `Proof/MainWR/SFinN.lean`.

  ## Main results

  * `resultOkAt_iff`
-/

import Rv64mc.Proof.MainW.SFinPre
import Rv64mc.Core.HoldsTOfHolds

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The result is `Ok` exactly where its first word is not the `Err` niche. -/
theorem resultOkAt_iff {M : MachineState} {a : Word} :
    Spec.Walk.ResultOkAt M a ↔ M.getMem a ≠ BitVec.ofNat 64 Layouts.ResultSummary.Err.tag := by
  unfold Spec.Walk.ResultOkAt
  rw [show a + BitVec.ofNat 64 Layouts.ResultSummary.tagOffset = a from BitVec.add_zero a]

end Rv64mc.Proof.MainW
