/-
  Rv64mc.Proof.WalkB.VerifyExecution

  `verify_execution` (214) is a tail call of `walk` (42), so it has `walk`'s no-abort contract `WalkB.specB` (`totalB`):
  none of `PreB` reads `t1`, which the call writes (`WalkT.VerifyExecutionT.tail_totalS` with no stopping set).

  ## Main results

  * `totalB`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.VerifyExecutionT

namespace Rv64mc.Proof.WalkB.VerifyExecution

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Runtime

variable {env : Env}

/-- **`verify_execution` never aborts**, with `walk`'s contract. -/
theorem totalB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.VerifyExecution.Link)
    (hp : p[i]? = some (Gen.Verifier.VerifyExecution.tmpl L)) (hL : L.WF p) {need : Nat}
    (hwalk : specB env p L.walk.idx need) : specB env p i need :=
  WalkT.VerifyExecutionT.tail_totalS hp rfl hL.walk hL.s0 hwalk
    (fun _ _ h => ⟨⟨h.1.wS, h.1.aS, h.1.hS, h.1.bc, h.1.wI, h.1.oI, h.1.pT, h.1.pO, h.1.pM⟩,
      ⟨h.2.st, h.2.bc, h.2.pos, h.2.fit⟩⟩)
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h => h)

end Rv64mc.Proof.WalkB.VerifyExecution

/-- info: 'Rv64mc.Proof.WalkB.VerifyExecution.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.VerifyExecution.totalB
