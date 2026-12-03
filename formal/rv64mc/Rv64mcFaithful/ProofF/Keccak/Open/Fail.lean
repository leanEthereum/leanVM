/-
  Rv64mcFaithful.ProofF.Keccak.Open.Fail

  **`openFail` is a failure of the Model** (review of K2's statements, round 2, R2-1): `OpenC`'s exact stop turns
  into `Model.openRust`'s `none`, and its `some` post implies `¬ openFail`. Kernel-checked in the review
  (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `openFail_none`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

theorem openFail_none {t : Model.TState} {v : E} {regs : Reg → Word} {c : KeccakClaim} {first count : Nat}
    (h : openFail t v regs) : (Model.openRust (shapeOf regs) c first count v).run t = none := by
  have := sumcheckFail_none _ _ _ h
  simp [Model.openRust, Model.TM.sumcheck, this]

/-- info: 'Rv64mc.ProofF.Keccak.Open.openFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openFail_none

end Rv64mc.ProofF.Keccak.Open
