/-
  Rv64mcFaithful.ProofF.Keccak.Open.Fail

  **`openFail` is a failure of the Model** (review of K2's statements, round 2, R2-1): `OpenC`'s exact stop turns
  into `Model.openRust`'s `none`, and its `some` post implies `¬ openFail`. Kernel-checked in the review
  (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `openFail_none`
  * `openRust_ground0`: no ground left after `open` (review of `VerifyKeccakC`, M1)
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

theorem openRust_ground0 {shape : Model.KeccakShape} {c : KeccakClaim} {first count : Nat} {v : E}
    {r : List E × List E × E} {t t' : Model.TState} (h0 : Ground0 t)
    (h : (Model.openRust shape c first count v).run t = some (r, t')) : Ground0 t' := by
  unfold Model.openRust at h
  obtain ⟨⟨_, _⟩, _, h1, h⟩ := bind_some_inv h
  simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ sumcheck_ground0 h0 h1

/-- info: 'Rv64mc.ProofF.Keccak.Open.openRust_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openRust_ground0

end Rv64mc.ProofF.Keccak.Open
