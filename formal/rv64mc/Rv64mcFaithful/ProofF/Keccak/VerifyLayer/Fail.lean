/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Fail

  **`vlFail` is a failure of the Model** (review of K2's statements, round 2, R2-1): `VerifyLayerC`'s exact stop
  `a0 = 2 ∧ (¬ Room ∨ vlFail)` turns into `Model.verifyLayerRust`'s `none`, and its `some` post implies `¬ vlFail`.
  Kernel-checked in the review (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `vlFail_none`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

theorem vlFail_none {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t : Model.TState}
    (h : vlFail shape step c t) : (Model.verifyLayerRust shape step c).run t = none := by
  unfold Model.verifyLayerRust
  rcases h with h | ⟨product, t1, h1, t2, h2, h⟩
  · simp only [StateT.run_bind, nextScalarsFail_none _ _ h, Option.bind_eq_bind, Option.bind_none]
  have h2' := h2; unfold vlCheck1 at h2'
  simp only [StateT.run_bind, h1, Option.bind_eq_bind, Option.bind_some, h2']
  rcases h with h | ⟨t3, h3, s, t4, h4, h⟩
  · simp only [grindFail_none h, Option.bind_none]
  simp only [h3, Option.bind_some, h4]
  simp only [Model.TM.sumcheck] at *
  rcases h with h | ⟨point, v1, t5, h5, h⟩
  · simp only [sumcheckFail_none _ _ _ h, Option.bind_none]
  simp only [h5, Option.bind_some]
  rcases h with h | ⟨localPt, v2, t6, h6, h⟩
  · simp only [sumcheckFail_none _ _ _ h, Option.bind_none]
  simp only [h6, Option.bind_some]
  rcases h with h | ⟨ts, t7, h7, t8, h8, h⟩
  · simp only [nextScalarsFail_none _ _ h, Option.bind_none]
  have h8' := h8; unfold vlCheck2 at h8'
  simp only [h7, Option.bind_some, h8', grindFail_none h, Option.bind_none]

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.vlFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vlFail_none

end Rv64mc.ProofF.Keccak.VerifyLayer
