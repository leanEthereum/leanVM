/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Fail

  **`vlFail` is a failure of the Model** (review of K2's statements, round 2, R2-1): `VerifyLayerC`'s exact stop
  `a0 = 2 ∧ (¬ Room ∨ vlFail)` turns into `Model.verifyLayerRust`'s `none`, and its `some` post implies `¬ vlFail`.
  Kernel-checked in the review (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `vlFail_none`
  * `not_vlFail`, `verifyLayer_ground0`: no panic where the sponge holds no ground, and none left after a layer
    (review of `VerifyKeccakC`, M1)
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


theorem vlCheck1_state {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {product : List E}
    {t t' : Model.TState} (h : (vlCheck1 shape step c product).run t = some ((), t')) : t' = t :=
  whenChecked_state (fun _ _ h ↦ require_state h) h

theorem vlCheck2_state {c : KeccakClaim} {kappa : E} {localPt : List E} {value : E} {ts : List E}
    {t t' : Model.TState} (h : (vlCheck2 c kappa localPt value ts).run t = some ((), t')) : t' = t :=
  whenChecked_state (fun _ _ h ↦ by
    obtain ⟨_, _, h3, h⟩ := bind_some_inv h
    exact (require_state h).trans (ofOption_state h3)) h

theorem not_vlFail {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t : Model.TState}
    (h0 : Ground0 t) : ¬ vlFail shape step c t := by
  rintro (h | ⟨product, t₁, h1, t₂, h2, h⟩)
  · exact not_nextScalarsFail h0 h
  have g2 : Ground0 t₂ := vlCheck1_state h2 ▸ nextScalars_ground0 h0 h1
  rcases h with h | ⟨t₃, h3, s, t₄, h4, h⟩
  · exact not_grindFail g2 h
  have g4 := sample_ground0 h4
  rcases h with h | ⟨point, v₁, t₅, h5, h⟩
  · exact not_sumcheckFail g4 h
  have g5 : Ground0 t₅ := sumcheck_ground0 g4 h5
  rcases h with h | ⟨localPt, v₂, t₆, h6, h⟩
  · exact not_sumcheckFail g5 h
  have g6 : Ground0 t₆ := sumcheck_ground0 g5 h6
  rcases h with h | ⟨ts, t₇, h7, t₈, h8, h⟩
  · exact not_nextScalarsFail g6 h
  exact not_grindFail (vlCheck2_state h8 ▸ nextScalars_ground0 g6 h7) h

theorem verifyLayer_ground0 {shape : Model.KeccakShape} {step : Nat} {c c' : KeccakClaim} {t t' : Model.TState}
    (h : (Model.verifyLayerRust shape step c).run t = some (c', t')) : Ground0 t' := by
  unfold Model.verifyLayerRust at h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨⟨_, _⟩, _, -, h⟩ := bind_some_inv h
  obtain ⟨⟨_, _⟩, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, -, h⟩ := bind_some_inv h
  obtain ⟨_, _, hs, h⟩ := bind_some_inv h
  obtain ⟨_, _, ho, h⟩ := bind_some_inv h
  simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ ofOption_state ho ▸ sample_ground0 hs

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.vlFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vlFail_none

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.not_vlFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_vlFail

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.verifyLayer_ground0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyLayer_ground0

end Rv64mc.ProofF.Keccak.VerifyLayer
