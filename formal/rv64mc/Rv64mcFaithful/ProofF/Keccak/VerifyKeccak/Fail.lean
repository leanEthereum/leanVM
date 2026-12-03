/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Fail

  **`vkFail` is a failure of the Model**: `VerifyKeccakC`'s exact stop `a0 = 2 ∧ (¬ Room ∨ vkFail)` turns into
  `Model.verifyKeccakRust`'s `none`, and its `some` post implies `¬ vkFail` (`WFcommon.md` section 3, R1-2).

  ## Main results

  * `layersFail_none`, `inputsFail_none`, `bodyFail_none`, `vkFail_none`
  * `not_vkFail`: at `depth = 12` no state panics (review of `VerifyKeccakC`, M1): `grind_check`'s bits are
    `grinding_bits(1 + 5) = 0`, the lanes' samples leave no ground, and from there on every transcript call keeps
    none at its absorbs (`Shared.Ground0`), so `VerifyKeccakC` stops only without `Room`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Fail
import Rv64mcFaithful.ProofF.Keccak.Open.Fail

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

theorem layersFail_none {shape : Model.KeccakShape} : ∀ (steps : List Nat) (c : KeccakClaim) (t : Model.TState),
    layersFail shape steps c t →
      (steps.foldlM (fun c s ↦ Model.verifyLayerRust shape s c) c).run t = none
  | [], _, _, h => h.elim
  | s :: ss, c, t, h => by
    rcases h with h | ⟨c', t', h1, h2⟩
    · simp [List.foldlM_cons, StateT.run_bind, VerifyLayer.vlFail_none h]
    · simp [List.foldlM_cons, StateT.run_bind, h1, layersFail_none ss c' t' h2]

theorem openFail_none' {shape : Model.KeccakShape} {c : KeccakClaim} {first count : Nat} {v : E}
    {t : Model.TState} (h : vkOpenFail shape v t) : (Model.openRust shape c first count v).run t = none := by
  have := sumcheckFail_none _ _ _ h
  simp [Model.openRust, Model.TM.sumcheck, this]

theorem inputsFail_none {β : Type} {shape : Model.KeccakShape} {claim : KeccakClaim} {t : Model.TState}
    {g : List E × E → List E × List E × E → List E → Model.TM β} (h : vkInputsFail shape claim t) :
    (Model.TM.sumcheck claim.value 3 (List.replicate 4 none) >>= fun x ↦
      Model.openRust shape claim 0 shape.segments x.2 >>= fun y ↦ Model.TM.nextScalars 64 >>= g x y).run t =
      none := by
  rcases h with h | ⟨low, v, t₁, h1, h | ⟨r, t₂, h2, h3⟩⟩
  · exact bind_none (sumcheck_none h)
  · exact bind_some h1 (bind_none (openFail_none' h))
  · exact bind_some h1 (bind_some h2 (bind_none (nextScalarsFail_none _ _ h3)))

theorem bodyFail_none {β : Type} {shape : Model.KeccakShape} {first : KeccakClaim} {c : E} {t : Model.TState}
    {k : KeccakClaim → Model.TM β} (hk : ∀ claim t', vkTailFail shape first claim c t' → (k claim).run t' = none)
    (h : vkBodyFail shape first c t) :
    (Model.verifyLayerRust shape 0 first >>= fun claim ↦
      (List.range' 1 (shape.depth - 1)).foldlM (fun claim step ↦ Model.verifyLayerRust shape step claim) claim >>=
        k).run t = none := by
  rcases h with h | ⟨claim, t', h1, h2⟩
  · have := layersFail_none _ _ _ h
    rw [List.foldlM_cons] at this
    exact bind_bind_none this
  · rw [List.foldlM_cons] at h1
    exact bind_bind_some h1 (hk _ _ h2)

theorem vkFail_none {shape : Model.KeccakShape} {inst output : List E} {t : Model.TState}
    (h : vkFail shape inst output t) : (Model.verifyKeccakRust shape inst output).run t = none := by
  obtain ⟨hreq, h⟩ := h
  unfold Model.verifyKeccakRust
  refine bind_some (a := ()) (t' := t) (by simp [Model.TM.require, StateT.run, hreq]) ?_
  dsimp only
  rcases h with h | ⟨t₁, h1, segment, t₂, h2, lanePt, t₃, h3, d, hd, h⟩
  · exact bind_none (grindFail_none h)
  refine bind_some h1 (bind_some h2 (bind_some h3 (bind_some (a := d) (t' := t₃)
    (by simp [Model.TM.ofOption, hd, StateT.run, pure, StateT.pure]) ?_)))
  by_cases hs : 1 < shape.segments
  · simp only [hs, ↓reduceIte] at h ⊢
    rcases h with h | ⟨c, t₄, hc, h⟩
    · exact bind_none (nextScalarFail_none h)
    refine bind_some hc (bodyFail_none (fun claim t' ht ↦ ?_) h)
    simp only [vkTailFail, hs, ↓reduceIte] at ht
    rcases ht with ht | ⟨r, t₅, h5, ht | ⟨w, t₆, h6, t₇, h7, ht⟩⟩
    · exact bind_none (openFail_none' ht)
    · exact bind_some h5 (bind_none (nextScalarFail_none ht))
    · refine bind_some h5 (bind_some h6 (bind_some h7 ?_))
      simp only [pure_bind]
      exact inputsFail_none ht
  · simp only [hs, ↓reduceIte] at h ⊢
    simp only [pure_bind]
    refine bodyFail_none (fun claim t' ht ↦ ?_) h
    simp only [vkTailFail, hs, ↓reduceIte] at ht
    exact inputsFail_none ht

theorem not_layersFail {shape : Model.KeccakShape} : ∀ (steps : List Nat) (c : KeccakClaim) (t : Model.TState),
    Ground0 t → ¬ layersFail shape steps c t
  | [], _, _, _, h => h
  | s :: ss, c, t, h0, h => by
    rcases h with h | ⟨c', t', h1, h2⟩
    · exact VerifyLayer.not_vlFail h0 h
    · exact not_layersFail ss c' t' (VerifyLayer.verifyLayer_ground0 h1) h2

theorem layers_ground0 {shape : Model.KeccakShape} : ∀ (steps : List Nat) (c c' : KeccakClaim) (t t' : Model.TState),
    Ground0 t → (steps.foldlM (fun c s ↦ Model.verifyLayerRust shape s c) c).run t = some (c', t') → Ground0 t'
  | [], _, _, _, _, h0, h => by
    simp only [List.foldlM_nil, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ h0
  | s :: ss, c, c', t, t', _, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨c₁, t₁, h1, h⟩ := bind_some_inv h
    exact layers_ground0 ss c₁ c' t₁ t' (VerifyLayer.verifyLayer_ground0 h1) h

theorem not_vkInputsFail {shape : Model.KeccakShape} {claim : KeccakClaim} {t : Model.TState} (h0 : Ground0 t) :
    ¬ vkInputsFail shape claim t := by
  rintro (h | ⟨low, v, t₁, h1, h | ⟨r, t₂, h2, h⟩⟩)
  · exact not_sumcheckFail h0 h
  · exact not_sumcheckFail (sumcheck_ground0 h0 h1) h
  · exact not_nextScalarsFail (Open.openRust_ground0 (sumcheck_ground0 h0 h1) h2) h

theorem not_vkBodyFail {shape : Model.KeccakShape} {first : KeccakClaim} {c : E} {t : Model.TState}
    (h0 : Ground0 t) : ¬ vkBodyFail shape first c t := by
  rintro (h | ⟨claim, t', h1, h⟩)
  · exact not_layersFail _ _ _ h0 h
  have g := layers_ground0 _ _ _ _ _ h0 h1
  unfold vkTailFail at h
  split_ifs at h
  · rcases h with h | ⟨r, t₁, h1, h | ⟨w, t₂, h2, t₃, h3, h⟩⟩
    · exact not_sumcheckFail g h
    · exact not_nextScalarFail (Open.openRust_ground0 g h1) h
    · exact not_vkInputsFail (whenChecked_state (fun _ _ h ↦ require_state h) h3 ▸ nextScalar_ground0 h2) h
  · exact not_vkInputsFail g h

/-- **At `depth = 12`, `verify_keccak` never panics**: `vkFail` holds for no state. -/
theorem not_vkFail {shape : Model.KeccakShape} {inst output : List E} {t : Model.TState} (hd : shape.depth = 12) :
    ¬ vkFail shape inst output t := by
  have hs : shape.segments = 2 := by
    simp only [Model.KeccakShape.segments, hd]
    decide
  rintro ⟨-, h | ⟨t₁, h1, segment, t₂, h2, lanePt, t₃, h3, d, hd', h⟩⟩
  · exact h.1 (by rw [hs]; decide)
  have g3 : Ground0 t₃ := samples_succ_ground0 h3
  split_ifs at h
  · rcases h with h | ⟨c, t₄, h4, h⟩
    · exact not_nextScalarFail g3 h
    · exact not_vkBodyFail (nextScalar_ground0 h4) h
  · exact not_vkBodyFail g3 h

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.vkFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vkFail_none

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.not_vkFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_vkFail

end Rv64mc.ProofF.Keccak.VerifyKeccak
