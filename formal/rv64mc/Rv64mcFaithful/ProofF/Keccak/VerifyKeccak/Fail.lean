/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Fail

  **`vkFail` is a failure of the Model**: `VerifyKeccakC`'s exact stop `a0 = 2 ∧ (¬ Room ∨ vkFail)` turns into
  `Model.verifyKeccakRust`'s `none`, and its `some` post implies `¬ vkFail` (`WFcommon.md` section 3, R1-2).

  ## Main results

  * `layersFail_none`, `inputsFail_none`, `bodyFail_none`, `vkFail_none`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Fail
import Rv64mcFaithful.ProofF.Keccak.Open.Fail

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

theorem bind_none {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t : Model.TState} (h : x.run t = none) :
    (x >>= f).run t = none := by
  simp [StateT.run_bind, h]

theorem bind_some {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {a : α}
    (h : x.run t = some (a, t')) (h' : (f a).run t' = none) : (x >>= f).run t = none := by
  simp [StateT.run_bind, h, h']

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

theorem bind_bind_none {α β γ : Type} {x : Model.TM α} {g : α → Model.TM β} {k : β → Model.TM γ}
    {t : Model.TState} (h : (x >>= g).run t = none) : (x >>= fun a ↦ g a >>= k).run t = none := by
  rw [← bind_assoc]; exact bind_none h

theorem bind_bind_some {α β γ : Type} {x : Model.TM α} {g : α → Model.TM β} {k : β → Model.TM γ}
    {t t' : Model.TState} {b : β} (h : (x >>= g).run t = some (b, t')) (h' : (k b).run t' = none) :
    (x >>= fun a ↦ g a >>= k).run t = none := by
  rw [← bind_assoc]; exact bind_some h h'

theorem sumcheck_none {count : Nat} {eqs : List (Option E)} {v : E} {t : Model.TState}
    (h : sumcheckFail count eqs ([], v) t) : (Model.TM.sumcheck v count eqs).run t = none := by
  have := sumcheckFail_none _ _ _ h
  simp [Model.TM.sumcheck, this]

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

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.vkFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vkFail_none

end Rv64mc.ProofF.Keccak.VerifyKeccak
