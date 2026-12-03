/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

  **T's transcript panics are failures of the Model** (review of K2's statements, round 2, R2-1): each `Fail` of a
  frozen transcript contract (`nextScalarFail`, `nextScalarsFail`, `grindFail`, `roundPolyFail`, `sumcheckFail`)
  implies that the Model's run is `none`, so that a caller can turn a callee's exact stop into its own Model failure
  and a `some` post implies `¬ Fail`. Kernel-checked in the review (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `nextScalarFail_none`, `nextScalarsFail_none`, `grindFail_none`, `roundPolyFail_none`, `sumcheckFail_none`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck

namespace Rv64mc.ProofF.Shared

open LeanVM.Parameters LeanVM.Protocol.Verifier

theorem nextScalarFail_none {t : Model.TState} (h : nextScalarFail t) : Model.TM.nextScalar.run t = none := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
  simp [Model.TM.nextScalar, StateT.run, hx, Model.SpongeRust.observe, Model.absorb_ground _ h2]

theorem nextScalarsFail_none :
    ∀ (n : Nat) (t : Model.TState), nextScalarsFail n t → (Model.TM.nextScalars n).run t = none
  | 0, _, h => h.elim
  | n + 1, t, h => by
    rcases h with h | ⟨v, t', h1, h2⟩
    · simp [Model.TM.nextScalars, StateT.run_bind, nextScalarFail_none h]
    · simp [Model.TM.nextScalars, StateT.run_bind, h1, nextScalarsFail_none n t' h2]

theorem grindFail_none {bits : Nat} {t : Model.TState} (h : grindFail bits t) :
    (Model.TM.grindCheck bits).run t = none := by
  obtain ⟨hb, h1, h2⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
  simp [Model.TM.grindCheck, StateT.run, hb, hx, Model.SpongeRust.absorbNonce, Model.absorb_ground _ h2]

theorem roundPolyFail_none {count : Nat} {claim : E} : ∀ {e : Option E} {t : Model.TState},
    roundPolyFail count e t → (Model.TM.sumcheckRoundPoly count claim e).run t = none
  | none, t, h => by
    rcases h with h | ⟨v, t1, h1, h | ⟨vs, t2, h2, h3⟩⟩
    · simp [Model.TM.sumcheckRoundPoly, StateT.run_bind, nextScalarFail_none h]
    · simp [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, nextScalarsFail_none _ _ h]
    · simp [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, h2, grindFail_none h3]
  | some _, t, h => by
    rcases h with h | ⟨vs, t1, h1, h2⟩
    · simp [Model.TM.sumcheckRoundPoly, StateT.run_bind, nextScalarsFail_none _ _ h]
    · simp [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, grindFail_none h2]

theorem sumcheckFail_none {count : Nat} : ∀ (eqs : List (Option E)) (acc : List E × E) (t : Model.TState),
    sumcheckFail count eqs acc t → (eqs.foldlM (Model.TM.sumcheckRound count) acc).run t = none
  | [], _, _, h => h.elim
  | e :: es, acc, t, h => by
    rcases h with h | ⟨acc', t', h1, h2⟩
    · simp [List.foldlM_cons, StateT.run_bind, Model.TM.sumcheckRound, roundPolyFail_none h]
    · simp [List.foldlM_cons, StateT.run_bind, h1, sumcheckFail_none es acc' t' h2]

end Rv64mc.ProofF.Shared
