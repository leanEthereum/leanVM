/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.FailNone

  **A callee's panic is its Model's `none`**, for the panics `vsoFail` is built from (`Tails.lean`): where a step of
  `verify_stacked_opening` returns, its callee's `Fail` is false, which drops `Then`'s left disjunct when a part keeps
  `PRest`. Each `Fail` is `absorb`'s assertion on a ground challenge (`absorb_ground`) or `eq_eval`'s length test.

  ## Main results

  * `nextScalar_none_of_fail`, `nextScalars_none_of_fail`, `grindCheck_none_of_fail`, `readOod_none_of_fail`
  * `sumcheck_none_of_fail`, `glued_none_of_fail`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Whir.Callees
import Rv64mc.Model.Extra.NextScalars

namespace Rv64mc.ProofF.Whir.StackedOpening

open LeanVM.Parameters Rv64mc.ProofF.Shared

theorem nextScalar_none_of_fail {t : Model.TState} (h : nextScalarFail t) : Model.TM.nextScalar.run t = none := by
  obtain ⟨hs, hg⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hg
  exact TranscriptStep.run_grounded hv he

theorem nextScalars_none_of_fail : ∀ {n : Nat} {t : Model.TState}, nextScalarsFail n t →
    (Model.TM.nextScalars n).run t = none
  | 0, _, h => h.elim
  | n + 1, t, h => by
    rw [Model.nextScalars_run_succ]
    rcases h with h | ⟨v, t', hv, h⟩
    · rw [nextScalar_none_of_fail h]
    · rw [hv]; simp only [nextScalars_none_of_fail h, Option.map_none]

theorem grindCheck_none_of_fail {bits : Nat} {t : Model.TState} (h : grindFail bits t) :
    (Model.TM.grindCheck bits).run t = none := by
  obtain ⟨hb, hs, hg⟩ := h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hg
  simp [StateT.run, Model.TM.grindCheck, hb, hn, Model.SpongeRust.absorbNonce, Model.SpongeRust.absorb, he]

theorem readOod_none_of_fail {vars : Nat} {t : Model.TState} (h : readOodFail vars t) :
    (Model.readOodRust vars readOodBits).run t = none := by
  rcases h with h | ⟨t₁, h1, z, t₂, h2, h3⟩
  · simp only [Model.readOodRust, StateT.run_bind, grindCheck_none_of_fail h, Option.bind_eq_bind, Option.bind_none]
  · simp only [Model.readOodRust, StateT.run_bind, h1, h2, nextScalar_none_of_fail h3, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]

theorem roundPoly_none_of_fail {count : Nat} {claim : E} :
    ∀ {e : Option E} {t : Model.TState}, roundPolyFail count e t →
      (Model.TM.sumcheckRoundPoly count claim e).run t = none
  | none, t, h => by
    rcases h with h | ⟨v, t₁, h1, h | ⟨vs, t₂, h2, h3⟩⟩
    · simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, nextScalar_none_of_fail h, Option.bind_eq_bind,
        Option.bind_none]
    · simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, nextScalars_none_of_fail h, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none]
    · simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, h2, grindCheck_none_of_fail h3,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  | some _, t, h => by
    rcases h with h | ⟨vs, t₁, h1, h2⟩
    · simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, nextScalars_none_of_fail h, Option.bind_eq_bind,
        Option.bind_none]
    · simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, h1, grindCheck_none_of_fail h2, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none]

theorem sumcheck_none_of_fail {count : Nat} :
    ∀ {es : List (Option E)} {acc : List E × E} {t : Model.TState}, sumcheckFail count es acc t →
      (es.foldlM (Model.TM.sumcheckRound count) acc).run t = none
  | [], _, _, h => h.elim
  | e :: es, acc, t, h => by
    rw [List.foldlM_cons, StateT.run_bind]
    rcases h with h | ⟨acc', t', h1, h2⟩
    · have : (Model.TM.sumcheckRound count acc e).run t = none := by
        simp only [Model.TM.sumcheckRound, StateT.run_bind, roundPoly_none_of_fail h, Option.bind_eq_bind,
          Option.bind_none]
      rw [this]; rfl
    · rw [h1]; exact sumcheck_none_of_fail h2

theorem glued_none_of_fail {g : Model.GluedWeightRust} {x : List E} (h : gluedFail g x) : g.evaluate x = none := by
  obtain ⟨pt, rfl, hl⟩ := h
  simp [Model.GluedWeightRust.evaluate, Model.eqEvalRust, hl]

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.sumcheck_none_of_fail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.StackedOpening.sumcheck_none_of_fail
