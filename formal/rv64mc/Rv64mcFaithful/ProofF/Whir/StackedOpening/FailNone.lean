/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.FailNone

  **A callee's panic is its Model's `none`**, for the panics `vsoFail` is built from (`Tails.lean`) that
  `TranscriptFail.lean` does not cover: where a step of `verify_stacked_opening` returns, its callee's `Fail` is false,
  which drops `Then`'s left disjunct when a part keeps `PRest`. `readOodFail` is a transcript panic (`grindFail_none`,
  `nextScalarFail_none`), `gluedFail` is `eq_eval`'s length test.

  ## Main results

  * `readOod_none_of_fail`, `glued_none_of_fail`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail
import Rv64mcFaithful.ProofF.Whir.Callees
import Rv64mc.Model.Extra.NextScalars

namespace Rv64mc.ProofF.Whir.StackedOpening

open LeanVM.Parameters Rv64mc.ProofF.Shared

theorem readOod_none_of_fail {vars : Nat} {t : Model.TState} (h : readOodFail vars t) :
    (Model.readOodRust vars readOodBits).run t = none := by
  rcases h with h | ⟨t₁, h1, z, t₂, h2, h3⟩
  · simp only [Model.readOodRust, StateT.run_bind, grindFail_none h, Option.bind_eq_bind, Option.bind_none]
  · simp only [Model.readOodRust, StateT.run_bind, h1, h2, nextScalarFail_none h3, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]

theorem glued_none_of_fail {g : Model.GluedWeightRust} {x : List E} (h : gluedFail g x) : g.evaluate x = none := by
  obtain ⟨pt, rfl, hl⟩ := h
  simp [Model.GluedWeightRust.evaluate, Model.eqEvalRust, hl]

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.readOod_none_of_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.StackedOpening.readOod_none_of_fail
