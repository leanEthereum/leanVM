/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail

  **T's transcript panics are failures of the Model** (review of K2's statements, round 2, R2-1): each `Fail` of a
  frozen transcript contract (`nextScalarFail`, `nextScalarsFail`, `grindFail`, `roundPolyFail`, `sumcheckFail`)
  implies that the Model's run is `none`, so that a caller can turn a callee's exact stop into its own Model failure
  and a `some` post implies `¬ Fail`. Kernel-checked in the review (`wk2s/r2/R2.lean`), moved here.

  ## Main results

  * `nextScalarFail_none`, `nextScalarsFail_none`, `grindFail_none`, `roundPolyFail_none`, `sumcheckFail_none`
  * `bind_none`, `bind_some`, `bind_bind_none`, `bind_bind_some`, `bind_some_inv`, `sumcheck_none`: stepping through
    a `TM` bind
  * `Ground0`, and the transcript panics' absence where the sponge holds no ground (`not_nextScalarFail`,
    `not_nextScalarsFail`, `not_grindFail`, `not_roundPolyFail`, `not_sumcheckFail`), with the steps that leave no
    ground (`nextScalar_ground0`, `sample_ground0`, `sumcheckRound_ground0`, ...): `absorb` succeeds only without a
    ground, `sample` takes it, and only `grind_check` sets one (review of `VerifyKeccakC`, M1)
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

/-! ## Stepping through binds -/

theorem bind_none {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t : Model.TState} (h : x.run t = none) :
    (x >>= f).run t = none := by
  simp [StateT.run_bind, h]

theorem bind_some {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {a : α}
    (h : x.run t = some (a, t')) (h' : (f a).run t' = none) : (x >>= f).run t = none := by
  simp [StateT.run_bind, h, h']

theorem bind_bind_none {α β γ : Type} {x : Model.TM α} {g : α → Model.TM β} {k : β → Model.TM γ}
    {t : Model.TState} (h : (x >>= g).run t = none) : (x >>= fun a ↦ g a >>= k).run t = none := by
  rw [← bind_assoc]; exact bind_none h

theorem bind_bind_some {α β γ : Type} {x : Model.TM α} {g : α → Model.TM β} {k : β → Model.TM γ}
    {t t' : Model.TState} {b : β} (h : (x >>= g).run t = some (b, t')) (h' : (k b).run t' = none) :
    (x >>= fun a ↦ g a >>= k).run t = none := by
  rw [← bind_assoc]; exact bind_some h h'

theorem bind_some_inv {α β : Type} {x : Model.TM α} {f : α → Model.TM β} {t t' : Model.TState} {b : β}
    (h : (x >>= f).run t = some (b, t')) : ∃ a t₁, x.run t = some (a, t₁) ∧ (f a).run t₁ = some (b, t') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run t with
  | none => simp [hx] at h
  | some p => exact ⟨p.1, p.2, rfl, by simpa [hx] using h⟩

/-! ## No ground, no panic -/

/-- The sponge holds no ground challenge. -/
def Ground0 (t : Model.TState) : Prop := t.sponge.ground = none

theorem not_nextScalarFail {t : Model.TState} (h : Ground0 t) : ¬ nextScalarFail t := by
  simp only [Ground0] at h; simp [nextScalarFail, h]

theorem not_grindFail {bits : Nat} {t : Model.TState} (h : Ground0 t) : ¬ grindFail bits t := by
  simp only [Ground0] at h; simp [grindFail, h]

theorem nextScalar_ground0 {t t' : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t')) :
    Ground0 t' := by
  simp only [StateT.run, Model.TM.nextScalar] at h
  cases hs : t.proof.stream[t.streamOffset]? with
  | none => simp [hs] at h
  | some x =>
    simp only [hs] at h
    cases ho : t.sponge.observe x with
    | none => simp [ho] at h
    | some s =>
      simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Model.SpongeRust.observe, Model.SpongeRust.absorb] at ho
      split at ho
      · simp at ho
      · simp only [Option.some.injEq] at ho
        subst ho
        simp only [Ground0, Model.SpongeRust.push]
        split <;> simp_all [Model.SpongeRust.duplex]

theorem sample_ground0 {t t' : Model.TState} {v : E} (h : Model.TM.sample.run t = some (v, t')) : Ground0 t' := by
  simp only [StateT.run, Model.TM.sample, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [Ground0, Model.SpongeRust.sample]
  split <;> simp_all [Model.SpongeRust.duplex]

theorem nextScalars_ground0 : ∀ {n : Nat} {t t' : Model.TState} {vs : List E}, Ground0 t →
    (Model.TM.nextScalars n).run t = some (vs, t') → Ground0 t'
  | 0, t, t', vs, h0, h => by
    simp only [Model.TM.nextScalars, StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ h0
  | n + 1, t, t', vs, _, h => by
    obtain ⟨v, t₁, h1, h⟩ := bind_some_inv h
    obtain ⟨vs', t₂, h2, h⟩ := bind_some_inv h
    simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ nextScalars_ground0 (nextScalar_ground0 h1) h2

theorem not_nextScalarsFail : ∀ {n : Nat} {t : Model.TState}, Ground0 t → ¬ nextScalarsFail n t
  | 0, _, _, h => h
  | n + 1, t, h0, h => by
    rcases h with h | ⟨v, t', h1, h2⟩
    · exact not_nextScalarFail h0 h
    · exact not_nextScalarsFail (nextScalar_ground0 h1) h2

theorem not_roundPolyFail {count : Nat} : ∀ {e : Option E} {t : Model.TState}, Ground0 t →
    ¬ roundPolyFail count e t
  | none, t, h0, h => by
    rcases h with h | ⟨v, t1, h1, h | ⟨vs, t2, h2, h3⟩⟩
    · exact not_nextScalarFail h0 h
    · exact not_nextScalarsFail (nextScalar_ground0 h1) h
    · exact not_grindFail (nextScalars_ground0 (nextScalar_ground0 h1) h2) h3
  | some _, t, h0, h => by
    rcases h with h | ⟨vs, t1, h1, h2⟩
    · exact not_nextScalarsFail h0 h
    · exact not_grindFail (nextScalars_ground0 h0 h1) h2

theorem sumcheckRound_ground0 {count : Nat} {acc acc' : List E × E} {e : Option E} {t t' : Model.TState}
    (h : (Model.TM.sumcheckRound count acc e).run t = some (acc', t')) : Ground0 t' := by
  obtain ⟨_, t₁, -, h⟩ := bind_some_inv h
  obtain ⟨_, t₂, h2, h⟩ := bind_some_inv h
  simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ sample_ground0 h2

theorem sumcheck_ground0 {count : Nat} : ∀ {eqs : List (Option E)} {acc r : List E × E} {t t' : Model.TState},
    Ground0 t → (eqs.foldlM (Model.TM.sumcheckRound count) acc).run t = some (r, t') → Ground0 t'
  | [], acc, r, t, t', h0, h => by
    simp only [List.foldlM_nil, StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ h0
  | e :: es, acc, r, t, t', _, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc', t₁, h1, h⟩ := bind_some_inv h
    exact sumcheck_ground0 (sumcheckRound_ground0 h1) h

theorem not_sumcheckFail {count : Nat} : ∀ {eqs : List (Option E)} {acc : List E × E} {t : Model.TState},
    Ground0 t → ¬ sumcheckFail count eqs acc t
  | [], _, _, _, h => h
  | e :: es, acc, t, h0, h => by
    rcases h with h | ⟨acc', t', h1, h2⟩
    · exact not_roundPolyFail h0 h
    · exact not_sumcheckFail (sumcheckRound_ground0 h1) h2

theorem samples_ground0 : ∀ {n : Nat} {t t' : Model.TState} {vs : List E}, Ground0 t →
    (Model.TM.samples n).run t = some (vs, t') → Ground0 t'
  | 0, t, t', vs, h0, h => by
    simp only [Model.TM.samples, StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ h0
  | n + 1, t, t', vs, _, h => by
    obtain ⟨v, t₁, h1, h⟩ := bind_some_inv h
    obtain ⟨vs', t₂, h2, h⟩ := bind_some_inv h
    simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ samples_ground0 (sample_ground0 h1) h2

/-- A nonempty `samples` leaves no ground, whatever the entry held. -/
theorem samples_succ_ground0 {n : Nat} {t t' : Model.TState} {vs : List E}
    (h : (Model.TM.samples (n + 1)).run t = some (vs, t')) : Ground0 t' := by
  obtain ⟨v, t₁, h1, h⟩ := bind_some_inv h
  obtain ⟨vs', t₂, h2, h⟩ := bind_some_inv h
  simp only [StateT.run, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ samples_ground0 (sample_ground0 h1) h2

theorem sumcheck_none {count : Nat} {eqs : List (Option E)} {v : E} {t : Model.TState}
    (h : sumcheckFail count eqs ([], v) t) : (Model.TM.sumcheck v count eqs).run t = none := by
  have := sumcheckFail_none _ _ _ h
  simp [Model.TM.sumcheck, this]

/-- `whenChecked` of a body that keeps the state keeps it. -/
theorem whenChecked_state {body : Model.TM Unit} {t t' : Model.TState}
    (hb : ∀ t₁ t₂, body.run t₁ = some ((), t₂) → t₂ = t₁) (h : (Model.TM.whenChecked body).run t = some ((), t')) :
    t' = t := by
  obtain ⟨c, t₁, h1, h⟩ := bind_some_inv h
  simp only [StateT.run, Model.TM.checked, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  split at h
  · exact hb _ _ h
  · simpa [StateT.run, pure, StateT.pure] using h.symm

theorem ofOption_state {α : Type} {o : Option α} {a : α} {t t' : Model.TState}
    (h : (Model.TM.ofOption o).run t = some (a, t')) : t' = t := by
  cases o <;> simp_all [Model.TM.ofOption, Model.TM.fail, StateT.run, pure, StateT.pure]

theorem require_state {c : Prop} [Decidable c] {t t' : Model.TState} (h : (Model.TM.require c).run t = some ((), t')) :
    t' = t := by
  simp only [StateT.run, Model.TM.require] at h
  split at h <;> simp_all

/-- info: 'Rv64mc.ProofF.Shared.nextScalarFail_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nextScalarFail_none

/-- info: 'Rv64mc.ProofF.Shared.nextScalarsFail_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nextScalarsFail_none

/-- info: 'Rv64mc.ProofF.Shared.grindFail_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms grindFail_none

/-- info: 'Rv64mc.ProofF.Shared.roundPolyFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roundPolyFail_none

/-- info: 'Rv64mc.ProofF.Shared.sumcheckFail_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumcheckFail_none

/-- info: 'Rv64mc.ProofF.Shared.not_nextScalarsFail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_nextScalarsFail

/-- info: 'Rv64mc.ProofF.Shared.not_sumcheckFail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_sumcheckFail

/-- info: 'Rv64mc.ProofF.Shared.sumcheck_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumcheck_ground0

/-- info: 'Rv64mc.ProofF.Shared.nextScalars_ground0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nextScalars_ground0

/-- info: 'Rv64mc.ProofF.Shared.whenChecked_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms whenChecked_state

/-- info: 'Rv64mc.ProofF.Shared.require_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms require_state

/-- info: 'Rv64mc.ProofF.Shared.samples_succ_ground0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms samples_succ_ground0

/-- info: 'Rv64mc.ProofF.Shared.bind_some_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms bind_some_inv

/-- info: 'Rv64mc.ProofF.Shared.bind_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms bind_none

/-- info: 'Rv64mc.ProofF.Shared.bind_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms bind_some

/-- info: 'Rv64mc.ProofF.Shared.bind_bind_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bind_bind_none

/-- info: 'Rv64mc.ProofF.Shared.bind_bind_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bind_bind_some

/-- info: 'Rv64mc.ProofF.Shared.not_nextScalarFail' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_nextScalarFail

/-- info: 'Rv64mc.ProofF.Shared.not_grindFail' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_grindFail

/-- info: 'Rv64mc.ProofF.Shared.nextScalar_ground0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nextScalar_ground0

/-- info: 'Rv64mc.ProofF.Shared.sample_ground0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sample_ground0

/-- info: 'Rv64mc.ProofF.Shared.not_roundPolyFail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_roundPolyFail

/-- info: 'Rv64mc.ProofF.Shared.sumcheckRound_ground0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumcheckRound_ground0

/-- info: 'Rv64mc.ProofF.Shared.samples_ground0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms samples_ground0

/-- info: 'Rv64mc.ProofF.Shared.sumcheck_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumcheck_none

/-- info: 'Rv64mc.ProofF.Shared.ofOption_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms ofOption_state

end Rv64mc.ProofF.Shared
