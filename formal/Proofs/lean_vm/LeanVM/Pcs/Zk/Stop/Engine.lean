module

public import Common.Interactive

/-!
# Strategies cut at a bad history: what their equivalence gives back

Three facts on `Common.Interactive`, which belong in that module. They are what the route
through the existing Lemma E would need (the strategies of the two tables cut at a fold challenge
in `K`, from their equivalence cut at `GBad`); the design of `Stop/Tables.lean` does not use
them.

* `Rpm.Free.reaches_trim_iff`: the cut computation reaches a move after a history exactly when
  the computation does and the history never turns bad.
* `FixedAnswerEquiv.prEvent_reaches_eq`: fixed-answer equivalent strategies reach each move after
  each history with the same probability.
* `prEvent_follows_eq_of_trim`, `prEvent_reaches_eq_of_trim`: the converse of
  `fixedAnswerEquiv_trim`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm.Free

variable {Q : Type} {A : Q → Type} {α : Type}

/-- The cut computation reaches a move after a history exactly when the computation does and the
history never turns bad. -/
theorem reaches_trim_iff {bad : Transcript Q A → Prop} {c : Free Q A α} {τ : Transcript Q A}
    {q : Q} : (c.trim bad).Reaches τ q ↔ c.Reaches τ q ∧ ¬EverBad bad τ := by
  induction c generalizing bad τ with
  | pure a =>
    by_cases hb : bad []
    · rw [trim_of_bad hb]
      exact ⟨fun h ↦ absurd h not_reaches_pure, fun h ↦ absurd h.1 not_reaches_pure⟩
    · rw [trim_pure hb]
      exact ⟨fun h ↦ absurd h not_reaches_pure, fun h ↦ absurd h.1 not_reaches_pure⟩
  | query q₀ k ih =>
    by_cases hb : bad []
    · rw [trim_of_bad hb]
      exact ⟨fun h ↦ absurd h not_reaches_pure, fun h ↦ absurd ⟨[], List.nil_prefix, hb⟩ h.2⟩
    · rw [trim_query hb]
      cases τ with
      | nil =>
        rw [reaches_query_nil_iff, reaches_query_nil_iff, everBad_nil_iff]
        exact ⟨fun h ↦ ⟨h, hb⟩, And.left⟩
      | cons x τ =>
        obtain ⟨q', r⟩ := x
        by_cases hq : q' = q₀
        · subst hq
          rw [reaches_query_cons_self_iff, reaches_query_cons_self_iff, ih, everBad_cons_iff,
            or_iff_right hb]
        · exact ⟨fun h ↦ absurd h (not_reaches_query_cons_of_ne hq),
            fun h ↦ absurd h.1 (not_reaches_query_cons_of_ne hq)⟩

end Rpm.Free

namespace Common.Interactive

open Rpm Rpm.Free

variable {Q : Type} {A : Q → Type} {α Ω Ω' : Type}

/-- **Fixed-answer equivalent strategies reach each move after each history with the same
probability.** -/
theorem FixedAnswerEquiv.prEvent_reaches_eq [∀ q, Nonempty (A q)] {μ : ProbComp Ω}
    {P : Ω → Free Q A α} {μ' : ProbComp Ω'} {P' : Ω' → Free Q A α}
    (h : FixedAnswerEquiv μ P μ' P') (τ : Transcript Q A) (q : Q) :
    Pr{let ρ ← μ}[(P ρ).Reaches τ q] = Pr{let ρ ← μ'}[(P' ρ).Reaches τ q] := by
  obtain ⟨ans, hans⟩ := exists_agrees τ
  have hE := (fixedAnswerEquiv_iff_play μ P μ' P').mp h ans
  have key : ∀ {Ω : Type} (μ : ProbComp Ω) (P : Ω → Free Q A α),
      Pr{let ρ ← μ}[(P ρ).Reaches τ q] =
        Pr{let y ← (fun ρ ↦ (P ρ).play ans) <$> μ}[∃ r τ', y.1 = τ ++ ⟨q, r⟩ :: τ'] :=
    fun μ P ↦ by
      rw [prEvent_map]
      exact prEvent_congr _ _ _ fun ρ ↦ reaches_iff_play hans
  rw [key, key, hE.prEvent_eq]

/-- **Strategies whose cuts are fixed-answer equivalent follow a history that never turns bad to
each result with the same probability.** -/
theorem prEvent_follows_eq_of_trim {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (τ : Transcript Q A) (a : α) (hτ : ¬EverBad bad τ) :
    Pr{let ρ ← μ}[(P ρ).Follows τ a] = Pr{let ρ ← μ'}[(P' ρ).Follows τ a] := by
  have h' := h τ (some a)
  simpa only [follows_trim_some_iff, hτ, not_false_eq_true, and_true] using h'

/-- **Strategies whose cuts are fixed-answer equivalent reach each move, after a history that
never turns bad, with the same probability.** -/
theorem prEvent_reaches_eq_of_trim [∀ q, Nonempty (A q)] {μ : ProbComp Ω} {P : Ω → Free Q A α}
    {μ' : ProbComp Ω'} {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (τ : Transcript Q A) (q : Q) (hτ : ¬EverBad bad τ) :
    Pr{let ρ ← μ}[(P ρ).Reaches τ q] = Pr{let ρ ← μ'}[(P' ρ).Reaches τ q] := by
  have h' := h.prEvent_reaches_eq τ q
  simpa only [reaches_trim_iff, hτ, not_false_eq_true, and_true] using h'

end Common.Interactive

end
