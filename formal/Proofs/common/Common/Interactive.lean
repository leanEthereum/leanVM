module

public import Common.Probability
public import VCVio.OracleComp.EvalDist.Sum

/-!
# A strategy with a secret in a randomized environment

A strategy `P : Ω → Rpm.Free Q A α` holds a secret `ρ : Ω` drawn from `μ : ProbComp Ω`. Its
queries are its moves, and the answers come from an environment
`env : (q : Q) → StateT σ ProbComp (A q)` that is randomized, keeps a state and never sees `ρ`.
This module proves three facts on the run `do let ρ ← μ; ((P ρ).interp env).run s`, for every
environment and every state.

* **The posterior** (`posterior_factor`, `posterior`, `posterior_resample`). The run that records
  its trace (`Free.runTrace`: each move with its answer and the environment's state after it)
  returns a trace `T` and a result `a`, with the secret in `R`, with the probability that the
  strategy follows the transcript of `T` to `a` (`Free.Follows`) with its secret in `R`, times
  the weight of `T` (`Free.Trace.weight`), which is the environment's alone. So given everything
  the environment sees, the secret has the law of `μ` conditioned on the strategy following the
  transcript to the result, in every environment: drawing the secret first, or last from that
  conditional law, gives the same joint law.
* **Adaptive lifting** (`adaptive_equiv`, `adaptive_equiv_untilBad`). Two strategies with their
  secrets' laws are fixed-answer equivalent (`FixedAnswerEquiv`) when every transcript with every
  result is followed with the same probability: their transcripts have the same law against every
  deterministic answerer (`fixedAnswerEquiv_iff_play`). They then give the result and the final
  state the same law in every environment. If only the strategies cut at the first bad history
  (`Free.trim`) are equivalent, which holds when the strategies agree along the histories that
  never turn bad (`fixedAnswerEquiv_trim`), the two runs, followed by any computation, give every
  event probabilities within the probability that the history turns bad, the same in both runs
  (`prEvent_everBad_eq`).
* **Unpredictability** (`secret_unpredictable`, `prEvent_any_le_potential`,
  `secret_unpredictable_end`). If, given any history and the move the strategy reaches after it
  (`Free.Reaches`), a guess hits the secret with probability at most `δ`, the guesses the
  environment makes along the run, at most `N` of them, hit with probability at most `N * δ`.
  The secret a guess must hit may depend on the history: what is hidden at one step may be sent
  at a later one. A guess made after the run is bounded given the whole transcript and the
  result.

The three rest on one law (`Free.prEvent_runTrace_eq`): a computation returns a trace and a result
with the weight of the trace if it follows the transcript to the result, and never otherwise.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm

namespace Free

variable {Q : Type} {A : Q → Type} {α β σ : Type}

/-! ## Transcripts -/

/-- **A transcript**: the moves with their answers, oldest first. -/
abbrev Transcript (Q : Type) (A : Q → Type) : Type := List ((q : Q) × A q)

/-- **The computation answered along a transcript**: `c.After τ c'` when `c` asks the moves of `τ`
in order and, given the answers of `τ`, continues as `c'`. -/
inductive After : Free Q A α → Transcript Q A → Free Q A α → Prop
  /-- No move asked. -/
  | nil (c : Free Q A α) : After c [] c
  /-- The first move asked and answered, then the rest. -/
  | cons {q : Q} {k : A q → Free Q A α} {r : A q} {τ : Transcript Q A} {c' : Free Q A α} :
      After (k r) τ c' → After (.query q k) (⟨q, r⟩ :: τ) c'

/-- **The computation follows the transcript `τ` to the result `a`**: it asks the moves of `τ` in
order and, given the answers of `τ`, returns `a`. -/
def Follows (c : Free Q A α) (τ : Transcript Q A) (a : α) : Prop := c.After τ (.pure a)

/-- **The computation reaches the move `q` after the history `τ`**: it asks the moves of `τ` in
order and, given the answers of `τ`, asks `q` next. -/
def Reaches (c : Free Q A α) (τ : Transcript Q A) (q : Q) : Prop := ∃ k, c.After τ (.query q k)

theorem after_nil_iff {c c' : Free Q A α} : c.After [] c' ↔ c' = c :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil c⟩

theorem after_pure_iff {a : α} {τ : Transcript Q A} {c' : Free Q A α} :
    (Free.pure a : Free Q A α).After τ c' ↔ τ = [] ∧ c' = .pure a :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ .nil _⟩

theorem after_query_cons_iff {q : Q} {k : A q → Free Q A α} {x : (q : Q) × A q}
    {τ : Transcript Q A} {c' : Free Q A α} :
    (Free.query q k).After (x :: τ) c' ↔ ∃ r, x = ⟨q, r⟩ ∧ (k r).After τ c' :=
  ⟨fun h ↦ by cases h with | cons h => exact ⟨_, rfl, h⟩, fun ⟨_, hx, h⟩ ↦ hx ▸ .cons h⟩

theorem after_query_cons_self_iff {q : Q} {k : A q → Free Q A α} {r : A q}
    {τ : Transcript Q A} {c' : Free Q A α} :
    (Free.query q k).After (⟨q, r⟩ :: τ) c' ↔ (k r).After τ c' :=
  ⟨fun h ↦ by cases h with | cons h => exact h, .cons⟩

theorem not_after_query_cons_of_ne {q q' : Q} {k : A q → Free Q A α} {r : A q'}
    {τ : Transcript Q A} {c' : Free Q A α} (hq : q' ≠ q) :
    ¬(Free.query q k).After (⟨q', r⟩ :: τ) c' :=
  fun h ↦ by cases h; exact hq rfl

/-- The computation answered along two transcripts in a row. -/
theorem after_append_iff {c c' : Free Q A α} {τ₁ τ₂ : Transcript Q A} :
    c.After (τ₁ ++ τ₂) c' ↔ ∃ c₁, c.After τ₁ c₁ ∧ c₁.After τ₂ c' := by
  induction τ₁ generalizing c with
  | nil => exact ⟨fun h ↦ ⟨c, .nil c, h⟩, fun ⟨_, h₁, h₂⟩ ↦ after_nil_iff.mp h₁ ▸ h₂⟩
  | cons x τ₁ ih =>
    cases c with
    | pure a =>
      refine ⟨fun h ↦ ?_, fun ⟨_, h₁, _⟩ ↦ ?_⟩
      · exact absurd (after_pure_iff.mp h).1 (List.cons_ne_nil _ _)
      · exact absurd (after_pure_iff.mp h₁).1 (List.cons_ne_nil _ _)
    | query q k =>
      simp only [List.cons_append, after_query_cons_iff, ih]
      exact ⟨fun ⟨r, hx, c₁, h₁, h₂⟩ ↦ ⟨c₁, ⟨r, hx, h₁⟩, h₂⟩,
        fun ⟨c₁, ⟨r, hx, h₁⟩, h₂⟩ ↦ ⟨r, hx, c₁, h₁, h₂⟩⟩

theorem follows_pure_iff {a a' : α} {τ : Transcript Q A} :
    (Free.pure a' : Free Q A α).Follows τ a ↔ τ = [] ∧ a' = a := by
  rw [Follows, after_pure_iff, Free.pure.injEq, eq_comm (a := a)]

theorem not_follows_query_nil {q : Q} {k : A q → Free Q A α} {a : α} :
    ¬(Free.query q k).Follows [] a :=
  fun h ↦ nomatch after_nil_iff.mp h

theorem follows_query_cons_self_iff {q : Q} {k : A q → Free Q A α} {r : A q}
    {τ : Transcript Q A} {a : α} :
    (Free.query q k).Follows (⟨q, r⟩ :: τ) a ↔ (k r).Follows τ a :=
  after_query_cons_self_iff

theorem not_follows_query_cons_of_ne {q q' : Q} {k : A q → Free Q A α} {r : A q'}
    {τ : Transcript Q A} {a : α} (hq : q' ≠ q) : ¬(Free.query q k).Follows (⟨q', r⟩ :: τ) a :=
  not_after_query_cons_of_ne hq

theorem not_reaches_pure {a : α} {τ : Transcript Q A} {q : Q} :
    ¬(Free.pure a : Free Q A α).Reaches τ q :=
  fun ⟨_, h⟩ ↦ nomatch (after_pure_iff.mp h).2

theorem reaches_query_nil_iff {q q' : Q} {k : A q → Free Q A α} :
    (Free.query q k).Reaches [] q' ↔ q' = q := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · injection after_nil_iff.mp h
  · subst h
    exact ⟨k, .nil _⟩

theorem reaches_query_cons_self_iff {q q' : Q} {k : A q → Free Q A α} {r : A q}
    {τ : Transcript Q A} :
    (Free.query q k).Reaches (⟨q, r⟩ :: τ) q' ↔ (k r).Reaches τ q' :=
  exists_congr fun _ ↦ after_query_cons_self_iff

theorem not_reaches_query_cons_of_ne {q q' q'' : Q} {k : A q → Free Q A α} {r : A q'}
    {τ : Transcript Q A} (hq : q' ≠ q) : ¬(Free.query q k).Reaches (⟨q', r⟩ :: τ) q'' :=
  fun ⟨_, h⟩ ↦ not_after_query_cons_of_ne hq h

/-! ## Bad histories and the computation cut at the first one -/

/-- **A history turns bad**: one of its prefixes, itself included, is bad. -/
def EverBad (bad : Transcript Q A → Prop) (τ : Transcript Q A) : Prop := ∃ τ', τ' <+: τ ∧ bad τ'

open Classical in
/-- **The computation cut at the first bad history**: it runs as `c` while no prefix of the
history is bad and returns `some` of the result of `c`; at the first bad prefix it returns `none`
and asks nothing more. -/
noncomputable def trim : (Transcript Q A → Prop) → Free Q A α → Free Q A (Option α)
  | bad, .pure a => if bad [] then .pure none else .pure (some a)
  | bad, .query q k =>
    if bad [] then .pure none else .query q fun r ↦ trim (fun τ ↦ bad (⟨q, r⟩ :: τ)) (k r)

theorem everBad_nil_iff {bad : Transcript Q A → Prop} : EverBad bad [] ↔ bad [] :=
  ⟨fun ⟨_, h₁, h₂⟩ ↦ List.prefix_nil.mp h₁ ▸ h₂, fun h ↦ ⟨[], List.nil_prefix, h⟩⟩

theorem everBad_cons_iff {bad : Transcript Q A → Prop} {x : (q : Q) × A q}
    {τ : Transcript Q A} :
    EverBad bad (x :: τ) ↔ bad [] ∨ EverBad (fun τ' ↦ bad (x :: τ')) τ := by
  refine ⟨fun ⟨τ', h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases List.prefix_cons_iff.mp h₁ with rfl | ⟨t, rfl, ht⟩
    · exact .inl h₂
    · exact .inr ⟨t, ht, h₂⟩
  · rcases h with h | ⟨t, ht, h⟩
    · exact ⟨[], List.nil_prefix, h⟩
    · exact ⟨x :: t, List.cons_prefix_cons.mpr ⟨rfl, ht⟩, h⟩

theorem trim_of_bad {bad : Transcript Q A → Prop} (h : bad []) (c : Free Q A α) :
    c.trim bad = .pure none := by
  cases c <;> simp only [trim, h, ↓reduceIte]

theorem trim_pure {bad : Transcript Q A → Prop} (h : ¬bad []) (a : α) :
    (Free.pure a : Free Q A α).trim bad = .pure (some a) := by
  simp only [trim, h, ↓reduceIte]

theorem trim_query {bad : Transcript Q A → Prop} (h : ¬bad []) (q : Q) (k : A q → Free Q A α) :
    (Free.query q k).trim bad = .query q fun r ↦ (k r).trim fun τ ↦ bad (⟨q, r⟩ :: τ) := by
  simp only [trim, h, ↓reduceIte]

/-- **A history is bad for the first time**: it is bad and none of its other prefixes is. -/
def FirstBad (bad : Transcript Q A → Prop) (τ : Transcript Q A) : Prop :=
  bad τ ∧ ∀ τ', τ' <+: τ → bad τ' → τ' = τ

theorem firstBad_nil_iff {bad : Transcript Q A → Prop} : FirstBad bad [] ↔ bad [] :=
  ⟨And.left, fun h ↦ ⟨h, fun _ h' _ ↦ List.prefix_nil.mp h'⟩⟩

theorem firstBad_of_bad_nil {bad : Transcript Q A → Prop} (h : bad []) {τ : Transcript Q A} :
    FirstBad bad τ ↔ τ = [] :=
  ⟨fun h' ↦ (h'.2 [] List.nil_prefix h).symm, fun h' ↦ h' ▸ firstBad_nil_iff.mpr h⟩

theorem firstBad_cons_iff {bad : Transcript Q A → Prop} {x : (q : Q) × A q}
    {τ : Transcript Q A} :
    FirstBad bad (x :: τ) ↔ ¬bad [] ∧ FirstBad (fun τ' ↦ bad (x :: τ')) τ := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun h ↦ List.cons_ne_nil _ _ (h₂ [] List.nil_prefix h).symm, h₁,
    fun τ' hτ' hb ↦ List.tail_eq_of_cons_eq
      (h₂ (x :: τ') (List.cons_prefix_cons.mpr ⟨rfl, hτ'⟩) hb)⟩,
    fun ⟨h₀, h₁, h₂⟩ ↦ ⟨h₁, fun τ' hτ' hb ↦ ?_⟩⟩
  rcases List.prefix_cons_iff.mp hτ' with rfl | ⟨t, rfl, ht⟩
  · exact absurd hb h₀
  · rw [h₂ t ht hb]

/-- The cut computation follows a transcript to a result of the computation exactly when the
computation does and the transcript never turns bad. -/
theorem follows_trim_some_iff {bad : Transcript Q A → Prop} {c : Free Q A α}
    {τ : Transcript Q A} {a : α} :
    (c.trim bad).Follows τ (some a) ↔ c.Follows τ a ∧ ¬EverBad bad τ := by
  induction c generalizing bad τ with
  | pure a' =>
    by_cases hb : bad []
    · rw [trim_of_bad hb, follows_pure_iff]
      exact ⟨fun h ↦ (nomatch h.2), fun h ↦ absurd ⟨[], List.nil_prefix, hb⟩ h.2⟩
    · rw [trim_pure hb, follows_pure_iff, follows_pure_iff, Option.some.injEq]
      exact ⟨fun h ↦ ⟨h, h.1 ▸ mt everBad_nil_iff.mp hb⟩, And.left⟩
  | query q k ih =>
    by_cases hb : bad []
    · rw [trim_of_bad hb, follows_pure_iff]
      exact ⟨fun h ↦ (nomatch h.2), fun h ↦ absurd ⟨[], List.nil_prefix, hb⟩ h.2⟩
    · rw [trim_query hb]
      cases τ with
      | nil =>
        exact ⟨fun h ↦ absurd h not_follows_query_nil, fun h ↦ absurd h.1 not_follows_query_nil⟩
      | cons x τ =>
        obtain ⟨q', r⟩ := x
        by_cases hq : q' = q
        · subst hq
          rw [follows_query_cons_self_iff, follows_query_cons_self_iff, ih, everBad_cons_iff,
            or_iff_right hb]
        · exact ⟨fun h ↦ absurd h (not_follows_query_cons_of_ne hq),
            fun h ↦ absurd h.1 (not_follows_query_cons_of_ne hq)⟩

/-- The cut computation follows a transcript to `none` exactly when the transcript is bad for the
first time and the computation can be answered along it. -/
theorem follows_trim_none_iff {bad : Transcript Q A → Prop} {c : Free Q A α}
    {τ : Transcript Q A} :
    (c.trim bad).Follows τ none ↔ FirstBad bad τ ∧ ∃ c', c.After τ c' := by
  induction c generalizing bad τ with
  | pure a =>
    by_cases hb : bad []
    · rw [trim_of_bad hb, follows_pure_iff, firstBad_of_bad_nil hb]
      constructor
      · rintro ⟨rfl, -⟩
        exact ⟨rfl, _, .nil _⟩
      · exact fun h ↦ ⟨h.1, rfl⟩
    · rw [trim_pure hb, follows_pure_iff]
      refine ⟨fun h ↦ (nomatch h.2), fun ⟨h₁, _, h₂⟩ ↦ ?_⟩
      rw [(after_pure_iff.mp h₂).1] at h₁
      exact absurd (firstBad_nil_iff.mp h₁) hb
  | query q k ih =>
    by_cases hb : bad []
    · rw [trim_of_bad hb, follows_pure_iff, firstBad_of_bad_nil hb]
      constructor
      · rintro ⟨rfl, -⟩
        exact ⟨rfl, _, .nil _⟩
      · exact fun h ↦ ⟨h.1, rfl⟩
    · rw [trim_query hb]
      cases τ with
      | nil =>
        exact ⟨fun h ↦ absurd h not_follows_query_nil, fun h ↦ absurd (firstBad_nil_iff.mp h.1) hb⟩
      | cons x τ =>
        obtain ⟨q', r⟩ := x
        by_cases hq : q' = q
        · subst hq
          simp only [follows_query_cons_self_iff, ih, firstBad_cons_iff, hb, not_false_eq_true,
            true_and, after_query_cons_self_iff]
        · exact ⟨fun h ↦ absurd h (not_follows_query_cons_of_ne hq),
            fun ⟨_, _, h⟩ ↦ absurd h (not_after_query_cons_of_ne hq)⟩

/-- A computation can be answered along a history and one more step exactly when it reaches the
move of that step after the history. -/
theorem exists_after_concat_iff {c : Free Q A α} {τ : Transcript Q A} {x : (q : Q) × A q} :
    (∃ c', c.After (τ ++ [x]) c') ↔ c.Reaches τ x.1 := by
  refine ⟨fun ⟨c', h⟩ ↦ ?_, fun ⟨k, h⟩ ↦ ⟨k x.2, after_append_iff.mpr ⟨_, h, .cons (.nil _)⟩⟩⟩
  obtain ⟨c₁, h₁, h₂⟩ := after_append_iff.mp h
  cases c₁ with
  | pure a => exact absurd (after_pure_iff.mp h₂).1 (List.cons_ne_nil _ _)
  | query q k =>
    obtain ⟨r, rfl, _⟩ := after_query_cons_iff.mp h₂
    exact ⟨k, h₁⟩

/-! ## Deterministic answerers -/

/-- **A deterministic answerer**: the answer to a move, from the transcript before it. -/
abbrev Answerer (Q : Type) (A : Q → Type) : Type := Transcript Q A → (q : Q) → A q

/-- **The computation played against a deterministic answerer**: its transcript and result. -/
def play : Answerer Q A → Free Q A α → Transcript Q A × α
  | _, .pure a => ([], a)
  | h, .query q k =>
    let rest := play (fun τ ↦ h (⟨q, h [] q⟩ :: τ)) (k (h [] q))
    (⟨q, h [] q⟩ :: rest.1, rest.2)

/-- **The answerer gives the answers of the transcript**, each from the transcript before it. -/
def Answerer.Agrees : Answerer Q A → Transcript Q A → Prop
  | _, [] => True
  | h, x :: τ => h [] x.1 = x.2 ∧ Answerer.Agrees (fun τ' ↦ h (x :: τ')) τ

/-- **The play against an answerer**: the computation's transcript and result against `h` are
`τ` and `a` exactly when `h` gives the answers of `τ` and the computation follows `τ` to `a`. -/
theorem play_eq_iff {h : Answerer Q A} {c : Free Q A α} {τ : Transcript Q A} {a : α} :
    c.play h = (τ, a) ↔ Answerer.Agrees h τ ∧ c.Follows τ a := by
  induction c generalizing h τ with
  | pure a' =>
    rw [play, Prod.mk.injEq, follows_pure_iff, eq_comm (a := [])]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁ ▸ trivial, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  | query q k ih =>
    rw [play, Prod.mk.injEq]
    cases τ with
    | nil =>
      exact ⟨fun h ↦ absurd h.1 (List.cons_ne_nil _ _), fun h ↦ absurd h.2 not_follows_query_nil⟩
    | cons x τ =>
      obtain ⟨q', r⟩ := x
      by_cases hq : q' = q
      · subst hq
        by_cases hr : h [] q' = r
        · subst hr
          simp only [List.cons.injEq, true_and, Answerer.Agrees, follows_query_cons_self_iff, ← ih,
            Prod.ext_iff]
        · refine ⟨fun h' ↦ absurd (eq_of_heq (Sigma.mk.inj (List.head_eq_of_cons_eq h'.1)).2) hr,
            fun h' ↦ absurd h'.1.1 hr⟩
      · exact ⟨fun h' ↦ absurd (Sigma.mk.inj (List.head_eq_of_cons_eq h'.1)).1.symm hq,
          fun h' ↦ absurd h'.2 (not_follows_query_cons_of_ne hq)⟩

/-- The computation follows its transcript against an answerer to its result. -/
theorem follows_play (h : Answerer Q A) (c : Free Q A α) : c.Follows (c.play h).1 (c.play h).2 :=
  (play_eq_iff.mp rfl).2

/-- An answerer gives the answers of the transcripts played against it. -/
theorem agrees_play (h : Answerer Q A) (c : Free Q A α) : Answerer.Agrees h (c.play h).1 :=
  (play_eq_iff.mp rfl).1

/-- A computation that follows a transcript reaches each of its moves after the history before
it. -/
theorem reaches_of_follows_append {c : Free Q A α} {τ τ' : Transcript Q A} {x : (q : Q) × A q}
    {a : α} (h : c.Follows (τ ++ x :: τ') a) : c.Reaches τ x.1 := by
  obtain ⟨c₁, h₁, h₂⟩ := after_append_iff.mp h
  cases c₁ with
  | pure a' => exact absurd (after_pure_iff.mp h₂).1 (List.cons_ne_nil _ _)
  | query q k =>
    obtain ⟨r, rfl, _⟩ := after_query_cons_iff.mp h₂
    exact ⟨k, h₁⟩

/-- **Reaching a move, against an answerer** that gives the answers of the history `τ`: the
computation reaches the move `q` after `τ` exactly when its transcript against the answerer
starts with `τ` and then the move `q`. -/
theorem reaches_iff_play {h : Answerer Q A} {c : Free Q A α} {τ : Transcript Q A} {q : Q}
    (hh : Answerer.Agrees h τ) :
    c.Reaches τ q ↔ ∃ r τ', (c.play h).1 = τ ++ ⟨q, r⟩ :: τ' := by
  refine ⟨fun hc ↦ ?_, fun ⟨r, τ', hp⟩ ↦
    reaches_of_follows_append (x := ⟨q, r⟩) (hp ▸ follows_play h c)⟩
  induction τ generalizing c h with
  | nil =>
    cases c with
    | pure a => exact absurd hc not_reaches_pure
    | query q' k =>
      obtain rfl := reaches_query_nil_iff.mp hc
      exact ⟨_, _, rfl⟩
  | cons x τ ih =>
    cases c with
    | pure a => exact absurd hc not_reaches_pure
    | query q' k =>
      obtain ⟨k', hk'⟩ := hc
      obtain ⟨r, rfl, hr⟩ := after_query_cons_iff.mp hk'
      obtain ⟨h₁, h₂⟩ := hh
      obtain rfl : h [] q' = r := h₁
      obtain ⟨r', τ', hp⟩ := ih h₂ ⟨k', hr⟩
      exact ⟨r', τ', by rw [play, hp, List.cons_append]⟩

open Classical in
/-- Every transcript is the answers of some answerer. -/
theorem exists_agrees [∀ q, Nonempty (A q)] (τ : Transcript Q A) :
    ∃ h : Answerer Q A, Answerer.Agrees h τ := by
  induction τ with
  | nil => exact ⟨fun _ _ ↦ Classical.arbitrary _, trivial⟩
  | cons x τ ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨fun τ' q ↦ match τ' with
      | [] => if hq : x.1 = q then hq ▸ x.2 else Classical.arbitrary _
      | _ :: τ'' => h τ'' q, ?_, hh⟩
    simp only [dite_true]

/-! ## Traces of a run in an environment -/

/-- **A trace**: the moves, each with its answer and the environment's state after it, oldest
first. -/
abbrev Trace (Q : Type) (A : Q → Type) (σ : Type) : Type := List ((q : Q) × A q × σ)

/-- The transcript of a trace: its moves and answers. -/
def Trace.transcript (T : Trace Q A σ) : Transcript Q A := T.map fun x ↦ ⟨x.1, x.2.1⟩

/-- The environment's state after a trace from `s`. -/
def Trace.finalState : σ → Trace Q A σ → σ
  | s, [] => s
  | _, x :: T => Trace.finalState x.2.2 T

/-- **The weight of a trace** from the state `s`: the probability that the environment, asked the
moves of the trace in order, gives its answers and goes through its states. -/
noncomputable def Trace.weight (env : (q : Q) → StateT σ ProbComp (A q)) :
    σ → Trace Q A σ → ℝ≥0∞
  | _, [] => 1
  | s, x :: T => Pr{let z ← (env x.1).run s}[z = x.2] * Trace.weight env x.2.2 T

/-- **A step of the trace satisfies `H`**, a predicate of the transcript before the step, its
move, the state before, the answer and the state after; the trace starts from the state `s`. -/
def Trace.Any (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop) : σ → Trace Q A σ → Prop
  | _, [] => False
  | s, x :: T => H [] x.1 s x.2.1 x.2.2 ∨ Trace.Any (fun τ ↦ H (⟨x.1, x.2.1⟩ :: τ)) x.2.2 T

/-- **The computation run in an environment from the state `s`, with its trace**: the trace and
the result. -/
def runTrace (env : (q : Q) → StateT σ ProbComp (A q)) :
    Free Q A α → σ → ProbComp (Trace Q A σ × α)
  | .pure a, _ => Pure.pure ([], a)
  | .query q k, s => do
    let z ← (env q).run s
    let y ← runTrace env (k z.1) z.2
    Pure.pure (⟨q, z⟩ :: y.1, y.2)

@[simp] theorem Trace.transcript_nil : Trace.transcript ([] : Trace Q A σ) = [] := rfl

@[simp] theorem Trace.transcript_cons (x : (q : Q) × A q × σ) (T : Trace Q A σ) :
    Trace.transcript (x :: T) = ⟨x.1, x.2.1⟩ :: Trace.transcript T := rfl

theorem Trace.transcript_eq_nil_iff {T : Trace Q A σ} : Trace.transcript T = [] ↔ T = [] :=
  List.map_eq_nil_iff

theorem Trace.finalState_nil (s : σ) : Trace.finalState s ([] : Trace Q A σ) = s := rfl

theorem Trace.finalState_cons (s : σ) (x : (q : Q) × A q × σ) (T : Trace Q A σ) :
    Trace.finalState s (x :: T) = Trace.finalState x.2.2 T := rfl

theorem Trace.not_any_nil (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop) (s : σ) :
    ¬Trace.Any H s ([] : Trace Q A σ) := id

theorem Trace.any_cons_iff (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop) (s : σ)
    (x : (q : Q) × A q × σ) (T : Trace Q A σ) :
    Trace.Any H s (x :: T) ↔
      H [] x.1 s x.2.1 x.2.2 ∨ Trace.Any (fun τ ↦ H (⟨x.1, x.2.1⟩ :: τ)) x.2.2 T := Iff.rfl

/-- A step of the trace satisfies `H` exactly when the trace splits at such a step. -/
theorem Trace.any_iff_exists {H : Transcript Q A → (q : Q) → σ → A q → σ → Prop} {s : σ}
    {T : Trace Q A σ} :
    Trace.Any H s T ↔ ∃ T₁ x T₂, T = T₁ ++ x :: T₂ ∧
      H (Trace.transcript T₁) x.1 (Trace.finalState s T₁) x.2.1 x.2.2 := by
  induction T generalizing H s with
  | nil => exact ⟨False.elim, fun ⟨T₁, x, T₂, h, _⟩ ↦ by simp at h⟩
  | cons y T ih =>
    rw [Trace.Any, ih]
    constructor
    · rintro (h | ⟨T₁, x, T₂, rfl, h⟩)
      · exact ⟨[], y, T, rfl, h⟩
      · exact ⟨y :: T₁, x, T₂, rfl, h⟩
    · rintro ⟨T₁, x, T₂, hT, h⟩
      cases T₁ with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hT
        exact .inl h
      | cons y' T₁ =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hT
        exact .inr ⟨T₁, x, T₂, rfl, h⟩

section Run

variable (env : (q : Q) → StateT σ ProbComp (A q))

theorem runTrace_pure (a : α) (s : σ) :
    (Free.pure a : Free Q A α).runTrace env s = Pure.pure ([], a) := rfl

theorem runTrace_query (q : Q) (k : A q → Free Q A α) (s : σ) :
    (Free.query q k).runTrace env s =
      (env q).run s >>= fun z ↦ (fun y ↦ (⟨q, z⟩ :: y.1, y.2)) <$> (k z.1).runTrace env z.2 := by
  simp only [runTrace, bind_pure_comp]

/-- **The run is the run with its trace**, the trace forgotten but for its last state. -/
theorem interp_run_eq_map_runTrace (c : Free Q A α) (s : σ) :
    (c.interp env).run s = (fun y ↦ (y.2, Trace.finalState s y.1)) <$> c.runTrace env s := by
  induction c generalizing s with
  | pure a => simp only [interp_pure, StateT.run_pure, runTrace_pure, map_pure, Trace.finalState]
  | query q k ih =>
    simp only [interp_query, StateT.run_bind, runTrace_query, map_bind, Functor.map_map, ih,
      Trace.finalState]

open Classical in
/-- **The law of the run with its trace.** The computation returns the trace `T` and the result
`a` with the weight of `T` if it follows the transcript of `T` to `a`, and never otherwise. -/
theorem prEvent_runTrace_eq (c : Free Q A α) (s : σ) (T : Trace Q A σ) (a : α) :
    Pr{let y ← c.runTrace env s}[y = (T, a)] =
      if c.Follows T.transcript a then T.weight env s else 0 := by
  induction c generalizing s T with
  | pure a' =>
    rw [runTrace_pure, prEvent_pure]
    cases T with
    | nil => simp [follows_pure_iff, Trace.weight]
    | cons x T => simp [follows_pure_iff]
  | query q k ih =>
    rw [runTrace_query]
    cases T with
    | nil =>
      rw [Trace.transcript_nil, ite_eq_right not_follows_query_nil, prEvent_bind_eq_tsum]
      refine tsum_eq_zero_iff.mpr fun z ↦ mul_eq_zero_of_right _ ?_
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun y h ↦ List.cons_ne_nil _ _ (Prod.ext_iff.mp h).1
    | cons x T =>
      obtain ⟨q', z'⟩ := x
      by_cases hq : q' = q
      · subst hq
        have hinj : Function.Injective fun y : Trace Q A σ × α ↦
            ((⟨q', z'⟩ :: y.1, y.2) : Trace Q A σ × α) := fun y y' h ↦
          Prod.ext (List.tail_eq_of_cons_eq (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
        rw [prEvent_bind_eq_mul_of_unique _ _ z', prEvent_map_injective _ hinj (T, a), ih,
          Trace.transcript_cons, Trace.weight]
        · simp only [follows_query_cons_self_iff]
          split_ifs <;> simp
        · intro z _ hz
          simp only [support_map, Set.mem_image] at hz
          obtain ⟨y, _, hy⟩ := hz
          exact eq_of_heq (Sigma.mk.inj (List.head_eq_of_cons_eq (Prod.ext_iff.mp hy).1)).2
      · rw [Trace.transcript_cons, ite_eq_right (not_follows_query_cons_of_ne hq),
          prEvent_bind_eq_tsum]
        refine tsum_eq_zero_iff.mpr fun z ↦ mul_eq_zero_of_right _ ?_
        rw [prEvent_map]
        exact prEvent_eq_zero_of_forall_not _ _ fun y h ↦
          hq (Sigma.mk.inj (List.head_eq_of_cons_eq (Prod.ext_iff.mp h).1)).1.symm

open Classical in
/-- **A run with its trace, cut at a bad history**: the result and the final state of the run
from `s`, or `none` if its history turned bad. -/
noncomputable def Trace.cut (bad : Transcript Q A → Prop) (s : σ) (y : Trace Q A σ × α) :
    Option (α × σ) :=
  if EverBad bad (Trace.transcript y.1) then none else some (y.2, Trace.finalState s y.1)

@[simp] theorem Trace.cut_eq_none_iff {bad : Transcript Q A → Prop} {s : σ}
    {y : Trace Q A σ × α} : Trace.cut bad s y = none ↔ EverBad bad (Trace.transcript y.1) := by
  by_cases h : EverBad bad (Trace.transcript y.1) <;> simp [Trace.cut, h]

theorem Trace.cut_of_everBad {bad : Transcript Q A → Prop} {s : σ} {y : Trace Q A σ × α}
    (h : EverBad bad (Trace.transcript y.1)) : Trace.cut bad s y = none :=
  Trace.cut_eq_none_iff.mpr h

theorem Trace.cut_of_not_everBad {bad : Transcript Q A → Prop} {s : σ} {y : Trace Q A σ × α}
    (h : ¬EverBad bad (Trace.transcript y.1)) :
    Trace.cut bad s y = some (y.2, Trace.finalState s y.1) := by
  simp [Trace.cut, h]

/-- **The run cut at a bad history**: the result and the final state of the run from `s`, or
`none` if its history turned bad. -/
noncomputable def runCut (bad : Transcript Q A → Prop) (c : Free Q A α) (s : σ) :
    ProbComp (Option (α × σ)) :=
  Trace.cut bad s <$> c.runTrace env s

/-- **The cut computation's run is the run cut at a bad history**, the final state forgotten
where the history turned bad: stopping at the first bad history, or running on and erasing the
outcome, give the same law. -/
theorem map_run_trim_evalDistEq (bad : Transcript Q A → Prop) (c : Free Q A α) (s : σ) :
    (fun z ↦ z.1.map (·, z.2)) <$> ((c.trim bad).interp env).run s =ᵈ c.runCut env bad s := by
  induction c generalizing bad s with
  | pure a =>
    by_cases hb : bad []
    · rw [trim_of_bad hb, runCut, runTrace_pure, map_pure, interp_pure, StateT.run_pure, map_pure,
        Trace.cut_of_everBad (everBad_nil_iff.mpr hb)]
      exact .rfl
    · rw [trim_pure hb, runCut, runTrace_pure, map_pure, interp_pure, StateT.run_pure, map_pure,
        Trace.cut_of_not_everBad (mt everBad_nil_iff.mp hb)]
      exact .rfl
  | query q k ih =>
    by_cases hb : bad []
    · have h : Trace.cut bad s = fun _ : Trace Q A σ × α ↦ none :=
        funext fun _ ↦ Trace.cut_of_everBad ⟨[], List.nil_prefix, hb⟩
      rw [trim_of_bad hb, runCut, h, interp_pure, StateT.run_pure, map_pure]
      exact (EvalDistEq.map_const _ _).symm
    · have h : ∀ z : A q × σ, (fun y : Trace Q A σ × α ↦ Trace.cut bad s (⟨q, z⟩ :: y.1, y.2)) =
          Trace.cut (fun τ ↦ bad (⟨q, z.1⟩ :: τ)) z.2 := fun z ↦ funext fun y ↦ by
        by_cases hy : EverBad (fun τ ↦ bad (⟨q, z.1⟩ :: τ)) (Trace.transcript y.1)
        · rw [Trace.cut_of_everBad hy, Trace.cut_of_everBad (everBad_cons_iff.mpr (.inr hy))]
        · rw [Trace.cut_of_not_everBad hy, Trace.cut_of_not_everBad fun h' ↦
            hy ((everBad_cons_iff.mp h').resolve_left hb)]
          rfl
      rw [trim_query hb, runCut, runTrace_query]
      simp only [interp_query, StateT.run_bind, map_bind, Functor.map_map, h]
      exact EvalDistEq.bind_right _ fun z ↦ ih z.1 _ z.2

/-- The cut computation returns `none` with the probability that the history of the run turns
bad. -/
theorem prEvent_run_trim_none (bad : Transcript Q A → Prop) (c : Free Q A α) (s : σ) :
    Pr{let z ← ((c.trim bad).interp env).run s}[z.1 = none] =
      Pr{let y ← c.runTrace env s}[EverBad bad (Trace.transcript y.1)] := by
  have h := (map_run_trim_evalDistEq env bad c s).prEvent_eq (· = none)
  simpa only [runCut, prEvent_map, Option.map_eq_none_iff, Trace.cut_eq_none_iff] using h

/-! ## The steps of a run, summed -/

/-- **The expected sum of `w` over the steps of the run** from the state `s`: `w` is of the
transcript before a step, its move, the state before, the answer and the state after. -/
noncomputable def runSum :
    (Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) → Free Q A α → σ → ℝ≥0∞
  | _, .pure _, _ => 0
  | w, .query q k, s => ∑' z : A q × σ, Pr{let y ← (env q).run s}[y = z] *
      (w [] q s z.1 z.2 + runSum (fun τ ↦ w (⟨q, z.1⟩ :: τ)) (k z.1) z.2)

open Classical in
/-- **A step of the run satisfies `H`** with probability at most the expected number of such
steps. -/
theorem prEvent_any_le_runSum (H : Transcript Q A → (q : Q) → σ → A q → σ → Prop)
    (c : Free Q A α) (s : σ) :
    Pr{let y ← c.runTrace env s}[Trace.Any H s y.1] ≤
      c.runSum env (fun τ q s r s' ↦ if H τ q s r s' then 1 else 0) s := by
  induction c generalizing H s with
  | pure a =>
    rw [runTrace_pure, prEvent_pure]
    exact (ite_eq_right (Trace.not_any_nil H s)).le.trans zero_le
  | query q k ih =>
    rw [runTrace_query, prEvent_bind_eq_tsum, runSum]
    refine tsum_le_tsum fun z ↦ mul_le_mul' le_rfl ?_
    rw [prEvent_map]
    by_cases hH : H [] q s z.1 z.2
    · rw [ite_eq_left hH]
      exact (prEvent_le_one _).trans le_self_add
    · rw [ite_eq_right hH, zero_add]
      exact (le_of_eq (prEvent_congr _ _ _ fun y ↦ or_iff_right hH)).trans (ih z.1 _ z.2)

/-- **The expected sum is at most a potential** that pays for every step: on every step the
environment can take, `w` of the step plus the potential after is at most the potential before. -/
theorem runSum_le_potential (w : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞)
    (Φ : Transcript Q A → σ → ℝ≥0∞)
    (hΦ : ∀ τ q s, ∀ z ∈ support ((env q).run s),
      w τ q s z.1 z.2 + Φ (τ ++ [⟨q, z.1⟩]) z.2 ≤ Φ τ s)
    (c : Free Q A α) (s : σ) : c.runSum env w s ≤ Φ [] s := by
  induction c generalizing w Φ s with
  | pure a => exact zero_le
  | query q k ih =>
    rw [runSum]
    calc ∑' z : A q × σ, Pr{let y ← (env q).run s}[y = z] *
          (w [] q s z.1 z.2 + (k z.1).runSum env (fun τ ↦ w (⟨q, z.1⟩ :: τ)) z.2)
        ≤ ∑' z : A q × σ, Pr{let y ← (env q).run s}[y = z] * Φ [] s := by
          refine tsum_le_tsum fun z ↦ ?_
          by_cases hz : z ∈ support ((env q).run s)
          · refine mul_le_mul' le_rfl (le_trans (add_le_add le_rfl ?_) (hΦ [] q s z hz))
            exact ih z.1 _ (fun τ ↦ Φ (⟨q, z.1⟩ :: τ))
              (fun τ q' s' z' hz' ↦ hΦ (⟨q, z.1⟩ :: τ) q' s' z' hz') z.2
          · rw [prEvent_eq_zero_of_not_mem_support _ hz, zero_mul, zero_mul]
      _ = Φ [] s := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- A sum over lists is its term at the empty list plus the sum over a head and a tail. -/
private theorem tsum_list_eq {X : Type} (F : List X → ℝ≥0∞) :
    ∑' l, F l = F [] + ∑' x, ∑' l, F (x :: l) := by
  classical
  have hinj : Function.Injective fun p : X × List X ↦ p.1 :: p.2 :=
    fun p p' h ↦ Prod.ext (List.head_eq_of_cons_eq h) (List.tail_eq_of_cons_eq h)
  rw [tsum_eq_add_tsum_ite [], ← tsum_prod' (f := fun p : X × List X ↦ F (p.1 :: p.2))]
  congr 1
  refine (hinj.tsum_eq fun l hl ↦ ?_).symm.trans
    (tsum_congr fun p ↦ ite_eq_right (List.cons_ne_nil _ _))
  cases l with
  | nil => exact absurd (ite_eq_left rfl) hl
  | cons x l => exact ⟨(x, l), rfl⟩

/-- A sum over a dependent pair whose terms vanish off the first component `q` is the sum over
the second components at `q`. -/
private theorem tsum_sigma_eq_single {B : Q → Type} (q : Q) (F : ((q' : Q) × B q') → ℝ≥0∞)
    (hF : ∀ x, x.1 ≠ q → F x = 0) : ∑' x, F x = ∑' z : B q, F ⟨q, z⟩ := by
  rw [tsum_sigma' F]
  refine tsum_eq_single q fun q' hq' ↦ ?_
  have h : ∀ z : B q', F ⟨q', z⟩ = 0 := fun z ↦ hF ⟨q', z⟩ hq'
  simp only [h, tsum_zero]

open Classical in
/-- **The term of a step in the expected sum**: for the trace `T` before the step and the step
`x`, its move, answer and state after, the weight of `T` and of the step, times `v` of the step,
if the computation reaches the move of `x` after the transcript of `T`. -/
noncomputable def runSumTerm (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞)
    (c : Free Q A α) (s : σ) (T : Trace Q A σ) (x : (q : Q) × A q × σ) : ℝ≥0∞ :=
  if c.Reaches (Trace.transcript T) x.1 then
    Trace.weight env s T * (Pr{let y ← (env x.1).run (Trace.finalState s T)}[y = x.2] *
      v (Trace.transcript T) x.1 (Trace.finalState s T) x.2.1 x.2.2)
  else 0

private theorem runSumTerm_pure (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (a : α) (s : σ)
    (T : Trace Q A σ) (x : (q : Q) × A q × σ) :
    runSumTerm env v (Free.pure a : Free Q A α) s T x = 0 :=
  ite_eq_right not_reaches_pure

open Classical in
private theorem runSumTerm_query_nil (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (q : Q)
    (k : A q → Free Q A α) (s : σ) (z : A q × σ) :
    runSumTerm env v (Free.query q k) s [] ⟨q, z⟩ =
      Pr{let y ← (env q).run s}[y = z] * v [] q s z.1 z.2 := by
  simp only [runSumTerm, Trace.transcript_nil, reaches_query_nil_iff, ↓reduceIte, Trace.weight,
    Trace.finalState, one_mul]

private theorem runSumTerm_query_nil_of_ne (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞)
    (q : Q) (k : A q → Free Q A α) (s : σ) {x : (q : Q) × A q × σ} (hx : x.1 ≠ q) :
    runSumTerm env v (Free.query q k) s [] x = 0 :=
  ite_eq_right fun h ↦ hx (reaches_query_nil_iff.mp h)

open Classical in
private theorem runSumTerm_query_cons (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (q : Q)
    (k : A q → Free Q A α) (s : σ) (z : A q × σ) (T : Trace Q A σ) (x : (q : Q) × A q × σ) :
    runSumTerm env v (Free.query q k) s (⟨q, z⟩ :: T) x =
      Pr{let y ← (env q).run s}[y = z] *
        runSumTerm env (fun τ ↦ v (⟨q, z.1⟩ :: τ)) (k z.1) z.2 T x := by
  simp only [runSumTerm, Trace.transcript_cons, reaches_query_cons_self_iff, Trace.weight,
    Trace.finalState]
  split_ifs
  · rw [mul_assoc]
  · rw [mul_zero]

private theorem runSumTerm_query_cons_of_ne (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞)
    (q : Q) (k : A q → Free Q A α) (s : σ) {x₀ : (q : Q) × A q × σ} (hx₀ : x₀.1 ≠ q)
    (T : Trace Q A σ) (x : (q : Q) × A q × σ) :
    runSumTerm env v (Free.query q k) s (x₀ :: T) x = 0 :=
  ite_eq_right (not_reaches_query_cons_of_ne hx₀)

open Classical in
/-- The term of a step: `v` of the step where the computation reaches it, times the weights. -/
theorem runSumTerm_eq (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (c : Free Q A α)
    (s : σ) (T : Trace Q A σ) (x : (q : Q) × A q × σ) :
    runSumTerm env v c s T x =
      (if c.Reaches (Trace.transcript T) x.1 then
        v (Trace.transcript T) x.1 (Trace.finalState s T) x.2.1 x.2.2 else 0) *
      (Trace.weight env s T * Pr{let y ← (env x.1).run (Trace.finalState s T)}[y = x.2]) := by
  rw [runSumTerm]
  split_ifs
  · ring
  · rw [zero_mul]

/-- **The expected sum, over the traces**: the sum, over the trace before a step and the step,
of the step's term. -/
theorem runSum_eq_tsum (v : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (c : Free Q A α)
    (s : σ) : c.runSum env v s = ∑' T, ∑' x, runSumTerm env v c s T x := by
  induction c generalizing v s with
  | pure a => simp only [runSum, runSumTerm_pure, tsum_zero]
  | query q k ih =>
    have h₀ : ∑' x, runSumTerm env v (Free.query q k) s [] x =
        ∑' z : A q × σ, Pr{let y ← (env q).run s}[y = z] * v [] q s z.1 z.2 := by
      rw [tsum_sigma_eq_single q _ fun x hx ↦ runSumTerm_query_nil_of_ne env v q k s hx]
      simp only [runSumTerm_query_nil]
    have h₁ : ∑' x₀, ∑' T, ∑' x, runSumTerm env v (Free.query q k) s (x₀ :: T) x =
        ∑' z : A q × σ, Pr{let y ← (env q).run s}[y = z] *
          (k z.1).runSum env (fun τ ↦ v (⟨q, z.1⟩ :: τ)) z.2 := by
      rw [tsum_sigma_eq_single q _ fun x₀ hx₀ ↦ ?_]
      · simp only [runSumTerm_query_cons, ENNReal.tsum_mul_left, ← ih]
      · simp only [runSumTerm_query_cons_of_ne env v q k s hx₀, tsum_zero]
    rw [tsum_list_eq, h₀, h₁, runSum, ← tsum_add]
    exact tsum_congr fun z ↦ mul_add _ _ _

end Run

end Free

end Rpm

namespace Common.Interactive

open Rpm Rpm.Free

variable {Q : Type} {A : Q → Type} {α β σ Ω Ω' G : Type}

/-! ## The posterior -/

/-- **The posterior, as a product.** The run with the secret drawn first returns the trace `T`
and the result `a`, with the secret in `R`, with the probability that the strategy follows the
transcript of `T` to `a` with its secret in `R`, times the weight of `T`, which is the
environment's alone. -/
theorem posterior_factor (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (T : Trace Q A σ) (a : α) (R : Ω → Prop) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[y = (T, a) ∧ R ρ] =
      Pr{let ρ ← μ}[(P ρ).Follows T.transcript a ∧ R ρ] * T.weight env s := by
  classical
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ρ ↦ ?_
  by_cases hR : R ρ
  · simp only [hR, and_true, prEvent_runTrace_eq]
    split_ifs <;> simp
  · simp only [hR, and_false, ite_false, zero_mul]
    exact mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h)

/-- **The posterior.** Given the trace `T` and the result `a` of the run, the secret is in `R`
with the probability `μ` gives `R` given that the strategy follows the transcript of `T` to `a`,
in every environment: the two conditional probabilities, with their denominators multiplied
out. -/
theorem posterior (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (T : Trace Q A σ) (a : α) (R : Ω → Prop) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[y = (T, a) ∧ R ρ] *
        Pr{let ρ ← μ}[(P ρ).Follows T.transcript a] =
      Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[y = (T, a)] *
        Pr{let ρ ← μ}[(P ρ).Follows T.transcript a ∧ R ρ] := by
  have h := posterior_factor μ P env s T a fun _ ↦ True
  simp only [and_true] at h
  rw [posterior_factor, h]
  ring

/-- The point mass of the run with its trace, the secret forgotten. -/
theorem prEvent_bind_runTrace_eq (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (T : Trace Q A σ) (a : α) :
    Pr{let y ← μ >>= fun ρ ↦ (P ρ).runTrace env s}[y = (T, a)] =
      Pr{let ρ ← μ}[(P ρ).Follows T.transcript a] * T.weight env s := by
  have h := posterior_factor μ P env s T a fun _ ↦ True
  simp only [and_true] at h
  rw [map_bind, h]

/-- **The secret drawn last.** Let `sample τ a` draw from `μ` conditioned on the strategy
following `τ` to `a`. Drawing the secret first and running the strategy gives the trace, the
result and the secret the joint law of: running the strategy on a secret that is then forgotten,
and drawing the secret from the posterior of the transcript and the result at the end. -/
theorem posterior_resample (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (sample : Transcript Q A → α → ProbComp Ω)
    (hsample : ∀ τ a (R : Ω → Prop),
      Pr{let ρ ← sample τ a}[R ρ] * Pr{let ρ ← μ}[(P ρ).Follows τ a] =
        Pr{let ρ ← μ}[(P ρ).Follows τ a ∧ R ρ])
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    (do
      let ρ ← μ
      let y ← (P ρ).runTrace env s
      pure (y, ρ)) =ᵈ
    (do
      let ρ' ← μ
      let y ← (P ρ').runTrace env s
      let ρ ← sample y.1.transcript y.2
      pure (y, ρ)) := by
  refine evalDistEq_of_forall_prEvent_eq_output fun x ↦ ?_
  obtain ⟨⟨T, a⟩, ρ₀⟩ := x
  have hinj : Function.Injective fun ρ : Ω ↦ (((T, a), ρ) : (Trace Q A σ × α) × Ω) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hl : Pr{let z ← (do
        let ρ ← μ
        let y ← (P ρ).runTrace env s
        pure (y, ρ))}[z = ((T, a), ρ₀)] =
      Pr{let ρ ← μ}[(P ρ).Follows T.transcript a ∧ ρ = ρ₀] * T.weight env s := by
    rw [← posterior_factor μ P env s T a (· = ρ₀)]
    simp only [map_bind, bind_pure_comp, Functor.map_map, Prod.mk.injEq]
  have hr : (do
        let ρ' ← μ
        let y ← (P ρ').runTrace env s
        let ρ ← sample y.1.transcript y.2
        pure (y, ρ)) =
      (μ >>= fun ρ ↦ (P ρ).runTrace env s) >>= fun y ↦
        (fun ρ ↦ (y, ρ)) <$> sample y.1.transcript y.2 := by
    simp only [bind_assoc, bind_pure_comp]
  rw [hl, hr, prEvent_bind_eq_mul_of_unique _ _ (T, a), prEvent_bind_runTrace_eq,
    prEvent_map_injective _ hinj ρ₀, ← hsample]
  · ring
  · intro y _ hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨ρ, _, hρ⟩ := hy
    exact (Prod.ext_iff.mp hρ).1

/-! ## Adaptive lifting -/

/-- **Fixed-answer equivalence** of two strategies with their secrets' laws: every transcript
with every result is followed with the same probability. With every answer type inhabited, their
transcripts and results have the same law against every deterministic answerer
(`fixedAnswerEquiv_iff_play`). -/
def FixedAnswerEquiv (μ : ProbComp Ω) (P : Ω → Free Q A α) (μ' : ProbComp Ω')
    (P' : Ω' → Free Q A α) : Prop :=
  ∀ τ a, Pr{let ρ ← μ}[(P ρ).Follows τ a] = Pr{let ρ ← μ'}[(P' ρ).Follows τ a]

theorem FixedAnswerEquiv.refl (μ : ProbComp Ω) (P : Ω → Free Q A α) :
    FixedAnswerEquiv μ P μ P :=
  fun _ _ ↦ rfl

theorem FixedAnswerEquiv.symm {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (h : FixedAnswerEquiv μ P μ' P') : FixedAnswerEquiv μ' P' μ P :=
  fun τ a ↦ (h τ a).symm

theorem FixedAnswerEquiv.trans {Ω'' : Type} {μ : ProbComp Ω} {P : Ω → Free Q A α}
    {μ' : ProbComp Ω'} {P' : Ω' → Free Q A α} {μ'' : ProbComp Ω''} {P'' : Ω'' → Free Q A α}
    (h : FixedAnswerEquiv μ P μ' P') (h' : FixedAnswerEquiv μ' P' μ'' P'') :
    FixedAnswerEquiv μ P μ'' P'' :=
  fun τ a ↦ (h τ a).trans (h' τ a)

/-- **Fixed-answer equivalence from maps of the secrets.** The strategies are equivalent if, for
each transcript and result, a map of the secrets carries the first law to the second and a secret
of the first strategy that follows the transcript to the result to one of the second, and back.
The map may depend on the transcript: on its answers, for a strategy shifted by them. -/
theorem fixedAnswerEquiv_of_map {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α}
    (h : ∀ τ a, ∃ f : Ω → Ω', f <$> μ =ᵈ μ' ∧ ∀ ρ, (P ρ).Follows τ a ↔ (P' (f ρ)).Follows τ a) :
    FixedAnswerEquiv μ P μ' P' := fun τ a ↦ by
  obtain ⟨f, hf, hP⟩ := h τ a
  rw [prEvent_congr _ _ _ hP, ← hf.prEvent_eq, prEvent_map]

/-- **Fixed-answer equivalence is equality of the transcripts' laws against every deterministic
answerer.** -/
theorem fixedAnswerEquiv_iff_play [∀ q, Nonempty (A q)] (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (μ' : ProbComp Ω') (P' : Ω' → Free Q A α) :
    FixedAnswerEquiv μ P μ' P' ↔
      ∀ h : Answerer Q A, (fun ρ ↦ (P ρ).play h) <$> μ =ᵈ (fun ρ ↦ (P' ρ).play h) <$> μ' := by
  classical
  have hplay : ∀ {Ω : Type} (μ : ProbComp Ω) (P : Ω → Free Q A α) (h : Answerer Q A) τ a,
      Pr{let y ← (fun ρ ↦ (P ρ).play h) <$> μ}[y = (τ, a)] =
        if Answerer.Agrees h τ then Pr{let ρ ← μ}[(P ρ).Follows τ a] else 0 := by
    intro Ω μ P h τ a
    rw [prEvent_map]
    split_ifs with hA
    · exact prEvent_congr _ _ _ fun ρ ↦ by rw [play_eq_iff, and_iff_right hA]
    · exact prEvent_eq_zero_of_forall_not _ _ fun ρ hρ ↦ hA (play_eq_iff.mp hρ).1
  refine ⟨fun hE h ↦ evalDistEq_of_forall_prEvent_eq_output fun y ↦ ?_, fun hE τ a ↦ ?_⟩
  · rw [hplay, hplay, hE]
  · obtain ⟨h, hh⟩ := exists_agrees τ
    have := (hE h).prEvent_eq (· = (τ, a))
    rwa [hplay, hplay, ite_eq_left hh, ite_eq_left hh] at this

/-- **Adaptive lifting, for the traces.** Fixed-answer equivalent strategies give the trace and
the result the same law in every environment, from every state. -/
theorem runTrace_evalDistEq {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (h : FixedAnswerEquiv μ P μ' P')
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    (μ >>= fun ρ ↦ (P ρ).runTrace env s) =ᵈ (μ' >>= fun ρ ↦ (P' ρ).runTrace env s) :=
  evalDistEq_of_forall_prEvent_eq_output fun y ↦ by
    rw [prEvent_bind_runTrace_eq, prEvent_bind_runTrace_eq, h]

/-- **Adaptive lifting.** Fixed-answer equivalent strategies give the result and the final state
the same law in every environment, from every state. -/
theorem adaptive_equiv {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (h : FixedAnswerEquiv μ P μ' P')
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    (μ >>= fun ρ ↦ ((P ρ).interp env).run s) =ᵈ (μ' >>= fun ρ ↦ ((P' ρ).interp env).run s) := by
  simp only [interp_run_eq_map_runTrace, ← map_bind]
  exact (runTrace_evalDistEq h env s).map _

section Cut

variable {γ δ : Type}

/-- A computation on a result, run on `some` result and skipped on `none`. -/
private def onSome (post : δ → ProbComp β) (o : Option δ) : ProbComp (Option β) :=
  o.elim (pure none) fun z ↦ some <$> post z

private theorem prEvent_onSome_some (post : δ → ProbComp β) (p : β → Prop) (z : δ) :
    Pr{let b ← onSome post (some z)}[∃ b', b = some b' ∧ p b'] = Pr{let b ← post z}[p b] := by
  rw [onSome, Option.elim_some, prEvent_map]
  exact prEvent_congr _ _ _ fun b ↦ by simp

private theorem prEvent_onSome_none (post : δ → ProbComp β) (p : β → Prop) :
    Pr{let b ← onSome post none}[∃ b', b = some b' ∧ p b'] = 0 := by
  classical
  rw [onSome, Option.elim_none, prEvent_pure]
  simp

open Classical in
/-- An event after a computation is at most the event after the computation cut where `isBad`,
plus the probability of `isBad`. -/
private theorem prEvent_bind_le_cut_add (Y : ProbComp γ) (out : γ → δ) (isBad : γ → Prop)
    (post : δ → ProbComp β) (p : β → Prop) :
    Pr{let b ← (out <$> Y) >>= post}[p b] ≤
      Pr{let b ← ((fun y ↦ if isBad y then none else some (out y)) <$> Y) >>= onSome post}[
          ∃ b', b = some b' ∧ p b'] + Pr{let y ← Y}[isBad y] := by
  have key : ∀ y, Pr{let b ← post (out y)}[p b] ≤
      Pr{let b ← onSome post (if isBad y then none else some (out y))}[∃ b', b = some b' ∧ p b'] +
        Pr{let y' ← (pure y : ProbComp γ)}[isBad y'] := fun y ↦ by
    by_cases hy : isBad y
    · rw [prEvent_pure, ite_eq_left hy, ite_eq_left hy]
      exact (prEvent_le_one _).trans le_add_self
    · rw [ite_eq_right hy, prEvent_onSome_some]
      exact le_self_add
  have h := prEvent_bind_le_add_of_forall_le Y _ _ pure p _ isBad key
  rw [bind_pure] at h
  rw [bind_map_left, bind_map_left]
  exact h

open Classical in
/-- The event after the computation cut where `isBad` is at most the event after the
computation. -/
private theorem prEvent_bind_cut_le (Y : ProbComp γ) (out : γ → δ) (isBad : γ → Prop)
    (post : δ → ProbComp β) (p : β → Prop) :
    Pr{let b ← ((fun y ↦ if isBad y then none else some (out y)) <$> Y) >>= onSome post}[
        ∃ b', b = some b' ∧ p b'] ≤ Pr{let b ← (out <$> Y) >>= post}[p b] := by
  rw [bind_map_left, bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun y ↦ ?_
  by_cases hy : isBad y
  · rw [ite_eq_left hy, prEvent_onSome_none]
    exact zero_le
  · rw [ite_eq_right hy, prEvent_onSome_some]

end Cut

/-- **Adaptive lifting until bad, for the cut runs.** If the strategies cut at the first bad
history are fixed-answer equivalent, the two runs cut at a bad history have the same law in every
environment, from every state. -/
theorem runCut_evalDistEq {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    (μ >>= fun ρ ↦ (P ρ).runCut env bad s) =ᵈ (μ' >>= fun ρ ↦ (P' ρ).runCut env bad s) :=
  calc (μ >>= fun ρ ↦ (P ρ).runCut env bad s)
      =ᵈ (μ >>= fun ρ ↦ (fun z ↦ z.1.map (·, z.2)) <$> (((P ρ).trim bad).interp env).run s) :=
        EvalDistEq.bind_right _ fun ρ ↦ (map_run_trim_evalDistEq env bad (P ρ) s).symm
    _ =ᵈ (μ' >>= fun ρ ↦ (fun z ↦ z.1.map (·, z.2)) <$>
          (((P' ρ).trim bad).interp env).run s) := by
        simp only [← map_bind]
        exact (adaptive_equiv h env s).map _
    _ =ᵈ (μ' >>= fun ρ ↦ (P' ρ).runCut env bad s) :=
        EvalDistEq.bind_right _ fun ρ ↦ map_run_trim_evalDistEq env bad (P' ρ) s

/-- The history turns bad with the same probability in both runs. -/
theorem prEvent_everBad_eq {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[EverBad bad y.1.transcript] =
      Pr{let ρ ← μ'; let y ← (P' ρ).runTrace env s}[EverBad bad y.1.transcript] := by
  have h := (runCut_evalDistEq bad h env s).prEvent_eq (· = none)
  simpa only [runCut, map_bind, Functor.map_map, Trace.cut_eq_none_iff] using h

/-- **Adaptive lifting until bad.** If the strategies cut at the first bad history are
fixed-answer equivalent, then in every environment and from every state the two runs, followed by
any computation `post` on the result and the final state, give every event probabilities within
the probability that the history of the second run turns bad. -/
theorem adaptive_equiv_untilBad {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) (post : α × σ → ProbComp β)
    (p : β → Prop) :
    Pr{let ρ ← μ; let z ← ((P ρ).interp env).run s; let b ← post z}[p b] ≤
      Pr{let ρ ← μ'; let z ← ((P' ρ).interp env).run s; let b ← post z}[p b] +
        Pr{let ρ ← μ'; let y ← (P' ρ).runTrace env s}[EverBad bad y.1.transcript] := by
  classical
  have hrun : ∀ {Ω : Type} (μ : ProbComp Ω) (P : Ω → Free Q A α),
      Pr{let ρ ← μ; let z ← ((P ρ).interp env).run s; let b ← post z}[p b] =
        Pr{let b ← ((fun y ↦ (y.2, Trace.finalState s y.1)) <$>
          (μ >>= fun ρ ↦ (P ρ).runTrace env s)) >>= post}[p b] := fun μ P ↦ by
    simp only [interp_run_eq_map_runTrace, map_bind, bind_map_left, bind_assoc]
  have hcut : Trace.cut bad s <$> (μ >>= fun ρ ↦ (P ρ).runTrace env s) =ᵈ
      Trace.cut bad s <$> (μ' >>= fun ρ ↦ (P' ρ).runTrace env s) := by
    simpa only [runCut, map_bind] using runCut_evalDistEq bad h env s
  have hbad := prEvent_everBad_eq bad h env s
  simp only [← map_bind] at hbad
  rw [hrun, hrun, ← map_bind]
  refine (prEvent_bind_le_cut_add _ _
    (fun y : Trace Q A σ × α ↦ EverBad bad y.1.transcript) post p).trans ?_
  rw [hbad]
  refine add_le_add (le_trans (le_of_eq ?_)
    (prEvent_bind_cut_le _ _ (fun y : Trace Q A σ × α ↦ EverBad bad y.1.transcript) post p)) le_rfl
  exact (hcut.bind_left _).prEvent_eq _

/-- **Fixed-answer equivalence of the cut strategies**, from the strategies themselves: along
every history that never turns bad, the two strategies follow it to each result, and reach each
next move after it, with the same probability. -/
theorem fixedAnswerEquiv_trim {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (hfollows : ∀ τ a, ¬EverBad bad τ →
      Pr{let ρ ← μ}[(P ρ).Follows τ a] = Pr{let ρ ← μ'}[(P' ρ).Follows τ a])
    (hreaches : ∀ τ q, ¬EverBad bad τ →
      Pr{let ρ ← μ}[(P ρ).Reaches τ q] = Pr{let ρ ← μ'}[(P' ρ).Reaches τ q]) :
    FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad) := by
  intro τ o
  cases o with
  | some a =>
    simp only [follows_trim_some_iff]
    by_cases hτ : EverBad bad τ
    · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h.2 hτ,
        prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h.2 hτ]
    · simpa only [hτ, not_false_eq_true, and_true] using hfollows τ a hτ
  | none =>
    simp only [follows_trim_none_iff]
    by_cases hτ : FirstBad bad τ
    · simp only [hτ, true_and]
      rcases List.eq_nil_or_concat' τ with rfl | ⟨τ₀, x, rfl⟩
      · have hnil : ∀ c : Free Q A α, (∃ c', c.After [] c') ↔ True :=
          fun c ↦ iff_true_intro ⟨c, .nil c⟩
        simp only [hnil, prEvent_true_eq_one]
      · have hgood : ¬EverBad bad τ₀ := by
          rintro ⟨τ', h₁, h₂⟩
          have hlen := h₁.length_le
          rw [hτ.2 τ' (h₁.trans (List.prefix_append _ _)) h₂, List.length_append,
            List.length_singleton] at hlen
          omega
        simp only [exists_after_concat_iff]
        exact hreaches τ₀ x.1 hgood
    · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ hτ h.1,
        prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ hτ h.1]

/-! ## Unpredictability -/

section Sums

variable {γ κ X Y : Type}

private theorem tsum_mul_tsum_comm (c : Ω → ℝ≥0∞) (f : Ω → X → Y → ℝ≥0∞) :
    ∑' ρ, c ρ * ∑' T, ∑' x, f ρ T x = ∑' T, ∑' x, ∑' ρ, c ρ * f ρ T x := by
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun T ↦ tsum_comm

open Classical in
/-- A bound on a conditional probability, summed against a weight. -/
private theorem tsum_ite_le (μ : ProbComp Ω) (R H : Ω → Prop) (wv W : ℝ≥0∞)
    (h : Pr{let ρ ← μ}[R ρ ∧ H ρ] ≤ wv * Pr{let ρ ← μ}[R ρ]) :
    ∑' ρ, Pr{let y ← μ}[y = ρ] * ((if R ρ then (if H ρ then 1 else 0) else 0) * W) ≤
      ∑' ρ, Pr{let y ← μ}[y = ρ] * ((if R ρ then wv else 0) * W) :=
  calc ∑' ρ, Pr{let y ← μ}[y = ρ] * ((if R ρ then (if H ρ then 1 else 0) else 0) * W)
      = ∑' ρ, (if R ρ ∧ H ρ then Pr{let y ← μ}[y = ρ] else 0) * W :=
        tsum_congr fun ρ ↦ by by_cases h₁ : R ρ <;> by_cases h₂ : H ρ <;> simp [h₁, h₂]
    _ = Pr{let ρ ← μ}[R ρ ∧ H ρ] * W := by rw [ENNReal.tsum_mul_right, ← prEvent_eq_tsum_ite]
    _ ≤ wv * Pr{let ρ ← μ}[R ρ] * W := mul_le_mul' h le_rfl
    _ = ∑' ρ, wv * (if R ρ then Pr{let y ← μ}[y = ρ] else 0) * W := by
        rw [prEvent_eq_tsum_ite, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ∑' ρ, Pr{let y ← μ}[y = ρ] * ((if R ρ then wv else 0) * W) :=
        tsum_congr fun ρ ↦ by
          by_cases h₁ : R ρ
          · simp only [h₁, ↓reduceIte]
            ring
          · simp only [h₁, ↓reduceIte, mul_zero, zero_mul]

/-- **The union bound over a list**: if each event of the list has probability at most `ε`, one
of them holds with probability at most the length of the list times `ε`. -/
theorem prEvent_exists_mem_list_le (mx : ProbComp γ) (L : List κ) (p : κ → γ → Prop)
    {ε : ℝ≥0∞} (h : ∀ g ∈ L, Pr{let x ← mx}[p g x] ≤ ε) :
    Pr{let x ← mx}[∃ g ∈ L, p g x] ≤ L.length * ε := by
  induction L with
  | nil =>
    exact (prEvent_eq_zero_of_forall_not _ _ fun x ⟨_, hg, _⟩ ↦
      absurd hg List.not_mem_nil).le.trans zero_le
  | cons g L ih =>
    calc Pr{let x ← mx}[∃ g' ∈ g :: L, p g' x]
        = Pr{let x ← mx}[p g x ∨ ∃ g' ∈ L, p g' x] := prEvent_congr _ _ _ fun x ↦ by simp
      _ ≤ Pr{let x ← mx}[p g x] + Pr{let x ← mx}[∃ g' ∈ L, p g' x] := prEvent_or_le _ _ _
      _ ≤ ε + L.length * ε :=
        add_le_add (h g List.mem_cons_self) (ih fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))
      _ = (g :: L).length * ε := by
        rw [List.length_cons]
        push_cast
        ring

end Sums

open Classical in
/-- **The expected number of hits is at most the expected sum of the bounds.** If, given that the
strategy reaches `q` after `τ`, a step hits with probability at most `w` of the step, then the
expected number of steps that hit the secret is at most the expected sum of `w` over the
steps. -/
theorem tsum_runSum_le (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q))
    (hit : Ω → Transcript Q A → (q : Q) → σ → A q → σ → Prop)
    (w : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞)
    (hw : ∀ τ q s r s', Pr{let ρ ← μ}[(P ρ).Reaches τ q ∧ hit ρ τ q s r s'] ≤
      w τ q s r s' * Pr{let ρ ← μ}[(P ρ).Reaches τ q])
    (s : σ) :
    ∑' ρ, Pr{let y ← μ}[y = ρ] *
        (P ρ).runSum env (fun τ q s r s' ↦ if hit ρ τ q s r s' then 1 else 0) s ≤
      ∑' ρ, Pr{let y ← μ}[y = ρ] * (P ρ).runSum env w s := by
  simp only [runSum_eq_tsum]
  rw [tsum_mul_tsum_comm, tsum_mul_tsum_comm]
  refine tsum_le_tsum fun T ↦ tsum_le_tsum fun x ↦ ?_
  simp only [runSumTerm_eq]
  exact tsum_ite_le μ (fun ρ ↦ (P ρ).Reaches (Trace.transcript T) x.1)
    (fun ρ ↦ hit ρ (Trace.transcript T) x.1 (Trace.finalState s T) x.2.1 x.2.2) _ _
    (hw _ _ _ _ _)

/-- **Unpredictability, with a potential.** Let `hit ρ τ q s r s'` say that the step of move `q`
after the history `τ`, which took the environment from `s` to `s'` with the answer `r`, hits the
secret `ρ`. Suppose that, given that the strategy reaches `q` after `τ`, the step hits with
probability at most `w τ q s r s'`, and that `Φ`, of the history and the state, pays for it: on
every step the environment can take, `w` of the step plus `Φ` after is at most `Φ` before. Then
some step of the run hits the secret with probability at most `Φ` at the start. -/
theorem prEvent_any_le_potential (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q))
    (hit : Ω → Transcript Q A → (q : Q) → σ → A q → σ → Prop)
    (w : Transcript Q A → (q : Q) → σ → A q → σ → ℝ≥0∞) (Φ : Transcript Q A → σ → ℝ≥0∞)
    (hw : ∀ τ q s r s', Pr{let ρ ← μ}[(P ρ).Reaches τ q ∧ hit ρ τ q s r s'] ≤
      w τ q s r s' * Pr{let ρ ← μ}[(P ρ).Reaches τ q])
    (hΦ : ∀ τ q s, ∀ z ∈ support ((env q).run s),
      w τ q s z.1 z.2 + Φ (τ ++ [⟨q, z.1⟩]) z.2 ≤ Φ τ s)
    (s : σ) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[y.1.Any (hit ρ) s] ≤ Φ [] s := by
  classical
  calc Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[y.1.Any (hit ρ) s]
      = ∑' ρ, Pr{let y ← μ}[y = ρ] *
          Pr{let y ← (P ρ).runTrace env s}[Trace.Any (hit ρ) s y.1] :=
        prEvent_bind_eq_tsum_prEvent _ _
    _ ≤ ∑' ρ, Pr{let y ← μ}[y = ρ] *
          (P ρ).runSum env (fun τ q s r s' ↦ if hit ρ τ q s r s' then 1 else 0) s :=
        tsum_le_tsum fun ρ ↦ mul_le_mul' le_rfl (prEvent_any_le_runSum env (hit ρ) (P ρ) s)
    _ ≤ ∑' ρ, Pr{let y ← μ}[y = ρ] * (P ρ).runSum env w s := tsum_runSum_le μ P env hit w hw s
    _ ≤ ∑' ρ, Pr{let y ← μ}[y = ρ] * Φ [] s :=
        tsum_le_tsum fun ρ ↦ mul_le_mul' le_rfl (runSum_le_potential env w Φ hΦ (P ρ) s)
    _ = Φ [] s := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **Unpredictability.** Let the environment make the guesses `guesses q s r s'` in the step of
move `q` that takes it from `s` to `s'` with the answer `r`, and let `hit ρ τ q g` say that the
guess `g`, made in the step of move `q` after the history `τ`, hits the secret `ρ`. Suppose that,
given that the strategy reaches `q` after `τ`, each guess hits with probability at most `δ`, and
that, on the states of an invariant the environment keeps, a step's guesses are paid from a
budget of the state: their number plus the budget after is at most the budget before. Then some
guess of the run hits the secret with probability at most the budget at the start times `δ`. -/
theorem secret_unpredictable (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (guesses : (q : Q) → σ → A q → σ → List G)
    (hit : Ω → Transcript Q A → Q → G → Prop) (δ : ℝ≥0∞)
    (hδ : ∀ τ q g, Pr{let ρ ← μ}[(P ρ).Reaches τ q ∧ hit ρ τ q g] ≤
      δ * Pr{let ρ ← μ}[(P ρ).Reaches τ q])
    (inv : σ → Prop) (budget : σ → ℕ)
    (hinv : ∀ q s, inv s → ∀ z ∈ support ((env q).run s), inv z.2)
    (hbudget : ∀ q s, inv s → ∀ z ∈ support ((env q).run s),
      (guesses q s z.1 z.2).length + budget z.2 ≤ budget s)
    (s : σ) (hs : inv s) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[
        y.1.Any (fun τ q s r s' ↦ ∃ g ∈ guesses q s r s', hit ρ τ q g) s] ≤ budget s * δ := by
  classical
  refine le_trans (prEvent_any_le_potential μ P env
    (fun ρ τ q s r s' ↦ ∃ g ∈ guesses q s r s', hit ρ τ q g)
    (fun _ q s r s' ↦ (guesses q s r s').length * δ)
    (fun _ s ↦ if inv s then budget s * δ else ⊤)
    (fun τ q s r s' ↦ ?_) (fun τ q s z hz ↦ ?_) s) (le_of_eq (ite_eq_left hs))
  · refine le_trans (prEvent_mono _ _
      (fun ρ ↦ ∃ g ∈ guesses q s r s', (P ρ).Reaches τ q ∧ hit ρ τ q g)
      fun ρ ⟨h, g, hg, hh⟩ ↦ ⟨g, hg, h, hh⟩) ?_
    rw [mul_assoc]
    exact prEvent_exists_mem_list_le _ _ _ fun g _ ↦ hδ τ q g
  · by_cases hs' : inv s
    · rw [ite_eq_left hs', ite_eq_left (hinv q s hs' z hz), ← add_mul]
      exact mul_le_mul' (by exact_mod_cast hbudget q s hs' z hz) le_rfl
    · rw [ite_eq_right hs']
      exact le_top

/-- **Unpredictability at the end of the run.** Let `post` run after the strategy, on the trace
and the result, and let `hit ρ y z` say that its outcome `z`, after the trace and the result `y`,
hits the secret `ρ`. If, given that the strategy follows the transcript to the result, each
outcome `post` can give hits with probability at most `ε`, then the outcome of `post` after the
run hits the secret with probability at most `ε`. -/
theorem secret_unpredictable_end {γ : Type} (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (post : Trace Q A σ × α → ProbComp γ)
    (hit : Ω → Trace Q A σ × α → γ → Prop) (ε : ℝ≥0∞)
    (hε : ∀ y, ∀ z ∈ support (post y),
      Pr{let ρ ← μ}[(P ρ).Follows y.1.transcript y.2 ∧ hit ρ y z] ≤
        ε * Pr{let ρ ← μ}[(P ρ).Follows y.1.transcript y.2])
    (s : σ) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s; let z ← post y}[hit ρ y z] ≤ ε := by
  classical
  have hW : ∀ ρ (y : Trace Q A σ × α), Pr{let y' ← (P ρ).runTrace env s}[y' = y] =
      if (P ρ).Follows y.1.transcript y.2 then Trace.weight env s y.1 else 0 :=
    fun ρ y ↦ prEvent_runTrace_eq env (P ρ) s y.1 y.2
  calc Pr{let ρ ← μ; let y ← (P ρ).runTrace env s; let z ← post y}[hit ρ y z]
      = ∑' ρ, Pr{let x ← μ}[x = ρ] * ∑' y, ∑' z,
          (if (P ρ).Follows y.1.transcript y.2 then (if hit ρ y z then 1 else 0) else 0) *
            (Trace.weight env s y.1 * Pr{let x ← post y}[x = z]) := by
        rw [prEvent_bind_eq_tsum_prEvent]
        refine tsum_congr fun ρ ↦ congrArg _ ?_
        rw [prEvent_bind_eq_tsum_prEvent]
        refine tsum_congr fun y ↦ ?_
        rw [hW, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun z ↦ ?_
        by_cases h₁ : (P ρ).Follows y.1.transcript y.2 <;> by_cases h₂ : hit ρ y z <;>
          simp [h₁, h₂]
    _ = ∑' y, ∑' z, ∑' ρ, Pr{let x ← μ}[x = ρ] *
          ((if (P ρ).Follows y.1.transcript y.2 then (if hit ρ y z then 1 else 0) else 0) *
            (Trace.weight env s y.1 * Pr{let x ← post y}[x = z])) := tsum_mul_tsum_comm _ _
    _ ≤ ∑' y, ∑' z, ∑' ρ, Pr{let x ← μ}[x = ρ] *
          ((if (P ρ).Follows y.1.transcript y.2 then ε else 0) *
            (Trace.weight env s y.1 * Pr{let x ← post y}[x = z])) := by
        refine tsum_le_tsum fun y ↦ tsum_le_tsum fun z ↦ ?_
        by_cases hz : z ∈ support (post y)
        · exact tsum_ite_le μ (fun ρ ↦ (P ρ).Follows y.1.transcript y.2) (fun ρ ↦ hit ρ y z) _ _
            (hε y z hz)
        · simp only [prEvent_eq_zero_of_not_mem_support _ hz, mul_zero, tsum_zero, le_refl]
    _ = ∑' ρ, Pr{let x ← μ}[x = ρ] * ∑' y, ∑' z,
          (if (P ρ).Follows y.1.transcript y.2 then ε else 0) *
            (Trace.weight env s y.1 * Pr{let x ← post y}[x = z]) :=
        (tsum_mul_tsum_comm _ _).symm
    _ = ∑' ρ, Pr{let x ← μ}[x = ρ] * ε := by
        refine tsum_congr fun ρ ↦ congrArg _ ?_
        calc ∑' y, ∑' z, (if (P ρ).Follows y.1.transcript y.2 then ε else 0) *
              (Trace.weight env s y.1 * Pr{let x ← post y}[x = z])
            = ∑' y, ε * Pr{let y' ← (P ρ).runTrace env s}[y' = y] := tsum_congr fun y ↦ by
              rw [hW]
              simp only [ENNReal.tsum_mul_left, tsum_prEvent_eq_one, mul_one]
              split_ifs <;> simp
          _ = ε := by rw [ENNReal.tsum_mul_left, tsum_prEvent_eq_one, mul_one]
    _ = ε := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end Common.Interactive
