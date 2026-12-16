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
  returns a trace `T` and a result `a` with the secret in `R` with probability
  `Pr[P ρ follows T to a, ρ ∈ R] * T.weight`, and the weight of `T` is the environment's alone.
  So given everything the environment sees, the secret has the law of `μ` conditioned on the
  strategy following the transcript (`Free.Follows`), in every environment.
* **Adaptive lifting** (`adaptive_equiv`, `adaptive_equiv_untilBad`). Two strategies with their
  secrets' laws are fixed-answer equivalent (`FixedAnswerEquiv`) when every transcript with every
  result is followed with the same probability, which says that their transcripts have the same
  law against every deterministic answerer (`fixedAnswerEquiv_iff_play`). They then have the same
  law of the result and the final state in every environment. If only the strategies cut at the
  first bad history (`Free.trim`) are equivalent, the two runs, followed by any computation, give
  every event probabilities within the probability that the history turns bad.
* **Unpredictability** (`secret_unpredictable`, `prEvent_any_le_potential`). If, given any history
  and the pending move, a guess hits the secret with probability at most `δ`, the guesses the
  environment makes along the run, at most `N` of them, hit with probability at most `N * δ`.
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

/-- **A history turns bad**: one of its prefixes, itself included, is bad. -/
def EverBad (bad : Transcript Q A → Prop) (τ : Transcript Q A) : Prop := ∃ τ', τ' <+: τ ∧ bad τ'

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

open Classical in
/-- **The computation cut at the first bad history**: it runs as `c` while no prefix of the
history is bad and returns `some` of the result of `c`; at the first bad prefix it returns `none`
and asks nothing more. -/
noncomputable def trim : (Transcript Q A → Prop) → Free Q A α → Free Q A (Option α)
  | bad, .pure a => if bad [] then .pure none else .pure (some a)
  | bad, .query q k =>
    if bad [] then .pure none else .query q fun r ↦ trim (fun τ ↦ bad (⟨q, r⟩ :: τ)) (k r)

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
      · rw [Trace.transcript_cons, ite_eq_right (not_follows_query_cons_of_ne hq), prEvent_bind_eq_tsum]
        refine tsum_eq_zero_iff.mpr fun z ↦ mul_eq_zero_of_right _ ?_
        rw [prEvent_map]
        exact prEvent_eq_zero_of_forall_not _ _ fun y h ↦
          hq (Sigma.mk.inj (List.head_eq_of_cons_eq (Prod.ext_iff.mp h).1)).1.symm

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
  sorry

/-- The history turns bad with the same probability in both runs. -/
theorem prEvent_everBad_eq {μ : ProbComp Ω} {P : Ω → Free Q A α} {μ' : ProbComp Ω'}
    {P' : Ω' → Free Q A α} (bad : Transcript Q A → Prop)
    (h : FixedAnswerEquiv μ (fun ρ ↦ (P ρ).trim bad) μ' (fun ρ ↦ (P' ρ).trim bad))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[EverBad bad y.1.transcript] =
      Pr{let ρ ← μ'; let y ← (P' ρ).runTrace env s}[EverBad bad y.1.transcript] := by
  sorry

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
  sorry

/-! ## Unpredictability -/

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
  sorry

/-- **Unpredictability.** Let the environment make the guesses `guesses q s r s'` in the step of
move `q` that takes it from `s` to `s'` with the answer `r`, and let `hit ρ τ q g` say that the
guess `g`, made in the step of move `q` after the history `τ`, hits the secret `ρ`. Suppose that,
given that the strategy reaches `q` after `τ`, each guess hits with probability at most `δ`, and
that a step's guesses are paid from a budget of the state: their number plus the budget after is
at most the budget before. Then some guess of the run hits the secret with probability at most
the budget at the start times `δ`. -/
theorem secret_unpredictable (μ : ProbComp Ω) (P : Ω → Free Q A α)
    (env : (q : Q) → StateT σ ProbComp (A q)) (guesses : (q : Q) → σ → A q → σ → List G)
    (hit : Ω → Transcript Q A → Q → G → Prop) (δ : ℝ≥0∞)
    (hδ : ∀ τ q g, Pr{let ρ ← μ}[(P ρ).Reaches τ q ∧ hit ρ τ q g] ≤
      δ * Pr{let ρ ← μ}[(P ρ).Reaches τ q])
    (budget : σ → ℕ)
    (hbudget : ∀ q s, ∀ z ∈ support ((env q).run s),
      (guesses q s z.1 z.2).length + budget z.2 ≤ budget s)
    (s : σ) :
    Pr{let ρ ← μ; let y ← (P ρ).runTrace env s}[
        y.1.Any (fun τ q s r s' ↦ ∃ g ∈ guesses q s r s', hit ρ τ q g) s] ≤ budget s * δ := by
  sorry

end Common.Interactive
