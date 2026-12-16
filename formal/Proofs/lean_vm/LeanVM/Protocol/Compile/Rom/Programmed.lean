/-
  LeanVM.Protocol.Compile.Rom.Programmed

  The logged random oracle with the left oracle programmed on a sub-domain by a fixed function,
  and the adversary-then-verifier experiment against it.
-/

module

public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle

/-!
# The logged random oracle, programmed on a sub-domain

`Rom.loggedROProg S O` is `Rom.loggedRO` with the left oracle programmed on the inputs that
satisfy `S` by the fixed function `O : D₁ → R₁`: a fresh left query at `x` with `S x` is answered
`O x`, with no draw, and the entry `(x, O x)` is appended to the log as any fresh answer is. Every
other query is `loggedRO`'s. A left entry of the log whose input satisfies `S` is a *programmed
entry*: it is told from the drawn ones by its input.

`Rom.logExperimentProg S O A V` is `Rom.logExperiment A V` against `loggedROProg S O`. It is the
experiment the random-oracle theorem of the compiled verifier is proved for, at every fixed `O`
(`LeanVM.Protocol.Compile.Rom.SoundG`). With `O` uniform on the inputs that satisfy `S`, it is
`logExperiment`.

* `progAnswer S O`: the programmed answer of a query, if it has one.
* `loggedROProg_run`: one query, by cases on the log and on `progAnswer`.
* `ProgLog S O ℓ`: every programmed entry of `ℓ` holds `O`'s answer; every log the experiment
  reaches does (`progLog_of_mem_support`).
* `loggedROProg_false`: programming nothing is `loggedRO`.
-/

namespace LeanVM.Protocol

open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

namespace Rom

variable {D₁ R₁ D₂ R₂ : Type}

/-- The programmed answer of a query, when the left oracle is programmed by `O` on the inputs that
satisfy `S`: `O x` at a left input `x` with `S x`, none at any other query. -/
def progAnswer (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) :
    (t : D₁ ⊕ D₂) → Option ((Spec₂ D₁ R₁ D₂ R₂).Range t)
  | .inl x => if S x then some (O x) else none
  | .inr _ => none

@[simp] theorem progAnswer_inl (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) (x : D₁) :
    progAnswer (D₂ := D₂) (R₂ := R₂) S O (.inl x) = if S x then some (O x) else none := rfl

@[simp] theorem progAnswer_inr (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) (s : D₂) :
    progAnswer (R₂ := R₂) S O (.inr s) = none := rfl

/-- Every programmed entry of the log holds `O`'s answer. -/
def ProgLog (S : D₁ → Prop) (O : D₁ → R₁) (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) : Prop :=
  ∀ x u, .inl (x, u) ∈ ℓ → S x → u = O x

theorem progLog_nil (S : D₁ → Prop) (O : D₁ → R₁) :
    ProgLog S O ([] : List (LogEntry D₁ R₁ D₂ R₂)) := fun _ _ h ↦ by simp at h

/-- A log with one more entry keeps its programmed entries at `O`'s answers if the entry is no
programmed entry or holds `O`'s answer. -/
theorem ProgLog.append {S : D₁ → Prop} {O : D₁ → R₁} {ℓ : List (LogEntry D₁ R₁ D₂ R₂)}
    (h : ProgLog S O ℓ) {e : LogEntry D₁ R₁ D₂ R₂}
    (he : ∀ x u, e = .inl (x, u) → S x → u = O x) : ProgLog S O (ℓ ++ [e]) := by
  intro x u hm hS
  rcases List.mem_append.mp hm with hm | hm
  · exact h x u hm hS
  · exact he x u (List.mem_singleton.mp hm).symm hS

/-- A prefix of a log whose programmed entries hold `O`'s answers has the same property. -/
theorem ProgLog.of_prefix {S : D₁ → Prop} {O : D₁ → R₁} {ℓ ℓ' : List (LogEntry D₁ R₁ D₂ R₂)}
    (h : ProgLog S O ℓ') (hp : ℓ <+: ℓ') : ProgLog S O ℓ :=
  fun x u hm hS ↦ h x u (hp.subset hm) hS

variable [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁] [SampleableType R₂]

/-- **The logged random oracle, programmed on `S` by `O`**: a query the log answers gets that
answer; a fresh left query at an input that satisfies `S` gets `O`'s answer, with no draw; any
other fresh query gets a uniform answer. Every fresh answer is appended at the end of the log. -/
def loggedROProg (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) :
    QueryImpl (Spec₂ D₁ R₁ D₂ R₂) (StateT (List (LogEntry D₁ R₁ D₂ R₂)) ProbComp) :=
  fun t ↦ StateT.mk fun ℓ ↦
    match logLookup ℓ t with
    | some u => pure (u, ℓ)
    | none => match progAnswer S O t with
      | some u => pure (u, logRecord ℓ t u)
      | none => ($ᵗ (Spec₂ D₁ R₁ D₂ R₂).Range t) >>= fun u ↦ pure (u, logRecord ℓ t u)

/-- One query of `loggedROProg`, by cases on the log's answer and on the programmed answer. -/
theorem loggedROProg_run (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) (t : D₁ ⊕ D₂)
    (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) :
    (loggedROProg (R₂ := R₂) S O t).run ℓ =
      match logLookup ℓ t with
      | some u => pure (u, ℓ)
      | none => match progAnswer S O t with
        | some u => pure (u, logRecord ℓ t u)
        | none => ($ᵗ (Spec₂ D₁ R₁ D₂ R₂).Range t) >>= fun u ↦ pure (u, logRecord ℓ t u) := rfl

/-- Programming nothing is `loggedRO`. -/
theorem loggedROProg_false (O : D₁ → R₁) :
    loggedROProg (D₂ := D₂) (R₂ := R₂) (fun _ ↦ False) O = loggedRO := by
  funext t
  rcases t with x | s <;> rfl

/-- **The experiment against the programmed oracle**: the adversary `A` runs against
`loggedROProg S O` from the empty log, then the verifier `V` on the adversary's output continues
with the same log. The outcome is the adversary's output, the verdict, and the final log. -/
noncomputable def logExperimentProg {α : Type} (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    ProbComp ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂)) :=
  (simulateQ (loggedROProg S O) (A >>= fun a ↦ (a, ·) <$> V a)).run []

/-- The experiment that programs nothing is `logExperiment`. -/
theorem logExperimentProg_false {α : Type} (O : D₁ → R₁) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    logExperimentProg (fun _ ↦ False) O A V = logExperiment A V := by
  rw [logExperimentProg, loggedROProg_false, logExperiment]

/-- One query of `loggedROProg` from a log whose programmed entries hold `O`'s answers ends at
such a log, which extends the first. -/
theorem progLog_of_mem_support_query (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁)
    (t : D₁ ⊕ D₂) {ℓ : List (LogEntry D₁ R₁ D₂ R₂)} (hℓ : ProgLog S O ℓ)
    {p : (Spec₂ D₁ R₁ D₂ R₂).Range t × List (LogEntry D₁ R₁ D₂ R₂)}
    (hp : p ∈ support ((loggedROProg S O t).run ℓ)) : ProgLog S O p.2 := by
  rw [loggedROProg_run] at hp
  rcases hl : logLookup ℓ t with _ | u
  · rw [hl] at hp
    rcases t with x | s
    · by_cases hS : S x
      · simp only [progAnswer_inl, hS, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact hℓ.append fun x' u' he _ ↦ by cases he; rfl
      · simp only [progAnswer_inl, hS, ↓reduceIte, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hp
        obtain ⟨u, -, rfl⟩ := hp
        exact hℓ.append fun x' u' he hS' ↦ by cases he; exact absurd hS' hS
    · simp only [progAnswer_inr, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨u, -, rfl⟩ := hp
      exact hℓ.append fun x' u' he _ ↦ by cases he
  · rw [hl] at hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hℓ

/-- **Every log a run against the programmed oracle reaches holds `O`'s answers at its programmed
entries**, if the log it starts from does. -/
theorem progLog_of_mem_support (S : D₁ → Prop) [DecidablePred S] (O : D₁ → R₁) {β : Type}
    (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) β) :
    ∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (z : β × List (LogEntry D₁ R₁ D₂ R₂)), ProgLog S O ℓ →
      z ∈ support ((simulateQ (loggedROProg S O) oa).run ℓ) → ProgLog S O z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro ℓ z hℓ hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hℓ
  | query_bind t mx ih =>
    intro ℓ z hℓ hz
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [OracleQuery.input_query, monadLift_self] at hz
    change z ∈ support ((loggedROProg S O t).run ℓ >>= fun p ↦
      (simulateQ (loggedROProg S O) (mx p.1)).run p.2) at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact ih p.1 p.2 z (progLog_of_mem_support_query S O t hℓ hp) hz

/-- Every log the programmed experiment reaches holds `O`'s answers at its programmed entries. -/
theorem progLog_of_mem_support_logExperimentProg {α : Type} (S : D₁ → Prop) [DecidablePred S]
    (O : D₁ → R₁) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    {z : (α × Bool) × List (LogEntry D₁ R₁ D₂ R₂)} (hz : z ∈ support (logExperimentProg S O A V)) :
    ProgLog S O z.2 :=
  progLog_of_mem_support S O _ [] z (progLog_nil S O) hz

end Rom

end
end LeanVM.Protocol
