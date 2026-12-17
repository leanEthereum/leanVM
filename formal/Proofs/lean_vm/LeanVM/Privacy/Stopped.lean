module

public import LeanVM.Privacy.Independent
public import LeanVM.Privacy.Oracle
public import LeanVM.Privacy.Relax

/-!
# Memoized queriers and lazy sampling against independent replies, for any querier

`Querier.tv_lazy_indep_nil` and `Querier.lazy_le_indep_nil` compare the lazy permutation
sampler with independent uniform replies for a querier that never asks a question its
earlier exchanges determine (`Querier.Fresh []`). A real querier does: a sponge re-asks an
input when two replies make it coincide, an observer repeats a question or inverts an answer
it received. `Querier.memo` turns any querier into one that answers such a question from its
own record without asking, and asks only the others. At every permutation it returns what
the querier returns (`Querier.run_memo`), so against a uniform permutation it has the same
law (`Querier.lazy_memo`); it is fresh (`Querier.fresh_memo`) and keeps the budget
(`Querier.AtMost.memo`). Hence, for any querier `q` of at most `n` queries,
`tv (q.lazy []) q.memo.indep ≤ n (n - 1) / (2 N)` (`Querier.tv_lazy_memo_indep`) and the
matching multiplicative bound (`Querier.lazy_le_memo_indep`).

`q.memo.indep` is the reference experiment of a random function with consistent inverses:
each undetermined question gets an independent uniform reply, each determined one the reply
its record gives. `Querier.memo_indep_eq_feed` writes it as a list of `n` independent
uniform states consumed in order (`Querier.feed`), the form `Duplex.real_eq_ideal` is
stated in.

The last part bounds the queries of one attempt of the wrapper and of the retry loop by
budgets of the prover, the verifier and the private tests (`Wrapper.attemptQ_atMost`,
`Wrapper.publishQ_atMost`), and applies the comparison to one attempt followed by the
observer (`Wrapper.tv_attempt_observe_memo`, `Wrapper.attempt_observe_le_memo`).
-/

@[expose] public section

namespace LeanVM.Privacy

universe u

namespace Querier

/-! ## Memoization -/

section Memo

variable {α β : Type u} [DecidableEq α]

/-- **The memoized querier from the record `σ`.** A forward question at `x` that a recorded
pair `(x, y)` answers, from an earlier forward question at `x` or an inverse question
answered by `x`, is answered `y` without asking; likewise an inverse question at `y` that a
recorded pair `(x, y)` answers. Any other question is asked and its exchange recorded.
When several recorded pairs answer a question, the most recent one does: the record lists
the exchanges latest first. -/
def memoAt : Querier α β → List (α × α) → Querier α β
  | done b, _ => done b
  | forward x f, σ =>
    match σ.find? (fun p ↦ p.1 = x) with
    | some p => (f p.2).memoAt σ
    | none => forward x fun y ↦ (f y).memoAt ((x, y) :: σ)
  | inverse y f, σ =>
    match σ.find? (fun p ↦ p.2 = y) with
    | some p => (f p.1).memoAt σ
    | none => inverse y fun x ↦ (f x).memoAt ((x, y) :: σ)

/-- **The memoized querier**: it asks only the questions its own earlier exchanges do not
determine (`memoAt` from the empty record). -/
def memo (q : Querier α β) : Querier α β := q.memoAt []

/-- At a permutation extending the record, the memoized querier returns what the querier
returns. -/
theorem run_memoAt (π : Equiv.Perm α) (q : Querier α β) {σ : List (α × α)}
    (hσ : Extends π σ) : (q.memoAt σ).run π = q.run π := by
  induction q generalizing σ with
  | done b => rfl
  | forward x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      have hp : π p.1 = p.2 := hσ p (List.mem_of_find?_eq_some h)
      have hx : p.1 = x := by simpa using List.find?_some h
      simp only [memoAt, h, run]
      rw [ih p.2 hσ, ← hp, hx]
    | none =>
      simp only [memoAt, h, run]
      exact ih (π x) (extends_cons.mpr ⟨rfl, hσ⟩)
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      have hp : π p.1 = p.2 := hσ p (List.mem_of_find?_eq_some h)
      have hy : p.2 = y := by simpa using List.find?_some h
      have hx : π.symm y = p.1 := by rw [← hy, ← hp, Equiv.symm_apply_apply]
      simp only [memoAt, h, run]
      rw [ih p.1 hσ, hx]
    | none =>
      simp only [memoAt, h, run]
      exact ih (π.symm y) (extends_cons.mpr ⟨π.apply_symm_apply y, hσ⟩)

/-- At every permutation the memoized querier returns what the querier returns. -/
theorem run_memo (π : Equiv.Perm α) (q : Querier α β) : q.memo.run π = q.run π :=
  run_memoAt π q fun _ h ↦ absurd h List.not_mem_nil

/-- The memoized querier asks no question its record or its earlier exchanges determine. -/
theorem fresh_memoAt (q : Querier α β) (σ : List (α × α)) : (q.memoAt σ).Fresh σ := by
  induction q generalizing σ with
  | done b => trivial
  | forward x f ih =>
    cases h : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      simp only [memoAt, h]
      exact ih p.2 σ
    | none =>
      simp only [memoAt, h]
      refine ⟨fun hx ↦ ?_, fun y ↦ ih y _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact absurd (List.find?_eq_none.mp h p hp) (by simp)
  | inverse y f ih =>
    cases h : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      simp only [memoAt, h]
      exact ih p.1 σ
    | none =>
      simp only [memoAt, h]
      refine ⟨fun hy ↦ ?_, fun x ↦ ih x _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact absurd (List.find?_eq_none.mp h p hp) (by simp)

/-- The memoized querier is fresh from the empty record. -/
theorem fresh_memo (q : Querier α β) : q.memo.Fresh [] := fresh_memoAt q []

/-- Memoizing asks no more questions than the querier. -/
theorem AtMost.memoAt {q : Querier α β} {n : ℕ} (h : q.AtMost n) (σ : List (α × α)) :
    (q.memoAt σ).AtMost n := by
  induction q generalizing n σ with
  | done b => trivial
  | forward x f ih =>
    obtain ⟨hn, hf⟩ := h
    cases hx : σ.find? (fun p ↦ p.1 = x) with
    | some p =>
      simp only [Querier.memoAt, hx]
      exact (ih p.2 (hf p.2) σ).mono (Nat.sub_le n 1)
    | none =>
      simp only [Querier.memoAt, hx]
      exact ⟨hn, fun y ↦ ih y (hf y) _⟩
  | inverse y f ih =>
    obtain ⟨hn, hf⟩ := h
    cases hy : σ.find? (fun p ↦ p.2 = y) with
    | some p =>
      simp only [Querier.memoAt, hy]
      exact (ih p.1 (hf p.1) σ).mono (Nat.sub_le n 1)
    | none =>
      simp only [Querier.memoAt, hy]
      exact ⟨hn, fun x ↦ ih x (hf x) _⟩

/-- Memoizing asks no more questions than the querier. -/
theorem AtMost.memo {q : Querier α β} {n : ℕ} (h : q.AtMost n) : q.memo.AtMost n :=
  h.memoAt []

end Memo

end Querier

/-! ## Laws: a constant kernel and the first of independent draws -/

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A kernel ignoring its input is its row. -/
theorem step_const (p : Law X) (L : Law Y) : step p (fun _ ↦ L) = L :=
  Law.ext_mass fun y ↦ by simp only [step, ← Finset.sum_mul, p.total, one_mul]

/-- Draw the first of `m + 1` independent draws, then the others. -/
theorem step_iid_succ (p : Law X) (m : ℕ) (K : (Fin (m + 1) → X) → Law Y) :
    step (iid p (m + 1)) K = step p fun r ↦ step (iid p m) fun t ↦ K (Fin.cons r t) :=
  Law.ext_mass fun y ↦ mean_iid_succ p m fun us ↦ (K us).mass y

end

namespace Querier

section Feed

variable {α β : Type u} [Nonempty α]

/-- Answer the questions in order with `us 0, us 1, …`, and every question past the `n`-th
with one fixed state. On the memoized querier, `us i` answers the `i`-th question the
exchanges do not determine. -/
noncomputable def feed : Querier α β → {n : ℕ} → (Fin n → α) → β
  | done b, _, _ => b
  | forward _ f, 0, us => (f (Classical.arbitrary α)).feed us
  | forward _ f, _ + 1, us => (f (us 0)).feed (Fin.tail us)
  | inverse _ f, 0, us => (f (Classical.arbitrary α)).feed us
  | inverse _ f, _ + 1, us => (f (us 0)).feed (Fin.tail us)

end Feed

/-! ## The comparison for any querier -/

noncomputable section

variable {α β : Type u} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β]

/-- From known pairs that some permutation extends, the lazy sampler gives the memoized
querier the law it gives the querier. -/
theorem lazy_memoAt (q : Querier α β) {σ : List (α × α)} (h : (completions σ).Nonempty) :
    (q.memoAt σ).lazy σ = q.lazy σ := by
  rw [← step_given q h, ← step_given _ h]
  refine Law.ext_mass fun b ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π ∈ completions σ
  · simp only [run_memoAt π q (mem_completions.mp hπ)]
  · simp only [given, uniformOn_mass h, hπ, ↓reduceIte, zero_mul]

/-- **Against a uniform permutation the memoized querier has the law of the querier.** -/
theorem lazy_memo (q : Querier α β) : q.memo.lazy [] = q.lazy [] :=
  lazy_memoAt q (by rw [completions_nil]; exact Finset.univ_nonempty)

/-- **Lazy sampling against independent replies, for any querier.** A querier of at most `n`
queries against a uniform permutation is within `n (n - 1) / (2 N)` of its memoized querier
answered independently: each question its exchanges do not determine gets an independent
uniform reply, each other one the reply its record gives. Under independent replies two
different questions can get the same answer, so the record need not be a partial bijection;
an inverse question at a shared answer then gets the most recent input recorded with it
(`memoAt`). -/
theorem tv_lazy_memo_indep {q : Querier α β} {n : ℕ} (hq : q.AtMost n) :
    tv (q.lazy []) q.memo.indep ≤ n * (n - 1) / (2 * Fintype.card α) := by
  rw [← lazy_memo]
  exact tv_lazy_indep_nil hq.memo (fresh_memo q)

/-- **The multiplicative comparison, for any querier.** With `n ≤ N`, each probability of a
querier of at most `n` queries against a uniform permutation is at most
`∏ i < n, (1 - i / N)⁻¹` times its probability under the memoized querier answered
independently. -/
theorem lazy_le_memo_indep {q : Querier α β} {n : ℕ} (hq : q.AtMost n)
    (hN : n ≤ Fintype.card α) (b : β) :
    (q.lazy []).mass b ≤
      (∏ i ∈ Finset.range n, (1 - (i : ℝ) / Fintype.card α)⁻¹) * q.memo.indep.mass b := by
  rw [← lazy_memo]
  exact lazy_le_indep_nil hq.memo (fresh_memo q) hN b

/-! ## The independent replies as a list of states -/

omit [DecidableEq α] in
/-- A querier of at most `n` queries answered independently is the querier fed `n`
independent uniform states in order. -/
theorem indep_eq_feed {q : Querier α β} {n : ℕ} (h : q.AtMost n) :
    q.indep = step (iid (uniform α) n) fun us ↦ fixed (q.feed us) := by
  induction q generalizing n with
  | done b => exact (step_const _ _).symm
  | forward x f ih =>
    obtain ⟨hn, hf⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [indep, step_iid_succ]
    refine congrArg (step _) (funext fun y ↦ ?_)
    rw [ih y (n := m) (hf y)]
    simp only [feed, Fin.cons_zero, Fin.tail_cons]
  | inverse y f ih =>
    obtain ⟨hn, hf⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [indep, step_iid_succ]
    refine congrArg (step _) (funext fun x ↦ ?_)
    rw [ih x (n := m) (hf x)]
    simp only [feed, Fin.cons_zero, Fin.tail_cons]

/-- **The reference experiment as a list of states.** For a querier of at most `n` queries,
the memoized querier answered independently draws `n` independent uniform states and answers
its `i`-th undetermined question with the `i`-th, each determined one from its record. -/
theorem memo_indep_eq_feed {q : Querier α β} {n : ℕ} (h : q.AtMost n) :
    q.memo.indep = step (iid (uniform α) n) fun us ↦ fixed (q.memo.feed us) :=
  indep_eq_feed h.memo

end

end Querier

/-! ## The budgets of one attempt and of the retry loop -/

namespace Querier

universe v

variable {α β : Type u} {γ : Type v}

/-- The queriers of a list until the first success, each of at most `n` queries, make at
most `n` queries per element of the list. -/
theorem atMost_findSome? {f : γ → Querier α (Option β)} {n : ℕ} (hf : ∀ c, (f c).AtMost n)
    (l : List γ) : (findSome? f l).AtMost (l.length * n) := by
  induction l with
  | nil => exact atMost_pure _ _
  | cons c cs ih =>
    have h : (f c >>= fun o ↦ match o with
        | some b => pure (some b)
        | none => findSome? f cs).AtMost (n + cs.length * n) :=
      (hf c).bind fun o ↦ by
        cases o with
        | none => exact ih
        | some b => exact atMost_pure _ _
    exact h.mono (le_of_eq (by rw [List.length_cons]; ring))

end Querier

open LeanVM.Protocol.Compile LeanVM.Semantics

variable {s : ChildStatement} {R : Type}

/-- The private tests are computed by the querier `keepQ` (`Wrapper.KeepQ`), each within `k`
queries. -/
def Wrapper.KeepBudget (g : Wrapper s R) (keepQ : Bool → Proof → Querier KeccakState Bool)
    (k : ℕ) : Prop :=
  g.KeepQ keepQ ∧ ∀ fast p, (keepQ fast p).AtMost k

/-- The prover's querier makes at most `np` queries on every execution of the wrapper. -/
def Wrapper.ProverBudget (g : Wrapper s R) (np : ℕ) : Prop :=
  ∀ (w : Child s) (r : R), (Prover.prove (m := Querier KeccakState) Querier.ask g.program
    s.input (g.execute w r) 4 nonceLimit).AtMost np

/-- The verifier's querier makes at most `nv` queries on every proof. -/
def Wrapper.VerifierBudget (g : Wrapper s R) (nv : ℕ) : Prop :=
  ∀ p : Proof, (leanVmVerifier (m := Querier KeccakState) Querier.ask g.program s.input
    p).AtMost nv

/-- **One attempt makes at most `np + (nv + k)` queries**: the prover's, then the verifier's,
then the private tests'. -/
theorem Wrapper.attemptQ_atMost (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hp : g.ProverBudget np) (hv : g.VerifierBudget nv) (w : Child s) (fast : Bool) (r : R) :
    (g.attemptQ keepQ w fast r).AtMost (np + (nv + k)) := by
  unfold Wrapper.attemptQ
  refine (hp w r).bind fun c ↦ ?_
  cases c with
  | none => exact Querier.atMost_pure _ _
  | some p =>
    refine (hv p).bind fun ok ↦ ?_
    cases ok with
    | false => exact Querier.atMost_pure _ _
    | true => exact (hk.2 fast p).map _

/-- **The retry loop makes at most `cap fast · (np + (nv + k))` queries.** -/
theorem Wrapper.publishQ_atMost (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hp : g.ProverBudget np) (hv : g.VerifierBudget nv) (w : Child s) (fast : Bool)
    (draws : Fin (cap fast) → R) :
    (g.publishQ keepQ w fast draws).AtMost (cap fast * (np + (nv + k))) := by
  have h := Querier.atMost_findSome? (g.attemptQ_atMost hk hp hv w fast) (List.ofFn draws)
  rwa [List.length_ofFn] at h

/-! ## One attempt and the observer against independent replies -/

noncomputable section

/-- One attempt then an observer of `n` queries make at most `np + nv + k + n` queries. -/
theorem Wrapper.attempt_observe_atMost (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hp : g.ProverBudget np) (hv : g.VerifierBudget nv) (w : Child s) (fast : Bool) {n : ℕ}
    (a : Observer n) (r : R) :
    (g.attemptQ keepQ w fast r >>= fun p ↦ (a p).toQuerier).AtMost (np + nv + k + n) :=
  ((g.attemptQ_atMost hk hp hv w fast r).bind fun p ↦ (a p).atMost_toQuerier).mono
    (by omega)

/-- **One attempt, then the observer, against independent replies.** With the private tests
computed by a querier within `k` queries, the prover within `np` and the verifier within
`nv`, one attempt followed by an observer of `n` queries, at a uniform permutation, is within
`m (m - 1) / 2^1601` of the memoized querier of the two in sequence answered independently,
where `m = np + nv + k + n`. -/
theorem Wrapper.tv_attempt_observe_memo (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hp : g.ProverBudget np) (hv : g.VerifierBudget nv) (w : Child s) (fast : Bool) {n : ℕ}
    (a : Observer n) (r : R) :
    tv (step permutationLaw fun π ↦ observe a π (g.attempt w fast π r))
        (g.attemptQ keepQ w fast r >>= fun p ↦ (a p).toQuerier).memo.indep ≤
      ((np + nv + k + n : ℕ) : ℝ) * ((np + nv + k + n : ℕ) - 1) / (2 * 2 ^ 1600) := by
  have h := Querier.tv_lazy_memo_indep (g.attempt_observe_atMost hk hp hv w fast a r)
  rw [card_nativeStates, Nat.cast_pow, Nat.cast_ofNat] at h
  rwa [g.attempt_observe_lazy hk.1 w fast a r]

/-- **The multiplicative form.** Under the same budgets, with `m = np + nv + k + n ≤ 2^1600`,
each probability of one attempt followed by the observer, at a uniform permutation, is at
most `∏ i < m, (1 - i / 2^1600)⁻¹` times its probability under the memoized querier of the
two in sequence answered independently. -/
theorem Wrapper.attempt_observe_le_memo (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hp : g.ProverBudget np) (hv : g.VerifierBudget nv) (w : Child s) (fast : Bool) {n : ℕ}
    (a : Observer n) (r : R) (hN : np + nv + k + n ≤ 2 ^ 1600) (b : Bool) :
    (step permutationLaw fun π ↦ observe a π (g.attempt w fast π r)).mass b ≤
      (∏ i ∈ Finset.range (np + nv + k + n), (1 - (i : ℝ) / 2 ^ 1600)⁻¹) *
        (g.attemptQ keepQ w fast r >>= fun p ↦ (a p).toQuerier).memo.indep.mass b := by
  have h := Querier.lazy_le_memo_indep (g.attempt_observe_atMost hk hp hv w fast a r)
    (by rw [card_nativeStates]; exact hN) b
  rw [card_nativeStates, Nat.cast_pow, Nat.cast_ofNat] at h
  rwa [g.attempt_observe_lazy hk.1 w fast a r]

end

end LeanVM.Privacy
