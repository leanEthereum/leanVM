module

public import LeanVM.Privacy.Completions
public import Mathlib.Data.Set.Finite.List

/-!
# Adaptive queries to one permutation

A `Querier α β` asks forward and inverse queries to a permutation of `α`, each chosen from
the earlier answers, and returns a value of `β`. It is the free monad over the two queries,
so a program generic in its monad, such as the specification's prover and verifier, runs
in it with `ask` as the permutation. `run` interprets it at one permutation and is a monad
morphism into `Id`.

The record of a run lists each query with its direction and the pair `(x, π x)` it reveals.
A run that makes at most `n` queries has a record of length at most `n`, a finite type.
`trace n` turns a querier into one returning its record, and `replay` recovers the result
from the record alone. A record determines the run of every permutation extending its pairs.
-/

@[expose] public section

namespace LeanVM.Privacy

universe u

/-- A computation asking adaptive forward and inverse queries of one permutation of `α`
and returning a value of `β`. -/
inductive Querier (α : Type u) (β : Type u) : Type u
  /-- Return a value. -/
  | done (b : β) : Querier α β
  /-- Ask the image of `x`, then continue with the answer. -/
  | forward (x : α) (next : α → Querier α β) : Querier α β
  /-- Ask the preimage of `y`, then continue with the answer. -/
  | inverse (y : α) (next : α → Querier α β) : Querier α β

namespace Querier

variable {α β γ δ : Type u}

/-- Continue every leaf with another querier. -/
protected def bind : Querier α β → (β → Querier α γ) → Querier α γ
  | done b, k => k b
  | forward x f, k => forward x fun y ↦ (f y).bind k
  | inverse y f, k => inverse y fun x ↦ (f x).bind k

instance : Monad (Querier α) where
  pure := done
  bind := Querier.bind

/-- Continuing with the leaves themselves changes nothing. -/
theorem bind_done (q : Querier α β) : q.bind done = q := by
  induction q with
  | done b => rfl
  | forward x f ih => exact congrArg (forward x) (funext ih)
  | inverse y f ih => exact congrArg (inverse y) (funext ih)

/-- Two successive continuations are one continuation. -/
theorem bind_assoc (q : Querier α β) (k : β → Querier α γ) (l : γ → Querier α δ) :
    (q.bind k).bind l = q.bind fun b ↦ (k b).bind l := by
  induction q with
  | done b => rfl
  | forward x f ih => exact congrArg (forward x) (funext ih)
  | inverse y f ih => exact congrArg (inverse y) (funext ih)

instance : LawfulMonad (Querier α) := LawfulMonad.mk' (Querier α)
  (id_map := fun q ↦ bind_done q)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := bind_assoc)

/-- Binding in the monad is `Querier.bind`. -/
@[simp] theorem bind_eq (q : Querier α β) (k : β → Querier α γ) : q >>= k = q.bind k := rfl

/-- Returning in the monad is `done`. -/
@[simp] theorem pure_eq (b : β) : (pure b : Querier α β) = done b := rfl

/-- Mapping in the monad continues with `done`. -/
theorem map_eq (g : β → γ) (q : Querier α β) : g <$> q = q.bind fun b ↦ done (g b) := rfl

/-- The forward query. -/
def ask (x : α) : Querier α α := forward x done

/-- The inverse query. -/
def askInv (y : α) : Querier α α := inverse y done

/-- Answer every query with one permutation. -/
def run (π : Equiv.Perm α) : Querier α β → β
  | done b => b
  | forward x f => (f (π x)).run π
  | inverse y f => (f (π.symm y)).run π

variable (π : Equiv.Perm α)

/-- `run` sends `pure` to the value. -/
@[simp] theorem run_pure (b : β) : (pure b : Querier α β).run π = b := rfl

/-- `run` sends `bind` to the application of the continuation. -/
@[simp] theorem run_bind (q : Querier α β) (k : β → Querier α γ) :
    (q >>= k).run π = (k (q.run π)).run π := by
  induction q with
  | done b => rfl
  | forward x f ih => exact ih (π x)
  | inverse y f ih => exact ih (π.symm y)

/-- `run` commutes with mapping. -/
@[simp] theorem run_map (g : β → γ) (q : Querier α β) : (g <$> q).run π = g (q.run π) :=
  run_bind π q _

/-- The forward query returns the image. -/
@[simp] theorem run_ask (x : α) : (ask x).run π = π x := rfl

/-- The inverse query returns the preimage. -/
@[simp] theorem run_askInv (y : α) : (askInv y).run π = π.symm y := rfl

/-- Every branch makes at most `n` queries. -/
def AtMost : Querier α β → ℕ → Prop
  | done _, _ => True
  | forward _ f, n => 0 < n ∧ ∀ y, (f y).AtMost (n - 1)
  | inverse _ f, n => 0 < n ∧ ∀ x, (f x).AtMost (n - 1)

/-- A larger budget also suffices. -/
theorem AtMost.mono {q : Querier α β} {n m : ℕ} (h : q.AtMost n) (hnm : n ≤ m) :
    q.AtMost m := by
  induction q generalizing n m with
  | done b => trivial
  | forward x f ih =>
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨by omega, fun y ↦ ih y (h₂ y) (by omega)⟩
  | inverse y f ih =>
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨by omega, fun x ↦ ih x (h₂ x) (by omega)⟩

/-- Returning makes no query. -/
theorem atMost_pure (b : β) (n : ℕ) : (pure b : Querier α β).AtMost n := trivial

/-- Each query costs one. -/
theorem atMost_ask (x : α) : (ask x).AtMost 1 := ⟨Nat.one_pos, fun _ ↦ trivial⟩

/-- Each query costs one. -/
theorem atMost_askInv (y : α) : (askInv y).AtMost 1 := ⟨Nat.one_pos, fun _ ↦ trivial⟩

/-- The budgets of successive queriers add. -/
theorem AtMost.bind {q : Querier α β} {k : β → Querier α γ} {n m : ℕ} (hq : q.AtMost n)
    (hk : ∀ b, (k b).AtMost m) : (q >>= k).AtMost (n + m) := by
  induction q generalizing n with
  | done b => exact (hk b).mono (Nat.le_add_left m n)
  | forward x f ih =>
    obtain ⟨h₁, h₂⟩ := hq
    exact ⟨by omega, fun y ↦ (ih y (h₂ y)).mono (by omega)⟩
  | inverse y f ih =>
    obtain ⟨h₁, h₂⟩ := hq
    exact ⟨by omega, fun x ↦ (ih x (h₂ x)).mono (by omega)⟩

/-- Mapping the result keeps the queries. -/
theorem AtMost.map {q : Querier α β} {n : ℕ} (h : q.AtMost n) (g : β → γ) :
    (g <$> q).AtMost n := by
  exact h.bind (k := fun b ↦ done (g b)) (m := 0) fun _ ↦ trivial

end Querier

/-- One answered query: `true` for a forward query, then the revealed pair `(x, π x)`. -/
abbrev Exchange (α : Type u) := Bool × (α × α)

/-- The pairs revealed by a list of exchanges. -/
def pairs {α : Type u} (t : List (Exchange α)) : List (α × α) := t.map Prod.snd

/-- A record of at most `n` exchanges, in the order of the queries. -/
abbrev Transcript (α : Type u) (n : ℕ) : Type u := {l : List (Exchange α) // l.length ≤ n}

namespace Transcript

variable {α : Type u} {n : ℕ}

instance [DecidableEq α] : DecidableEq (Transcript α n) :=
  inferInstanceAs (DecidableEq {l : List (Exchange α) // l.length ≤ n})

noncomputable instance [Finite α] : Fintype (Transcript α n) :=
  (List.finite_length_le (Exchange α) n).fintype

/-- The empty record. -/
def nil : Transcript α n := ⟨[], Nat.zero_le n⟩

/-- Put one exchange before a record. -/
def cons (e : Exchange α) (t : Transcript α n) : Transcript α (n + 1) :=
  ⟨e :: t.1, Nat.succ_le_succ t.2⟩

end Transcript

namespace Querier

variable {α β γ : Type u}

/-- The exchanges of the run at one permutation, in order. -/
def transcript (π : Equiv.Perm α) : Querier α β → List (Exchange α)
  | done _ => []
  | forward x f => (true, (x, π x)) :: (f (π x)).transcript π
  | inverse y f => (false, (π.symm y, y)) :: (f (π.symm y)).transcript π

/-- A run within the budget has a record within the budget. -/
theorem length_transcript (π : Equiv.Perm α) {q : Querier α β} {n : ℕ} (h : q.AtMost n) :
    (q.transcript π).length ≤ n := by
  induction q generalizing n with
  | done b => exact Nat.zero_le n
  | forward x f ih =>
    obtain ⟨h₁, h₂⟩ := h
    have := ih (π x) (h₂ (π x))
    simp only [transcript, List.length_cons]
    omega
  | inverse y f ih =>
    obtain ⟨h₁, h₂⟩ := h
    have := ih (π.symm y) (h₂ (π.symm y))
    simp only [transcript, List.length_cons]
    omega

/-- The exchanges of a run within the budget, as a record. -/
def record (π : Equiv.Perm α) {n : ℕ} {q : Querier α β} (h : q.AtMost n) : Transcript α n :=
  ⟨q.transcript π, length_transcript π h⟩

/-- Also return the first `n` exchanges, as a record. -/
def trace : (n : ℕ) → Querier α β → Querier α (Transcript α n × β)
  | _, done b => done (.nil, b)
  | 0, q => (fun b ↦ (.nil, b)) <$> q
  | n + 1, forward x f =>
    forward x fun y ↦ (fun r ↦ (r.1.cons (true, (x, y)), r.2)) <$> (f y).trace n
  | n + 1, inverse y f =>
    inverse y fun x ↦ (fun r ↦ (r.1.cons (false, (x, y)), r.2)) <$> (f x).trace n

/-- The traced querier returns the same value. -/
@[simp] theorem run_trace_snd (π : Equiv.Perm α) (n : ℕ) (q : Querier α β) :
    ((q.trace n).run π).2 = q.run π := by
  induction q generalizing n with
  | done b => cases n <;> rfl
  | forward x f ih =>
    cases n with
    | zero => simp [trace, run]
    | succ n => simp [trace, run, ih]
  | inverse y f ih =>
    cases n with
    | zero => simp [trace, run]
    | succ n => simp [trace, run, ih]

/-- The record holds the first `n` exchanges of the run. -/
theorem run_trace_fst (π : Equiv.Perm α) (n : ℕ) (q : Querier α β) :
    ((q.trace n).run π).1.1 = (q.transcript π).take n := by
  induction q generalizing n with
  | done b => cases n <;> rfl
  | forward x f ih =>
    cases n with
    | zero => simp [trace, run, Transcript.nil]
    | succ n => simp [trace, run, transcript, Transcript.cons, ih]
  | inverse y f ih =>
    cases n with
    | zero => simp [trace, run, Transcript.nil]
    | succ n => simp [trace, run, transcript, Transcript.cons, ih]

/-- Within the budget the record is the whole list of exchanges. -/
theorem run_trace_fst_of_atMost (π : Equiv.Perm α) {n : ℕ} {q : Querier α β}
    (h : q.AtMost n) : ((q.trace n).run π).1.1 = q.transcript π := by
  rw [run_trace_fst, List.take_of_length_le (length_transcript π h)]

/-- Recording adds no query. -/
theorem AtMost.trace {q : Querier α β} {n : ℕ} (h : q.AtMost n) (m : ℕ) :
    (q.trace m).AtMost n := by
  induction q generalizing n m with
  | done b => cases m <;> trivial
  | forward x f ih =>
    cases m with
    | zero => exact AtMost.map (q := forward x f) h _
    | succ m => exact ⟨h.1, fun y ↦ (ih y (h.2 y) m).map _⟩
  | inverse y f ih =>
    cases m with
    | zero => exact AtMost.map (q := inverse y f) h _
    | succ m => exact ⟨h.1, fun x ↦ (ih x (h.2 x) m).map _⟩

variable [DecidableEq α]

/-- Follow the querier along a list of exchanges, returning its value if the list is
exactly the exchanges of one branch. -/
def replay : Querier α β → List (Exchange α) → Option β
  | done b, [] => some b
  | forward x f, (true, (x', y)) :: t => if x' = x then (f y).replay t else none
  | inverse y f, (false, (x, y')) :: t => if y' = y then (f x).replay t else none
  | _, _ => none

/-- The list of exchanges and the value of a run are those of a branch whose pairs the
permutation extends. -/
theorem transcript_run_iff (π : Equiv.Perm α) (q : Querier α β) (t : List (Exchange α))
    (b : β) : q.transcript π = t ∧ q.run π = b ↔ q.replay t = some b ∧ Extends π (pairs t) := by
  induction q generalizing t with
  | done b' =>
    cases t with
    | nil => simp [transcript, run, replay, pairs, Extends]
    | cons e t => simp [transcript, replay]
  | forward x f ih =>
    rcases t with _ | ⟨⟨_ | _, x', y⟩, t⟩
    · simp [transcript, replay]
    · simp [transcript, replay]
    · by_cases hx : x' = x
      · subst hx
        simp only [transcript, run, replay, ↓reduceIte, pairs, List.map_cons, extends_cons,
          List.cons.injEq, Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨rfl, ht⟩, hb⟩
          exact ⟨((ih _ t).mp ⟨ht, hb⟩).1, rfl, ((ih _ t).mp ⟨ht, hb⟩).2⟩
        · rintro ⟨hr, rfl, he⟩
          exact ⟨⟨rfl, ((ih _ t).mpr ⟨hr, he⟩).1⟩, ((ih _ t).mpr ⟨hr, he⟩).2⟩
      · simp [transcript, replay, hx, Ne.symm hx]
  | inverse y f ih =>
    rcases t with _ | ⟨⟨_ | _, x, y'⟩, t⟩
    · simp [transcript, replay]
    · by_cases hy : y' = y
      · subst hy
        simp only [transcript, run, replay, ↓reduceIte, pairs, List.map_cons, extends_cons,
          List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        have hxy : π.symm y' = x ↔ π x = y' := Equiv.symm_apply_eq π |>.trans eq_comm
        constructor
        · rintro ⟨⟨hx, ht⟩, hb⟩
          subst hx
          exact ⟨((ih _ t).mp ⟨ht, hb⟩).1, π.apply_symm_apply y', ((ih _ t).mp ⟨ht, hb⟩).2⟩
        · rintro ⟨hr, hx, he⟩
          have hx' := hxy.mpr hx
          subst hx'
          exact ⟨⟨rfl, ((ih _ t).mpr ⟨hr, he⟩).1⟩, ((ih _ t).mpr ⟨hr, he⟩).2⟩
      · simp [transcript, replay, hy, Ne.symm hy]
    · simp [transcript, replay]

/-- Within the budget, a permutation produces a given record and value exactly when the
querier follows that record to that value and the permutation extends its pairs. -/
theorem run_trace_eq_iff (π : Equiv.Perm α) {n : ℕ} {q : Querier α β} (h : q.AtMost n)
    (r : Transcript α n × β) :
    (q.trace n).run π = r ↔ q.replay r.1.1 = some r.2 ∧ Extends π (pairs r.1.1) := by
  constructor
  · rintro rfl
    exact (transcript_run_iff π q _ _).mp
      ⟨(run_trace_fst_of_atMost π h).symm, (run_trace_snd π n q).symm⟩
  · intro hr
    obtain ⟨h₁, h₂⟩ := (transcript_run_iff π q _ _).mpr hr
    exact Prod.ext (Subtype.ext ((run_trace_fst_of_atMost π h).trans h₁))
      ((run_trace_snd π n q).trans h₂)

end Querier

/-- The pairs known after a list of exchanges, the latest first. -/
def after {α : Type u} (σ : List (α × α)) (t : List (Exchange α)) : List (α × α) :=
  t.foldl (fun σ e ↦ e.2 :: σ) σ

/-- A permutation extends the pairs known after a record when it extends the record's
pairs and the earlier ones. -/
theorem extends_after {α : Type u} {π : Equiv.Perm α} (σ : List (α × α))
    (t : List (Exchange α)) : Extends π (after σ t) ↔ Extends π (pairs t) ∧ Extends π σ := by
  induction t generalizing σ with
  | nil => simp [after, pairs, Extends]
  | cons e t ih =>
    show Extends π (after (e.2 :: σ) t) ↔ Extends π (pairs (e :: t)) ∧ Extends π σ
    rw [ih]
    simp only [pairs, List.map_cons, extends_cons]
    tauto

namespace Querier

variable {α β γ : Type u}

/-- No query asks what the known pairs or the earlier answers of its branch determine. -/
def Fresh : Querier α β → List (α × α) → Prop
  | done _, _ => True
  | forward x f, σ => x ∉ σ.map Prod.fst ∧ ∀ y, (f y).Fresh ((x, y) :: σ)
  | inverse y f, σ => y ∉ σ.map Prod.snd ∧ ∀ x, (f x).Fresh ((x, y) :: σ)

/-- Mapping the result keeps the queries fresh. -/
theorem Fresh.map {q : Querier α β} {σ : List (α × α)} (h : q.Fresh σ) (g : β → γ) :
    (g <$> q).Fresh σ := by
  induction q generalizing σ with
  | done b => trivial
  | forward x f ih => exact ⟨h.1, fun y ↦ ih y (h.2 y)⟩
  | inverse y f ih => exact ⟨h.1, fun x ↦ ih x (h.2 x)⟩

/-- Recording keeps the queries fresh. -/
theorem Fresh.trace {q : Querier α β} {σ : List (α × α)} (h : q.Fresh σ) (n : ℕ) :
    (q.trace n).Fresh σ := by
  induction q generalizing σ n with
  | done b => cases n <;> trivial
  | forward x f ih =>
    cases n with
    | zero => exact Fresh.map (q := forward x f) h _
    | succ n => exact ⟨h.1, fun y ↦ (ih y (h.2 y) n).map _⟩
  | inverse y f ih =>
    cases n with
    | zero => exact Fresh.map (q := inverse y f) h _
    | succ n => exact ⟨h.1, fun x ↦ (ih x (h.2 x) n).map _⟩

end Querier

end LeanVM.Privacy
