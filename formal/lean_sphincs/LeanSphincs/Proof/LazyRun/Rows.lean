module

public import LeanSphincs.Proof.LazyRun.Reveal

@[expose] public section

/-! The generic stopped execution of an oracle whose canonical rows read one hidden digest
coordinate and expose one successor. A pair row reads two hidden coordinates and exposes none: its
canonical input is answered by a fixed value once both coordinates are exposed. -/
open OracleComp OracleSpec ENNReal
namespace leanSphincs.Security.HiddenRows

variable [Params]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] Classical.propDecidable

/-- A pair row: the two coordinates read, the two values of the input, and the canonical answer. -/
structure PairRow (R ι : Type) where
  left : ι
  right : ι
  leftValue : Digest
  rightValue : Digest
  answer : R

structure Model (D R A ι : Type) where
  parse : D → Option (A × Digest)
  incoming : A → ι
  outgoing : A → ι
  combine : A → Digest → R
  pair : D → Option (PairRow R ι)

/-- An input of no row and of no pair row. -/
def Model.Plain {D R A ι : Type} (model : Model D R A ι) (bytes : D) : Prop :=
  model.parse bytes = none ∧ model.pair bytes = none

/-- The input of a pair row holds the table values of its two coordinates. -/
def PairCanon {R ι : Type} (table : ι → Digest) (p : PairRow R ι) : Prop :=
  table p.left = p.leftValue ∧ table p.right = p.rightValue

/-- The input of a pair row holds the exposed values of its two coordinates. -/
def PairKnown {R ι : Type} (known : HiddenReveal.Knowledge ι) (p : PairRow R ι) : Prop :=
  known p.left = some p.leftValue ∧ known p.right = some p.rightValue

variable {D R A ι : Type} [Fintype ι]
noncomputable local instance : DecidableEq ι := Classical.decEq _

/-- The answer of a canonical pair input. -/
noncomputable def pairAnswer (model : Model D R A ι) (table : (ι → Digest)) (bytes : D) : Option R :=
  (model.pair bytes).bind fun p => if PairCanon table p then some p.answer else none

omit [Fintype ι] in
/-- An input of no pair row has no pair answer. -/
theorem pairAnswer_of_pair_none (model : Model D R A ι) (table : (ι → Digest)) (bytes : D)
    (h : model.pair bytes = none) : pairAnswer model table bytes = none := by
  simp only [pairAnswer, h, Option.bind_none]

/-- A canonical pair input one of whose coordinates is still hidden. -/
def PairStop (model : Model D R A ι) (table : (ι → Digest)) (known : (HiddenReveal.Knowledge ι)) (bytes : D) :
    Prop :=
  ∃ p, model.pair bytes = some p ∧ PairCanon table p ∧ ¬(known p.left ≠ none ∧ known p.right ≠ none)

/-- A row input holding the table value of its incoming coordinate is answered from its outgoing coordinate,
a canonical pair input by its fixed answer. -/
noncomputable def answer (model : Model D R A ι) (table : (ι → Digest)) (outside : D → R) : D → R :=
  fun bytes => (model.parse bytes).elim ((pairAnswer model table bytes).getD (outside bytes)) fun query =>
    if query.2 = table (model.incoming query.1) then
      model.combine query.1 (table (model.outgoing query.1))
    else outside bytes

def KnownAgrees (table : (ι → Digest)) (known : (HiddenReveal.Knowledge ι)) : Prop :=
  ∀ coordinate value, known coordinate = some value → table coordinate = value

omit [Fintype ι] in
theorem knownAgrees_completion (known : (HiddenReveal.Knowledge ι)) (table : (ι → Digest)) :
    KnownAgrees (tableExtending known table) known :=
  fun coordinate value hvalue => HiddenReveal.completion_known known coordinate value hvalue table

/-- A table in the support of the completion agrees with the exposed coordinates. -/
theorem knownAgrees_of_mem_completion {known : (HiddenReveal.Knowledge ι)} {table : (ι → Digest)}
    (h : table ∈ support (HiddenReveal.completion known)) : KnownAgrees table known := by
  unfold HiddenReveal.completion at h
  rw [support_map] at h
  obtain ⟨t, _, rfl⟩ := h
  exact knownAgrees_completion known t

omit [Fintype ι] in
theorem KnownAgrees.reveal {table : (ι → Digest)} {known : (HiddenReveal.Knowledge ι)} (h : KnownAgrees table known)
    (coordinate : ι) :
    KnownAgrees table (known.cacheQuery coordinate (table coordinate)) := by
  intro other value hvalue
  by_cases heq : other = coordinate
  · subst other
    simpa only [QueryCache.cacheQuery_self, Option.some.injEq] using hvalue
  · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hvalue
    exact h other value hvalue

/-- The source interface: private draws, ordinary queries, and privileged reveals of coordinates. -/
abbrev SourceSpec (D R ι : Type) := unifSpec + ((D →ₒ R) + (ι →ₒ Digest))

/-- One step of the programmed oracle, stopping before an ordinary query guesses a still-hidden input. -/
noncomputable def stoppedStep {α : Type} (model : Model D R A ι)
    (table : (ι → Digest)) (outside : D → R)
    (source : (SourceSpec D R ι).Domain) (next : (SourceSpec D R ι).Range source → (HiddenReveal.Knowledge ι) → ProbComp (Option α))
    (known : (HiddenReveal.Knowledge ι)) : ProbComp (Option α) :=
  match source with
      | .inl draw => do
          let value ← liftM (unifSpec.query draw)
          next value known
      | .inr (.inr coordinate) =>
          next (table coordinate) (known.cacheQuery coordinate (table coordinate))
      | .inr (.inl bytes) =>
          match model.parse bytes with
          | none =>
              if PairStop model table known bytes then pure none
              else next (answer model table outside bytes) known
          | some query =>
              let address := query.1
              let value := query.2
              if known (model.incoming address) = none ∧ value = table (model.incoming address) then
                pure none
              else if value = table (model.incoming address) then
                next (answer model table outside bytes)
                  (known.cacheQuery (model.outgoing address) (table (model.outgoing address)))
              else next (answer model table outside bytes) known

noncomputable def stopped {α : Type} (model : Model D R A ι) (table : (ι → Digest)) (outside : D → R)
    (computation : OracleComp (SourceSpec D R ι) α) : (HiddenReveal.Knowledge ι) → ProbComp (Option α) :=
  OracleComp.construct (fun value _ => pure (some value))
    (fun source _ next => stoppedStep model table outside source next) computation

set_option maxHeartbeats 100000
section Equations
variable {α : Type} (model : Model D R A ι)
  (table : (ι → Digest)) (outside : D → R)
  (known : (HiddenReveal.Knowledge ι))

omit [Fintype ι] in
theorem stopped_private (draw : unifSpec.Domain)
    (next : unifSpec.Range draw → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside (liftM ((SourceSpec D R ι).query (.inl draw)) >>= next) known =
      (liftM (unifSpec.query draw) >>= fun value =>
        stopped model table outside (next value) known) := rfl

omit [Fintype ι] in
theorem stopped_reveal (coordinate : ι) (next : Digest → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside
      (liftM ((SourceSpec D R ι).query (.inr (.inr coordinate))) >>= next) known =
      stopped model table outside (next (table coordinate))
        (known.cacheQuery coordinate (table coordinate)) := rfl

omit [Fintype ι] in
theorem stopped_hash (bytes : D) (next : R → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside (liftM ((SourceSpec D R ι).query (.inr (.inl bytes))) >>= next) known =
      match model.parse bytes with
      | none =>
          if PairStop model table known bytes then pure none
          else stopped model table outside (next (answer model table outside bytes)) known
      | some query =>
          if known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1) then
            pure none
          else if query.2 = table (model.incoming query.1) then
            stopped model table outside
              (next (answer model table outside bytes))
              (known.cacheQuery (model.outgoing query.1) (table (model.outgoing query.1)))
          else stopped model table outside
            (next (answer model table outside bytes)) known := by
  unfold stopped
  rw [OracleComp.construct_query_bind]
  rfl

end Equations

noncomputable def stoppedExperiment {α : Type} (model : Model D R A ι) (outside : D → R)
    (computation : OracleComp (SourceSpec D R ι) α) (known : (HiddenReveal.Knowledge ι)) : ProbComp (Option α) :=
  HiddenReveal.completion known >>= fun table => stopped model table outside computation known

end leanSphincs.Security.HiddenRows
