module

public import LeanSphincs.Proof.LazyRun.Outside

@[expose] public section

/-! The comparison run as a stateful simulation that records every guess made at an unexposed
coordinate, with a fixed hidden table (`fixedStep`) or a lazily sampled one (`lazyStep`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
noncomputable local instance hiddenDebtDecEqCoordinate : DecidableEq ι := Classical.decEq _

/-- Exposed coordinates, the outside cache, and the guesses made at unexposed coordinates. -/
structure DebtState (D R ι : Type) where
  known : Knowledge ι
  cache : Cache D R
  guesses : List (ι × Digest)

noncomputable def DebtState.expose (state : DebtState D R ι) (coordinate : ι) (value : Digest) : DebtState D R ι :=
  { state with known := state.known.cacheQuery coordinate value }

def DebtState.record (state : DebtState D R ι) (guess : ι × Digest) : DebtState D R ι :=
  { state with guesses := guess :: state.guesses }

noncomputable def readOutside (bytes : D) (state : DebtState D R ι) : ProbComp (R × DebtState D R ι) :=
  (fun result => (result.1, { state with cache := result.2 })) <$> outsideRead bytes state.cache

/-- The answer of a pair input holding the exposed values of its two coordinates. -/
noncomputable def knownAnswer (model : HiddenRows.Model D R A ι) (known : Knowledge ι) (bytes : D) : Option R :=
  (model.pair bytes).bind fun p => if HiddenRows.PairKnown known p then some p.answer else none

/-- The step at an input of no row: an exposed canonical pair input is answered by its pair row and changes
nothing, any other input is read outside. No guess is recorded. -/
noncomputable def unparsedStep (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) : ProbComp (R × DebtState D R ι) :=
  match knownAnswer model known bytes with
  | some answer => pure (answer, state)
  | none => readOutside bytes state

omit [Fintype ι] in
theorem unparsedStep_of_none (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) (h : knownAnswer model known bytes = none) :
    unparsedStep model bytes known state = readOutside bytes state := by
  simp only [unparsedStep, h]

omit [Fintype ι] in
theorem unparsedStep_of_some (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) (answer : R) (h : knownAnswer model known bytes = some answer) :
    unparsedStep model bytes known state = pure (answer, state) := by
  simp only [unparsedStep, h]

omit [Fintype ι] in
/-- The step at an input of no row is an outside read or changes nothing. -/
theorem unparsedStep_cases (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) :
    unparsedStep model bytes known state = readOutside bytes state ∨
      ∃ answer, unparsedStep model bytes known state = pure (answer, state) := by
  cases h : knownAnswer model known bytes with
  | none => exact Or.inl (unparsedStep_of_none model bytes known state h)
  | some answer => exact Or.inr ⟨answer, unparsedStep_of_some model bytes known state answer h⟩

omit [Fintype ι] in
/-- A result of the step at an input of no row is one of an outside read or keeps the state. -/
theorem unparsedStep_support (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) (r : R × DebtState D R ι) (hr : r ∈ support (unparsedStep model bytes known state)) :
    r ∈ support (readOutside bytes state) ∨ r.2 = state := by
  rcases unparsedStep_cases model bytes known state with h | ⟨answer, h⟩
  · rw [h] at hr
    exact Or.inl hr
  · rw [h, support_pure, Set.mem_singleton_iff] at hr
    exact Or.inr (by rw [hr])

omit [Fintype ι] in
theorem unparsedStep_plain (model : HiddenRows.Model D R A ι) (bytes : D) (known : Knowledge ι)
    (state : DebtState D R ι) (h : model.pair bytes = none) :
    unparsedStep model bytes known state = readOutside bytes state :=
  unparsedStep_of_none model bytes known state (by simp only [knownAnswer, h, Option.bind_none])

/-- The comparison step with a fixed hidden table: a row query at an unexposed coordinate records its guess. -/
noncomputable def fixedStep (model : HiddenRows.Model D R A ι) (table : ι → Digest) :
    QueryImpl (HiddenRows.SourceSpec D R ι) (StateT (DebtState D R ι) ProbComp)
  | .inl draw => fun state => (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)
  | .inr (.inr coordinate) => fun state =>
      pure (table coordinate, state.expose coordinate (table coordinate))
  | .inr (.inl bytes) => fun state =>
      match model.parse bytes with
      | none => unparsedStep model bytes state.known state
      | some query => match state.known (model.incoming query.1) with
        | none => readOutside bytes (state.record (model.incoming query.1, query.2))
        | some canonical =>
            if query.2 = canonical then
              pure (model.combine query.1 (table (model.outgoing query.1)),
                state.expose (model.outgoing query.1) (table (model.outgoing query.1)))
            else readOutside bytes state

noncomputable def fixedRun {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (state : DebtState D R ι) :
    ProbComp (α × DebtState D R ι) :=
  (simulateQ (fixedStep model table) computation).run state

omit [Fintype ι] in
theorem fixedRun_pure {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (value : α)
    (state : DebtState D R ι) : fixedRun model table (pure value) state = pure (value, state) := rfl

omit [Fintype ι] in
theorem fixedRun_query_bind {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (input : (HiddenRows.SourceSpec D R ι).Domain)
    (next : (HiddenRows.SourceSpec D R ι).Range input → OracleComp (HiddenRows.SourceSpec D R ι) α)
    (state : DebtState D R ι) :
    fixedRun model table (liftM ((HiddenRows.SourceSpec D R ι).query input) >>= next) state =
      (fixedStep model table input).run state >>= fun result => fixedRun model table (next result.1) result.2 := by
  simp only [fixedRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

omit [Fintype ι] in
theorem fixedStep_unparsed (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (state : DebtState D R ι) (hp : model.parse bytes = none) :
    (fixedStep model table (.inr (.inl bytes))).run state = unparsedStep model bytes state.known state := by
  simp only [fixedStep, StateT.run, hp]

omit [Fintype ι] in
theorem fixedStep_guess (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (state : DebtState D R ι) (query : A × Digest) (hp : model.parse bytes = some query)
    (hk : state.known (model.incoming query.1) = none) :
    (fixedStep model table (.inr (.inl bytes))).run state =
      readOutside bytes (state.record (model.incoming query.1, query.2)) := by
  simp only [fixedStep, StateT.run, hp, hk]

omit [Fintype ι] in
theorem fixedStep_canonical (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (state : DebtState D R ι) (query : A × Digest) (hp : model.parse bytes = some query)
    (canonical : Digest) (hk : state.known (model.incoming query.1) = some canonical)
    (heq : query.2 = canonical) :
    (fixedStep model table (.inr (.inl bytes))).run state =
      pure (model.combine query.1 (table (model.outgoing query.1)),
        state.expose (model.outgoing query.1) (table (model.outgoing query.1))) := by
  simp only [fixedStep, StateT.run, hp, hk, heq, ite_true]

omit [Fintype ι] in
theorem fixedStep_other (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (state : DebtState D R ι) (query : A × Digest) (hp : model.parse bytes = some query)
    (canonical : Digest) (hk : state.known (model.incoming query.1) = some canonical)
    (hne : query.2 ≠ canonical) :
    (fixedStep model table (.inr (.inl bytes))).run state = readOutside bytes state := by
  simp only [fixedStep, StateT.run, hp, hk, hne, ite_false]

omit [Fintype ι] in
theorem fixedStep_draw (model : HiddenRows.Model D R A ι) (table : ι → Digest) (draw : unifSpec.Domain)
    (state : DebtState D R ι) :
    (fixedStep model table (.inl draw)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _) := rfl

omit [Fintype ι] in
theorem fixedStep_reveal (model : HiddenRows.Model D R A ι) (table : ι → Digest) (coordinate : ι)
    (state : DebtState D R ι) :
    (fixedStep model table (.inr (.inr coordinate))).run state =
      pure (table coordinate, state.expose coordinate (table coordinate)) := rfl

/-- Some recorded guess names the table's value. -/
def CorrectGuess (table : ι → Digest) (state : DebtState D R ι) : Prop :=
  ∃ guess ∈ state.guesses, table guess.1 = guess.2

def Agrees (known : Knowledge ι) (table : ι → Digest) : Prop :=
  ∀ coordinate value, known coordinate = some value → table coordinate = value

omit [Fintype ι] in
theorem Agrees.cacheQuery {known : Knowledge ι} {table : ι → Digest} (h : Agrees known table)
    (coordinate : ι) : Agrees (known.cacheQuery coordinate (table coordinate)) table := by
  intro other value hother
  by_cases heq : other = coordinate
  · subst other
    rw [QueryCache.cacheQuery_self] at hother
    exact Option.some.inj hother
  · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hother
    exact h other value hother

omit [Fintype ι] in
theorem stopped_query_bind {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (input : (HiddenRows.SourceSpec D R ι).Domain)
    (next : (HiddenRows.SourceSpec D R ι).Range input → OracleComp (HiddenRows.SourceSpec D R ι) α)
    (known : Knowledge ι) (cache : Cache D R) :
    stopped model table (liftM ((HiddenRows.SourceSpec D R ι).query input) >>= next) known cache =
      stoppedStep model table input (fun value => stopped model table (next value)) known cache := by
  unfold stopped
  rw [OracleComp.construct_query_bind]

omit [Fintype ι] in
theorem stoppedStep_pairStop {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (hp : model.parse bytes = none)
    (hstop : HiddenRows.PairStop model table known bytes) :
    stoppedStep model table (.inr (.inl bytes)) next known cache = pure none := by
  simp only [stoppedStep, hp]
  rw [ite_eq_left hstop]

omit [Fintype ι] in
theorem stoppedStep_unparsed {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (hp : model.parse bytes = none)
    (hstop : ¬HiddenRows.PairStop model table known bytes)
    (hanswer : HiddenRows.pairAnswer model table bytes = none) :
    stoppedStep model table (.inr (.inl bytes)) next known cache =
      outsideRead bytes cache >>= fun result => next result.1 known result.2 := by
  simp only [stoppedStep, hp]
  rw [ite_eq_right hstop, hanswer]
  rfl

omit [Fintype ι] in
theorem stoppedStep_pair {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (hp : model.parse bytes = none)
    (hstop : ¬HiddenRows.PairStop model table known bytes) (answer : R)
    (hanswer : HiddenRows.pairAnswer model table bytes = some answer) :
    stoppedStep model table (.inr (.inl bytes)) next known cache = next answer known cache := by
  simp only [stoppedStep, hp]
  rw [ite_eq_right hstop, hanswer]
  rfl

omit [Fintype ι] [SampleableType R] in
/-- With knowledge that agrees with the table and no stop, the exposed answer of a pair input is its canonical one. -/
theorem knownAnswer_eq_pairAnswer (model : HiddenRows.Model D R A ι) (table : ι → Digest) (known : Knowledge ι)
    (bytes : D) (hagree : Agrees known table) (hstop : ¬HiddenRows.PairStop model table known bytes) :
    knownAnswer model known bytes = HiddenRows.pairAnswer model table bytes := by
  unfold knownAnswer HiddenRows.pairAnswer
  cases hpair : model.pair bytes with
  | none => rfl
  | some p =>
      simp only [Option.bind_some]
      by_cases hc : HiddenRows.PairCanon table p
      · have hk : known p.left ≠ none ∧ known p.right ≠ none := by
          by_contra h
          exact hstop ⟨p, hpair, hc, h⟩
        obtain ⟨vl, hvl⟩ := Option.ne_none_iff_exists'.1 hk.1
        obtain ⟨vr, hvr⟩ := Option.ne_none_iff_exists'.1 hk.2
        have hkn : HiddenRows.PairKnown known p :=
          ⟨by rw [hvl, ← hagree _ _ hvl, hc.1], by rw [hvr, ← hagree _ _ hvr, hc.2]⟩
        rw [ite_eq_left hc, ite_eq_left hkn]
      · have hkn : ¬HiddenRows.PairKnown known p := fun h => hc ⟨hagree _ _ h.1, hagree _ _ h.2⟩
        rw [ite_eq_right hc, ite_eq_right hkn]

omit [Fintype ι] [SampleableType R] in
theorem knownAnswer_of_stop (model : HiddenRows.Model D R A ι) (table : ι → Digest) (known : Knowledge ι)
    (bytes : D) (hstop : HiddenRows.PairStop model table known bytes) : knownAnswer model known bytes = none := by
  obtain ⟨p, hpair, -, hnot⟩ := hstop
  unfold knownAnswer
  simp only [hpair, Option.bind_some]
  refine ite_eq_right fun h => hnot ⟨?_, ?_⟩
  · rw [h.1]; exact Option.some_ne_none _
  · rw [h.2]; exact Option.some_ne_none _

/-- Some cached input is the canonical input of a pair row. -/
def PairHit (model : HiddenRows.Model D R A ι) (table : ι → Digest) (state : DebtState D R ι) : Prop :=
  ∃ bytes p, model.pair bytes = some p ∧ state.cache bytes ≠ none ∧ HiddenRows.PairCanon table p

/-- Every pair row has both coordinates exposed. -/
def PairsExposed (model : HiddenRows.Model D R A ι) (known : Knowledge ι) : Prop :=
  ∀ bytes p, model.pair bytes = some p → known p.left ≠ none ∧ known p.right ≠ none

omit [Fintype ι] [SampleableType R] in
theorem PairsExposed.cacheQuery {model : HiddenRows.Model D R A ι} {known : Knowledge ι}
    (h : PairsExposed model known) (coordinate : ι) (value : Digest) :
    PairsExposed model (known.cacheQuery coordinate value) := by
  have key : ∀ other : ι, known other ≠ none → known.cacheQuery coordinate value other ≠ none := by
    intro other hother
    by_cases heq : other = coordinate
    · rw [heq, QueryCache.cacheQuery_self]
      exact Option.some_ne_none value
    · rwa [QueryCache.cacheQuery_of_ne _ _ heq]
  exact fun bytes p hp => (h bytes p hp).imp (key _) (key _)

omit [Fintype ι] in
/-- An outside read keeps every cached input and caches its own. -/
theorem readOutside_cache_mono (bytes : D) (state : DebtState D R ι) (result : R × DebtState D R ι)
    (hresult : result ∈ support (readOutside bytes state)) :
    result.2.cache bytes ≠ none ∧ ∀ x, state.cache x ≠ none → result.2.cache x ≠ none := by
  simp only [readOutside, support_map, Set.mem_image] at hresult
  obtain ⟨read, hread, rfl⟩ := hresult
  cases hc : state.cache bytes with
  | some value =>
      rw [outsideRead, QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hread
      subst read
      exact ⟨by simp [hc], fun x hx => hx⟩
  | none =>
      rw [outsideRead, QueryImpl.withCaching_run_none _ hc, support_map] at hread
      obtain ⟨value, _, rfl⟩ := hread
      refine ⟨by simp [QueryCache.cacheQuery_self], fun x hx => ?_⟩
      have hne : x ≠ bytes := fun h => hx (h ▸ hc)
      simpa [QueryCache.cacheQuery_of_ne _ _ hne] using hx

omit [Fintype ι] in
theorem stoppedStep_stop {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (query : A × Digest) (hp : model.parse bytes = some query)
    (hstop : known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1)) :
    stoppedStep model table (.inr (.inl bytes)) next known cache = pure none := by
  simp only [stoppedStep, hp]
  rw [ite_eq_left hstop]

omit [Fintype ι] in
theorem stoppedStep_miss {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (query : A × Digest) (hp : model.parse bytes = some query)
    (hmiss : query.2 ≠ table (model.incoming query.1)) :
    stoppedStep model table (.inr (.inl bytes)) next known cache =
      outsideRead bytes cache >>= fun result => next result.1 known result.2 := by
  simp only [stoppedStep, hp]
  rw [ite_eq_right (fun h => hmiss h.2), ite_eq_right hmiss]

omit [Fintype ι] in
theorem stoppedStep_canonical {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (query : A × Digest) (hp : model.parse bytes = some query)
    (hknown : known (model.incoming query.1) ≠ none) (hhit : query.2 = table (model.incoming query.1)) :
    stoppedStep model table (.inr (.inl bytes)) next known cache =
      next (model.combine query.1 (table (model.outgoing query.1)))
        (known.cacheQuery (model.outgoing query.1) (table (model.outgoing query.1))) cache := by
  simp only [stoppedStep, hp]
  rw [ite_eq_right (fun h => hknown h.1), ite_eq_left hhit]

omit [Fintype ι] in
theorem fixedRun_guesses_mono {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (state : DebtState D R ι)
    (result : α × DebtState D R ι) (hresult : result ∈ support (fixedRun model table computation state)) :
    ∀ guess ∈ state.guesses, guess ∈ result.2.guesses := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      rw [fixedRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact fun _ h => h
  | query_bind input next ih =>
      rw [fixedRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      intro guess hguess
      refine ih first.1 first.2 hrest guess ?_
      rcases input with draw | (bytes | coordinate)
      · rw [fixedStep_draw, support_map, Set.mem_image] at hfirst
        obtain ⟨_, _, rfl⟩ := hfirst
        exact hguess
      · have hread : ∀ base : DebtState D R ι,
            first ∈ support (readOutside bytes base) → first.2.guesses = base.guesses := by
          intro base h
          simp only [readOutside, support_map, Set.mem_image] at h
          obtain ⟨_, _, rfl⟩ := h
          rfl
        cases hp : model.parse bytes with
        | none =>
            rw [fixedStep_unparsed model table bytes state hp] at hfirst
            rcases unparsedStep_support model bytes _ state first hfirst with h | h
            · rw [hread _ h]
              exact hguess
            · rwa [h]
        | some query =>
            cases hk : state.known (model.incoming query.1) with
            | none =>
                rw [fixedStep_guess model table bytes state query hp hk] at hfirst
                rw [hread _ hfirst]
                exact List.mem_cons_of_mem _ hguess
            | some canonical =>
                by_cases heq : query.2 = canonical
                · rw [fixedStep_canonical model table bytes state query hp canonical hk heq, support_pure,
                    Set.mem_singleton_iff] at hfirst
                  subst first
                  exact hguess
                · rw [fixedStep_other model table bytes state query hp canonical hk heq] at hfirst
                  rw [hread _ hfirst]
                  exact hguess
      · rw [fixedStep_reveal, support_pure, Set.mem_singleton_iff] at hfirst
        subst first
        exact hguess

omit [Fintype ι] in
theorem fixedRun_cache_mono {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (state : DebtState D R ι)
    (result : α × DebtState D R ι) (hresult : result ∈ support (fixedRun model table computation state)) :
    ∀ x, state.cache x ≠ none → result.2.cache x ≠ none := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      rw [fixedRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact fun _ h => h
  | query_bind input next ih =>
      rw [fixedRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      intro x hx
      refine ih first.1 first.2 hrest x ?_
      rcases input with draw | (bytes | coordinate)
      · rw [fixedStep_draw, support_map, Set.mem_image] at hfirst
        obtain ⟨_, _, rfl⟩ := hfirst
        exact hx
      · cases hp : model.parse bytes with
        | none =>
            rw [fixedStep_unparsed model table bytes state hp] at hfirst
            exact (unparsedStep_support model bytes _ state first hfirst).elim
              (fun h => (readOutside_cache_mono bytes state first h).2 x hx) (fun h => h ▸ hx)
        | some query =>
            cases hk : state.known (model.incoming query.1) with
            | none =>
                rw [fixedStep_guess model table bytes state query hp hk] at hfirst
                exact (readOutside_cache_mono bytes _ first hfirst).2 x hx
            | some canonical =>
                by_cases heq : query.2 = canonical
                · rw [fixedStep_canonical model table bytes state query hp canonical hk heq, support_pure,
                    Set.mem_singleton_iff] at hfirst
                  subst first
                  exact hx
                · rw [fixedStep_other model table bytes state query hp canonical hk heq] at hfirst
                  exact (readOutside_cache_mono bytes state first hfirst).2 x hx
      · rw [fixedStep_reveal, support_pure, Set.mem_singleton_iff] at hfirst
        subst first
        exact hx

omit [Fintype ι] in
/-- A stopped run stops or is bad only if the comparison records a correct guess, caches the canonical input
of a pair row while some pair row is not exposed at the start, or is bad. -/
theorem stopped_le_fixedRun {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (bad : α × Cache D R → Prop)
    (state : DebtState D R ι) (hagree : Agrees state.known table) :
    Pr{let x ← stopped model table computation state.known state.cache}[(StopOr bad) x] ≤
      Pr{let result ← fixedRun model table computation state}[CorrectGuess table result.2 ∨
        (PairHit model table result.2 ∧ ¬PairsExposed model state.known) ∨
        bad (result.1, result.2.cache)] := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [stopped, OracleComp.construct_pure, fixedRun_pure, prEvent_pure, StopOr]
      split_ifs <;> simp_all
  | query_bind input next ih =>
      rw [stopped_query_bind, fixedRun_query_bind]
      -- an exposure only makes the pair rows more exposed
      have hmono : ∀ (c : ι) (v : Digest) (run : ProbComp (α × DebtState D R ι)),
          Pr{let result ← run}[CorrectGuess table result.2 ∨
            (PairHit model table result.2 ∧ ¬PairsExposed model (state.expose c v).known) ∨
            bad (result.1, result.2.cache)] ≤
          Pr{let result ← run}[CorrectGuess table result.2 ∨
            (PairHit model table result.2 ∧ ¬PairsExposed model state.known) ∨
            bad (result.1, result.2.cache)] := fun c v run =>
        prEvent_mono_of_support _ _ _ fun _ _ h =>
          h.imp_right (Or.imp_left (And.imp_right fun hnot hexp => hnot (hexp.cacheQuery c v)))
      rcases input with draw | (bytes | coordinate)
      · rw [fixedStep_draw]
        simp only [stoppedStep, bind_map_left, OracleComp.prEvent_bind_eq_tsum]
        refine tsum_le_tsum fun value => mul_le_mul' le_rfl ?_
        exact ih value state hagree
      · have hreadStep : ∀ base : DebtState D R ι, base.known = state.known → base.cache = state.cache →
            Pr{let x ← (outsideRead bytes state.cache >>= fun result =>
              stopped model table (next result.1) state.known result.2)}[(StopOr bad) x] ≤
            Pr{let result ← readOutside bytes base >>= fun result => fixedRun model table (next result.1) result.2}[CorrectGuess table result.2 ∨
              (PairHit model table result.2 ∧ ¬PairsExposed model state.known) ∨
              bad (result.1, result.2.cache)] := by
          intro base hknown hcache
          simp only [readOutside, bind_map_left, OracleComp.prEvent_bind_eq_tsum, hcache]
          refine tsum_le_tsum fun result => mul_le_mul' le_rfl ?_
          have h := ih result.1 { base with cache := result.2 } (by simpa [hknown] using hagree)
          simpa [hknown] using h
        cases hp : model.parse bytes with
        | none =>
            rw [fixedStep_unparsed model table bytes state hp]
            by_cases hstop : HiddenRows.PairStop model table state.known bytes
            · rw [stoppedStep_pairStop model table bytes _ _ _ hp hstop, prEvent_pure,
                unparsedStep_of_none model bytes _ state (knownAnswer_of_stop model table _ bytes hstop)]
              simp only [StopOr, ite_true]
              refine le_of_eq (Eq.symm ?_)
              refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => Or.inr (Or.inl ?_)
              rw [mem_support_bind_iff] at hresult
              obtain ⟨first, hfirst, hrest⟩ := hresult
              obtain ⟨p, hpair, hcanon, hnot⟩ := hstop
              exact ⟨⟨bytes, p, hpair, fixedRun_cache_mono model table _ first.2 result hrest bytes
                (readOutside_cache_mono bytes state first hfirst).1, hcanon⟩,
                fun hexp => hnot (hexp bytes p hpair)⟩
            · have heq := knownAnswer_eq_pairAnswer model table state.known bytes hagree hstop
              cases hka : knownAnswer model state.known bytes with
              | none =>
                  rw [unparsedStep_of_none model bytes _ state hka,
                    stoppedStep_unparsed model table bytes _ _ _ hp hstop (heq ▸ hka)]
                  exact hreadStep state rfl rfl
              | some answer =>
                  rw [unparsedStep_of_some model bytes _ state answer hka, pure_bind,
                    stoppedStep_pair model table bytes _ _ _ hp hstop answer (heq ▸ hka)]
                  exact ih answer state hagree
        | some query =>
            cases hk : state.known (model.incoming query.1) with
            | none =>
                rw [fixedStep_guess model table bytes state query hp hk]
                by_cases hguess : query.2 = table (model.incoming query.1)
                · rw [stoppedStep_stop model table bytes _ _ _ query hp ⟨hk, hguess⟩, prEvent_pure]
                  simp only [StopOr, ite_true]
                  refine le_of_eq (Eq.symm ?_)
                  refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => Or.inl ?_
                  rw [mem_support_bind_iff] at hresult
                  obtain ⟨first, hfirst, hrest⟩ := hresult
                  have hstate : first.2.guesses = (model.incoming query.1, query.2) :: state.guesses := by
                    simp only [readOutside, support_map, Set.mem_image] at hfirst
                    obtain ⟨read, _, hread⟩ := hfirst
                    rw [← hread]
                    rfl
                  have hkeep := fixedRun_guesses_mono model table _ first.2 result hrest
                  exact ⟨_, hkeep _ (by rw [hstate]; exact List.mem_cons_self), hguess.symm⟩
                · rw [stoppedStep_miss model table bytes _ _ _ query hp hguess]
                  exact hreadStep _ rfl rfl
            | some canonical =>
                have hcanon : table (model.incoming query.1) = canonical := hagree _ _ hk
                by_cases heq : query.2 = canonical
                · rw [fixedStep_canonical model table bytes state query hp canonical hk heq, pure_bind,
                    stoppedStep_canonical model table bytes _ _ _ query hp (by simp [hk]) (heq.trans hcanon.symm)]
                  exact le_trans (ih _ (state.expose (model.outgoing query.1) (table (model.outgoing query.1)))
                    (hagree.cacheQuery _)) (hmono _ _ _)
                · rw [fixedStep_other model table bytes state query hp canonical hk heq,
                    stoppedStep_miss model table bytes _ _ _ query hp (fun h => heq (h.trans hcanon))]
                  exact hreadStep state rfl rfl
      · rw [fixedStep_reveal, pure_bind]
        simp only [stoppedStep]
        exact le_trans (ih _ (state.expose coordinate (table coordinate)) (hagree.cacheQuery coordinate))
          (hmono _ _ _)

noncomputable def sampleCoordinate (coordinate : ι) (state : DebtState D R ι) :
    ProbComp (Digest × DebtState D R ι) :=
  (fun result => (result.1, { state with known := result.2 })) <$>
    (randomOracle (spec := ι →ₒ Digest) coordinate).run state.known

/-- The comparison with lazily sampled reveals; guesses are recorded and never checked. -/
noncomputable def lazyStep (model : HiddenRows.Model D R A ι) :
    QueryImpl (HiddenRows.SourceSpec D R ι) (StateT (DebtState D R ι) ProbComp)
  | .inl draw => fun state => (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)
  | .inr (.inr coordinate) => fun state => sampleCoordinate coordinate state
  | .inr (.inl bytes) => fun state =>
      match model.parse bytes with
      | none => unparsedStep model bytes state.known state
      | some query => match state.known (model.incoming query.1) with
        | none => readOutside bytes (state.record (model.incoming query.1, query.2))
        | some canonical =>
            if query.2 = canonical then
              (fun result => (model.combine query.1 result.1, result.2)) <$>
                sampleCoordinate (model.outgoing query.1) state
            else readOutside bytes state

noncomputable def lazyRun {α : Type} (model : HiddenRows.Model D R A ι)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (state : DebtState D R ι) :
    ProbComp (α × DebtState D R ι) :=
  (simulateQ (lazyStep model) computation).run state

omit [Fintype ι] in
theorem lazyRun_pure {α : Type} (model : HiddenRows.Model D R A ι) (value : α) (state : DebtState D R ι) :
    lazyRun model (pure value) state = pure (value, state) := rfl

omit [Fintype ι] in
theorem lazyRun_query_bind {α : Type} (model : HiddenRows.Model D R A ι)
    (input : (HiddenRows.SourceSpec D R ι).Domain)
    (next : (HiddenRows.SourceSpec D R ι).Range input → OracleComp (HiddenRows.SourceSpec D R ι) α)
    (state : DebtState D R ι) :
    lazyRun model (liftM ((HiddenRows.SourceSpec D R ι).query input) >>= next) state =
      (lazyStep model input).run state >>= fun result => lazyRun model (next result.1) result.2 := by
  simp only [lazyRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

omit [Fintype ι] in
theorem lazyStep_draw (model : HiddenRows.Model D R A ι) (draw : unifSpec.Domain) (state : DebtState D R ι) :
    (lazyStep model (.inl draw)).run state =
      (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _) := rfl

omit [Fintype ι] in
theorem lazyStep_reveal (model : HiddenRows.Model D R A ι) (coordinate : ι) (state : DebtState D R ι) :
    (lazyStep model (.inr (.inr coordinate))).run state = sampleCoordinate coordinate state := rfl

omit [Fintype ι] in
theorem lazyStep_unparsed (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι)
    (hp : model.parse bytes = none) :
    (lazyStep model (.inr (.inl bytes))).run state = unparsedStep model bytes state.known state := by
  simp only [lazyStep, StateT.run, hp]

omit [Fintype ι] in
theorem lazyStep_plain (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι)
    (h : model.Plain bytes) :
    (lazyStep model (.inr (.inl bytes))).run state = readOutside bytes state := by
  rw [lazyStep_unparsed model bytes state h.1, unparsedStep_plain model bytes _ state h.2]

omit [Fintype ι] in
theorem lazyStep_guess (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι)
    (query : A × Digest) (hp : model.parse bytes = some query)
    (hk : state.known (model.incoming query.1) = none) :
    (lazyStep model (.inr (.inl bytes))).run state =
      readOutside bytes (state.record (model.incoming query.1, query.2)) := by
  simp only [lazyStep, StateT.run, hp, hk]

omit [Fintype ι] in
theorem lazyStep_canonical (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι)
    (query : A × Digest) (hp : model.parse bytes = some query) (canonical : Digest)
    (hk : state.known (model.incoming query.1) = some canonical) (heq : query.2 = canonical) :
    (lazyStep model (.inr (.inl bytes))).run state =
      (fun result => (model.combine query.1 result.1, result.2)) <$>
        sampleCoordinate (model.outgoing query.1) state := by
  simp only [lazyStep, StateT.run, hp, hk, heq, ite_true]

omit [Fintype ι] in
theorem lazyStep_other (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι)
    (query : A × Digest) (hp : model.parse bytes = some query) (canonical : Digest)
    (hk : state.known (model.incoming query.1) = some canonical) (hne : query.2 ≠ canonical) :
    (lazyStep model (.inr (.inl bytes))).run state = readOutside bytes state := by
  simp only [lazyStep, StateT.run, hp, hk, hne, ite_false]

/-- Joint law of the completed table and a run. -/
noncomputable def withTable {α : Type} (run : (ι → Digest) → ProbComp α) (known : Knowledge ι) :
    ProbComp ((ι → Digest) × α) :=
  completion known >>= fun table => (fun result => (table, result)) <$> run table

omit [Fintype ι] [SampleableType R] in
theorem sampleCoordinate_expose (coordinate : ι) (state : DebtState D R ι) (result : Digest × DebtState D R ι)
    (hresult : result ∈ support (sampleCoordinate coordinate state)) :
    result.2 = state.expose coordinate result.1 := by
  simp only [sampleCoordinate, support_map, Set.mem_image] at hresult
  obtain ⟨sample, hsample, rfl⟩ := hresult
  cases hc : state.known coordinate with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at hsample
      obtain ⟨value, _, rfl⟩ := hsample
      rfl
  | some value =>
      rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hsample
      subst sample
      simp only [DebtState.expose]
      congr 1
      apply QueryCache.ext
      intro other
      by_cases heq : other = coordinate
      · subst other
        rw [QueryCache.cacheQuery_self, hc]
      · rw [QueryCache.cacheQuery_of_ne _ _ heq]

omit [Fintype ι] in
theorem randomOracle_known_support (known : Knowledge ι) (coordinate : ι) (result : Digest × Knowledge ι)
    (hresult : result ∈ support ((randomOracle (spec := ι →ₒ Digest) coordinate).run known)) :
    result.2 = known.cacheQuery coordinate result.1 := by
  cases hc : known coordinate with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at hresult
      obtain ⟨value, _, rfl⟩ := hresult
      rfl
  | some value =>
      rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      apply QueryCache.ext
      intro other
      by_cases heq : other = coordinate
      · subst other
        simp only [QueryCache.cacheQuery_self, hc]
      · simp only [QueryCache.cacheQuery_of_ne _ _ heq]

omit [SampleableType R] in
theorem withTable_reveal {β : Type} (coordinate : ι) (state : DebtState D R ι)
    (continuation : Digest → DebtState D R ι → (ι → Digest) → ProbComp β) :
    (completion state.known >>= fun table =>
        continuation (table coordinate) (state.expose coordinate (table coordinate)) table) =ᵈ (sampleCoordinate coordinate state >>= fun result =>
        completion result.2.known >>= continuation result.1 result.2) := by
  refine (completion_reveal state.known coordinate
    (fun value table => continuation value (state.expose coordinate value) table)).trans ?_
  simp only [sampleCoordinate, bind_map_left]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun sample hsample => ?_
  have hcache := randomOracle_known_support state.known coordinate sample hsample
  simp only [DebtState.expose, ← hcache, EvalDistEq.refl]

omit [SampleableType R] in
theorem withTable_swap {β Y : Type} (step : ProbComp (Y × DebtState D R ι)) (state : DebtState D R ι)
    (hknown : ∀ result ∈ support step, result.2.known = state.known)
    (continuation : Y → DebtState D R ι → (ι → Digest) → ProbComp β) :
    (completion state.known >>= fun table => step >>= fun result => continuation result.1 result.2 table) =ᵈ (step >>= fun result => completion result.2.known >>= continuation result.1 result.2) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun result hresult => ?_
  simp only [hknown result hresult, EvalDistEq.refl]

omit [Fintype ι] in
theorem readOutside_known (bytes : D) (state : DebtState D R ι) :
    ∀ result ∈ support (readOutside bytes state), result.2.known = state.known := by
  intro result hresult
  simp only [readOutside, support_map, Set.mem_image] at hresult
  obtain ⟨_, _, rfl⟩ := hresult
  rfl

omit [Fintype ι] in
theorem unparsedStep_known (model : HiddenRows.Model D R A ι) (bytes : D) (state : DebtState D R ι) :
    ∀ result ∈ support (unparsedStep model bytes state.known state), result.2.known = state.known :=
  fun result hresult => (unparsedStep_support model bytes _ state result hresult).elim
    (readOutside_known bytes state result) (congrArg _)

/-- Completing the table first and running the fixed comparison has the same joint law as the
lazy comparison followed by completion of the unexposed coordinates. -/
theorem withTable_fixedRun {α : Type} (model : HiddenRows.Model D R A ι)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (state : DebtState D R ι) :
    withTable (fun table => fixedRun model table computation state) state.known =ᵈ (lazyRun model computation state >>= fun result =>
        (fun table => (table, result)) <$> completion result.2.known) := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [withTable, fixedRun_pure, lazyRun_pure, map_pure, pure_bind]
      rw [map_eq_bind_pure_comp]
      rfl
  | query_bind input next ih =>
      simp only [withTable, fixedRun_query_bind, lazyRun_query_bind, map_bind]
      have hstep : ∀ (step : ProbComp ((HiddenRows.SourceSpec D R ι).Range input × DebtState D R ι)),
          (∀ result ∈ support step, result.2.known = state.known) →
          (completion state.known >>= fun table => step >>= fun result =>
              (fun r => (table, r)) <$> fixedRun model table (next result.1) result.2) =ᵈ (step >>= fun result => lazyRun model (next result.1) result.2 >>= fun r =>
              (fun table => (table, r)) <$> completion r.2.known) := by
        intro step hknown
        refine (withTable_swap step state hknown
          (fun value after table => (fun r => (table, r)) <$> fixedRun model table (next value) after)).trans ?_
        refine EvalDistEq.bind_right _ fun result => ?_
        exact ih result.1 result.2
      have hreveal : ∀ (coordinate : ι) (label : Digest → (HiddenRows.SourceSpec D R ι).Range input),
          (completion state.known >>= fun table =>
              (fun r => (table, r)) <$> fixedRun model table (next (label (table coordinate)))
                (state.expose coordinate (table coordinate))) =ᵈ (sampleCoordinate coordinate state >>= fun result =>
              lazyRun model (next (label result.1)) result.2 >>= fun r =>
                (fun table => (table, r)) <$> completion r.2.known) := by
        intro coordinate label
        refine (withTable_reveal coordinate state
          (fun value after table => (fun r => (table, r)) <$> fixedRun model table (next (label value)) after)).trans ?_
        refine EvalDistEq.bind_right _ fun result => ?_
        exact ih (label result.1) result.2
      rcases input with draw | (bytes | coordinate)
      · simp only [fixedStep_draw, lazyStep_draw]
        apply hstep
        intro result hresult
        rw [support_map, Set.mem_image] at hresult
        obtain ⟨_, _, rfl⟩ := hresult
        rfl
      · cases hp : model.parse bytes with
        | none =>
            simp only [fixedStep_unparsed (model := model) (bytes := bytes) (state := state) (hp := hp),
              lazyStep_unparsed model bytes state hp, bind_assoc]
            exact hstep _ (unparsedStep_known model bytes state)
        | some query =>
            cases hk : state.known (model.incoming query.1) with
            | none =>
                simp only [fixedStep_guess (model := model) (bytes := bytes) (state := state) (query := query)
                  (hp := hp) (hk := hk), lazyStep_guess model bytes state query hp hk, bind_assoc]
                exact hstep _ (readOutside_known bytes _)
            | some canonical =>
                by_cases heq : query.2 = canonical
                · simp only [fixedStep_canonical (model := model) (bytes := bytes) (state := state)
                    (query := query) (hp := hp) (canonical := canonical) (hk := hk) (heq := heq), pure_bind,
                    lazyStep_canonical model bytes state query hp canonical hk heq, bind_map_left, bind_assoc]
                  exact hreveal (model.outgoing query.1) (model.combine query.1)
                · simp only [fixedStep_other (model := model) (bytes := bytes) (state := state) (query := query)
                    (hp := hp) (canonical := canonical) (hk := hk) (hne := heq),
                    lazyStep_other model bytes state query hp canonical hk heq, bind_assoc]
                  exact hstep _ (readOutside_known bytes state)
      · simp only [fixedStep_reveal, pure_bind, lazyStep_reveal, bind_assoc]
        exact hreveal coordinate id

end leanSphincs.Security.HiddenDebt
