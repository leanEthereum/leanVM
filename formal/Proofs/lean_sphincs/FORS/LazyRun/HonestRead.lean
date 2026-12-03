module

public import FORS.LazyRun.PreparedEncodings
public import FORS.GraphView.Position

-- FORS/LazyRun/Debt.lean
section

@[expose] public section

/-! The forced-failure comparison as a stateful simulation that records every guess made at an
unexposed coordinate. A stopped run either stops at a correct guess or coincides with the
comparison, so "stop or bad" is bounded by "some recorded guess is correct or bad" on the
comparison. Correct guesses are not charged here: they remain events of the joint law, so a
later potential can compose them multiplicatively with other first-hit events. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
noncomputable local instance hiddenDebtDecEqCoordinate : DecidableEq ι := Classical.decEq _

/-- Exposed coordinates, the outside cache, and the guesses made at unexposed coordinates. -/
structure DebtState (D R ι : Type) where
  known : Knowledge ι
  cache : Cache D R
  guesses : List (ι × Digest)

/-- Exposing a coordinate with a given value. -/
noncomputable def DebtState.expose (state : DebtState D R ι) (coordinate : ι) (value : Digest) : DebtState D R ι :=
  { state with known := state.known.cacheQuery coordinate value }

/-- Recording a guess. -/
def DebtState.record (state : DebtState D R ι) (guess : ι × Digest) : DebtState D R ι :=
  { state with guesses := guess :: state.guesses }

/-- An ordinary outside read from a debt state. -/
noncomputable def readOutside (bytes : D) (state : DebtState D R ι) : ProbComp (R × DebtState D R ι) :=
  (fun result => (result.1, { state with cache := result.2 })) <$> outsideRead bytes state.cache

/-- The comparison step with a fixed hidden table: reveals and canonical row continuations read
the table, while a row query at an unexposed coordinate records its guess and is answered by a
fresh outside read, whether or not the guess is correct. -/
noncomputable def fixedStep (model : HiddenRows.Model D R A ι) (table : ι → Digest) :
    QueryImpl (HiddenRows.SourceSpec D R ι) (StateT (DebtState D R ι) ProbComp)
  | .inl draw => fun state => (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)
  | .inr (.inr coordinate) => fun state =>
      pure (table coordinate, state.expose coordinate (table coordinate))
  | .inr (.inl bytes) => fun state =>
      match model.parse bytes with
      | none => readOutside bytes state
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
    (fixedStep model table (.inr (.inl bytes))).run state = readOutside bytes state := by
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

/-- The table extends the exposed coordinates. -/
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
theorem stoppedStep_unparsed {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (bytes : D)
    (next : R → Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)))
    (known : Knowledge ι) (cache : Cache D R) (hp : model.parse bytes = none) :
    stoppedStep model table (.inr (.inl bytes)) next known cache =
      outsideRead bytes cache >>= fun result => next result.1 known result.2 := by
  simp only [stoppedStep, hp]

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
/-- Recorded guesses are never forgotten. -/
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
            rw [hread _ hfirst]
            exact hguess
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
/-- **Stopping coupling.** A stopped run stops or produces a bad result only if the guess-recording
comparison records a correct guess or produces the same bad result. -/
theorem stopped_le_fixedRun {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) (bad : α × Cache D R → Prop)
    (state : DebtState D R ι) (hagree : Agrees state.known table) :
    Pr{let x ← stopped model table computation state.known state.cache}[(StopOr bad) x] ≤
      Pr{let result ← fixedRun model table computation state}[CorrectGuess table result.2 ∨ bad (result.1, result.2.cache)] := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [stopped, OracleComp.construct_pure, fixedRun_pure, prEvent_pure, StopOr]
      split_ifs <;> simp_all
  | query_bind input next ih =>
      rw [stopped_query_bind, fixedRun_query_bind]
      rcases input with draw | (bytes | coordinate)
      · rw [fixedStep_draw]
        simp only [stoppedStep, bind_map_left, OracleComp.prEvent_bind_eq_tsum]
        refine tsum_le_tsum fun value => mul_le_mul' le_rfl ?_
        exact ih value state hagree
      · have hreadStep : ∀ base : DebtState D R ι, base.known = state.known → base.cache = state.cache →
            Pr{let x ← (outsideRead bytes state.cache >>= fun result =>
              stopped model table (next result.1) state.known result.2)}[(StopOr bad) x] ≤
            Pr{let result ← readOutside bytes base >>= fun result => fixedRun model table (next result.1) result.2}[CorrectGuess table result.2 ∨ bad (result.1, result.2.cache)] := by
          intro base hknown hcache
          simp only [readOutside, bind_map_left, OracleComp.prEvent_bind_eq_tsum, hcache]
          refine tsum_le_tsum fun result => mul_le_mul' le_rfl ?_
          have h := ih result.1 { base with cache := result.2 } (by simpa [hknown] using hagree)
          simpa [hknown] using h
        cases hp : model.parse bytes with
        | none =>
            rw [fixedStep_unparsed model table bytes state hp, stoppedStep_unparsed model table bytes _ _ _ hp]
            exact hreadStep state rfl rfl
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
                  exact ih _ (state.expose (model.outgoing query.1) (table (model.outgoing query.1)))
                    (hagree.cacheQuery _)
                · rw [fixedStep_other model table bytes state query hp canonical hk heq,
                    stoppedStep_miss model table bytes _ _ _ query hp (fun h => heq (h.trans hcanon))]
                  exact hreadStep state rfl rfl
      · rw [fixedStep_reveal, pure_bind]
        simp only [stoppedStep]
        exact ih _ (state.expose coordinate (table coordinate)) (hagree.cacheQuery coordinate)

/-! ### Deferred sampling: lazy reveals -/

/-- Lazily sample a coordinate into the exposed cache of a debt state. -/
noncomputable def sampleCoordinate (coordinate : ι) (state : DebtState D R ι) :
    ProbComp (Digest × DebtState D R ι) :=
  (fun result => (result.1, { state with known := result.2 })) <$>
    (randomOracle (spec := ι →ₒ Digest) coordinate).run state.known

/-- The comparison with lazily sampled reveals. Guesses are recorded and never checked. -/
noncomputable def lazyStep (model : HiddenRows.Model D R A ι) :
    QueryImpl (HiddenRows.SourceSpec D R ι) (StateT (DebtState D R ι) ProbComp)
  | .inl draw => fun state => (fun value => (value, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)
  | .inr (.inr coordinate) => fun state => sampleCoordinate coordinate state
  | .inr (.inl bytes) => fun state =>
      match model.parse bytes with
      | none => readOutside bytes state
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
    (lazyStep model (.inr (.inl bytes))).run state = readOutside bytes state := by
  simp only [lazyStep, StateT.run, hp]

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
/-- A reveal commutes with completion: the table value at a sampled coordinate. -/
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
/-- Steps that leave the exposed coordinates unchanged commute with completion. -/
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

/-- **Deferred sampling.** Completing the table first and running the fixed comparison has the
same joint law as the lazy comparison followed by completion of what remains unexposed. -/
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
            exact hstep _ (readOutside_known bytes state)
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

end FORS.Security.HiddenDebt
end

end

-- FORS/LazyRun/Saturation.lean
section

@[expose] public section

/-! A saturating potential on the lazy comparison. Every hash input has at most one target:
none, a fixed digest, or the table value of a hidden coordinate. A guess at an unexposed
coordinate, and an answer whose target is still hidden, become debts of that coordinate; they
are resolved, with exact probability, when the coordinate is sampled. Fixed targets are hit
immediately with probability 2^-128. Composing these hazards multiplicatively keeps the x^2
slack of the bound 1 - (1 - 2^-128)^(2q). The saturation theorem, with weighted payments, is in
`LargeBudget/SurvivalWeight`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
noncomputable local instance saturationDecEqCoordinate : DecidableEq ι := Classical.decEq _

/-- The single possible target of a hash input. -/
inductive TargetKind (ι : Type) where
  | none
  | fixed (value : Digest)
  | hidden (coordinate : ι)

/-- How answers are compared with targets, which inputs have which target, and which inputs are
message-digest queries paying the digest baseline. -/
structure Targeting (D R ι : Type) where
  trunc : R → Digest
  kind : D → TargetKind ι
  digest : D → Prop

variable (tg : Targeting D R ι) (initial : Cache D R)

/-- Values whose exposure at a coordinate would complete a hit: recorded guesses, and truncated
answers of new inputs whose target is that coordinate. -/
def debts (state : DebtState D R ι) (coordinate : ι) : Set Digest :=
  {value | (coordinate, value) ∈ state.guesses} ∪
    {value | ∃ input output, state.cache input = some output ∧ initial input = none ∧
      tg.kind input = .hidden coordinate ∧ tg.trunc output = value}

/-- A new answer equals its fixed target. -/
def FixedHit (state : DebtState D R ι) : Prop :=
  ∃ input output value, state.cache input = some output ∧ initial input = none ∧
    tg.kind input = .fixed value ∧ tg.trunc output = value

/-- A hit already decided by the current state. -/
def Realized (state : DebtState D R ι) : Prop :=
  FixedHit tg initial state ∨ ∃ coordinate value, state.known coordinate = some value ∧
    value ∈ debts tg initial state coordinate

/-- The final hit event once the unexposed coordinates are completed by a table. -/
def Hit (table : ι → Digest) (state : DebtState D R ι) : Prop :=
  Realized tg initial state ∨ ∃ coordinate, state.known coordinate = none ∧
    table coordinate ∈ debts tg initial state coordinate

/-- Number of digests. -/
noncomputable def space : ℝ≥0∞ := (2 : ℝ≥0∞) ^ 128

/-- Probability that completing the unexposed coordinates avoids every debt. -/
noncomputable def survival (state : DebtState D R ι) : ℝ≥0∞ :=
  ∏ coordinate, if state.known coordinate = none then
    1 - ((debts tg initial state coordinate).encard : ℝ≥0∞) / space else 1

theorem card_digest : Fintype.card Digest = 2 ^ 128 := by
  simp [Digest, digestBits]

/-- **Exact avoidance.** Completing a knowledge cache avoids finite sets at its unexposed
coordinates with the product probability. -/
theorem completion_avoid (known : Knowledge ι) (avoid : ι → Finset Digest) :
    Pr{let table ← completion known}[∀ coordinate, known coordinate = none → table coordinate ∉ avoid coordinate] =
      ∏ coordinate, if known coordinate = none then
        (((Fintype.card Digest - (avoid coordinate).card : Nat) : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞))
        else 1 := by
  classical
  let allowed : ι → Finset Digest := fun coordinate =>
    if known coordinate = none then Finset.univ \ avoid coordinate else Finset.univ
  have hset : (Finset.univ.filter (fun fresh : ι → Digest =>
      ∀ coordinate, known coordinate = none → tableExtending known fresh coordinate ∉ avoid coordinate)) =
      Fintype.piFinset allowed := by
    ext fresh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h coordinate
      by_cases hc : known coordinate = none
      · rw [ite_eq_left hc, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := h coordinate hc
        simpa [tableExtending, hc] using this
      · rw [ite_eq_right hc]
        exact Finset.mem_univ _
    · intro h coordinate hc
      have := h coordinate
      rw [ite_eq_left hc, Finset.mem_sdiff] at this
      simpa [tableExtending, hc] using this.2
  rw [completion, prEvent_map, @SampleableType.prEvent_uniformSample _ HiddenReveal.tableSampleable, hset, Fintype.card_piFinset, Fintype.card_fun]
  rw [Nat.cast_prod, Nat.cast_pow, show ((Fintype.card Digest : ℝ≥0∞)) ^ (Fintype.card ι) =
      ∏ _coordinate : ι, (Fintype.card Digest : ℝ≥0∞) by rw [Finset.prod_const, Finset.card_univ],
    ← ENNReal.prod_div_distrib_of_ne_zero]
  · refine Finset.prod_congr rfl fun coordinate _ => ?_
    by_cases hc : known coordinate = none
    · simp only [allowed, ite_eq_left hc, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    · simp only [allowed, ite_eq_right hc, Finset.card_univ]
      exact ENNReal.div_self (by simp) (by simp)
  · intro coordinate _
    simp

/-! ### How debts change -/

omit [Fintype ι] [SampleableType R] in
theorem debts_expose (state : DebtState D R ι) (exposed : ι) (value : Digest) (coordinate : ι) :
    debts tg initial (state.expose exposed value) coordinate = debts tg initial state coordinate := rfl

omit [Fintype ι] [SampleableType R] in
theorem debts_record (state : DebtState D R ι) (guess : ι × Digest) (coordinate : ι) :
    debts tg initial (state.record guess) coordinate =
      if coordinate = guess.1 then insert guess.2 (debts tg initial state coordinate)
      else debts tg initial state coordinate := by
  ext value
  simp only [debts, DebtState.record, List.mem_cons, Set.mem_union, Set.mem_ofPred_eq]
  split_ifs with h
  · subst h
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Prod.ext_iff]
    tauto
  · constructor
    · rintro (⟨heq | hmem⟩ | hcache)
      · exact absurd (congrArg Prod.fst heq) h
      · exact Or.inl hmem
      · exact Or.inr hcache
    · rintro (hmem | hcache)
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hcache

/-- A fresh answer stored in the cache. -/
noncomputable def DebtState.store (state : DebtState D R ι) (input : D) (output : R) : DebtState D R ι :=
  { state with cache := state.cache.cacheQuery input output }

omit [Fintype ι] [SampleableType R] in
theorem debts_store (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) (coordinate : ι) :
    debts tg initial (state.store input output) coordinate =
      if tg.kind input = .hidden coordinate then insert (tg.trunc output) (debts tg initial state coordinate)
      else debts tg initial state coordinate := by
  ext value
  simp only [debts, DebtState.store, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hguess | ⟨other, out, hcache, hinit, hkind, htrunc⟩)
    · split_ifs <;> simp [hguess]
    · by_cases heq : other = input
      · subst other
        rw [QueryCache.cacheQuery_self] at hcache
        cases hcache
        rw [ite_eq_left hkind]
        exact Set.mem_insert_iff.mpr (Or.inl htrunc.symm)
      · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hcache
        have hold : value ∈ debts tg initial state coordinate :=
          Or.inr ⟨other, out, hcache, hinit, hkind, htrunc⟩
        split_ifs
        · exact Set.mem_insert_of_mem _ hold
        · exact hold
  · intro h
    split_ifs at h with hkind
    · rcases h with rfl | (hguess | ⟨other, out, hcache, hinit, hk, htrunc⟩)
      · exact Or.inr ⟨input, output, QueryCache.cacheQuery_self _ _ _, hinitial, hkind, rfl⟩
      · exact Or.inl hguess
      · have hne : other ≠ input := fun heq => by subst heq; simp [hfresh] at hcache
        exact Or.inr ⟨other, out, by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hcache, hinit, hk, htrunc⟩
    · rcases h with hguess | ⟨other, out, hcache, hinit, hk, htrunc⟩
      · exact Or.inl hguess
      · have hne : other ≠ input := fun heq => by subst heq; simp [hfresh] at hcache
        exact Or.inr ⟨other, out, by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hcache, hinit, hk, htrunc⟩

omit [Fintype ι] [SampleableType R] in
theorem fixedHit_store (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) :
    FixedHit tg initial (state.store input output) ↔
      FixedHit tg initial state ∨ ∃ value, tg.kind input = .fixed value ∧ tg.trunc output = value := by
  constructor
  · rintro ⟨other, out, value, hcache, hinit, hkind, htrunc⟩
    by_cases heq : other = input
    · subst other
      simp only [DebtState.store, QueryCache.cacheQuery_self] at hcache
      cases hcache
      exact Or.inr ⟨value, hkind, htrunc⟩
    · simp only [DebtState.store, QueryCache.cacheQuery_of_ne _ _ heq] at hcache
      exact Or.inl ⟨other, out, value, hcache, hinit, hkind, htrunc⟩
  · rintro (⟨other, out, value, hcache, hinit, hkind, htrunc⟩ | ⟨value, hkind, htrunc⟩)
    · have hne : other ≠ input := fun heq => by subst heq; simp [hfresh] at hcache
      exact ⟨other, out, value, by simp only [DebtState.store, QueryCache.cacheQuery_of_ne _ _ hne]; exact hcache,
        hinit, hkind, htrunc⟩
    · exact ⟨input, output, value, QueryCache.cacheQuery_self _ _ _, hinitial, hkind, htrunc⟩

omit [Fintype ι] [SampleableType R] in
theorem fixedHit_record (state : DebtState D R ι) (guess : ι × Digest) :
    FixedHit tg initial (state.record guess) ↔ FixedHit tg initial state := Iff.rfl

omit [Fintype ι] [SampleableType R] in
theorem fixedHit_expose (state : DebtState D R ι) (coordinate : ι) (value : Digest) :
    FixedHit tg initial (state.expose coordinate value) ↔ FixedHit tg initial state := Iff.rfl

/-! ### Survival weight and the final completion -/

/-- Survival weight: zero once a hit is decided, else the avoidance product. -/
noncomputable def weight (state : DebtState D R ι) : ℝ≥0∞ :=
  if Realized tg initial state then 0 else survival tg initial state

theorem space_eq : space = (Fintype.card Digest : ℝ≥0∞) := by
  rw [space, card_digest]
  norm_num

omit [SampleableType R] in
/-- At the end, the survival weight is at most the probability that completion avoids a hit. -/
theorem weight_le_noHit_of (state : DebtState D R ι)
    (hfinite : ∀ coordinate, state.known coordinate = none → (debts tg initial state coordinate).Finite) :
    weight tg initial state ≤ Pr{let table ← completion state.known}[¬Hit tg initial table state] := by
  unfold weight
  split_ifs with hrealized
  · exact bot_le
  · let avoid : ι → Finset Digest := fun coordinate =>
      if h : state.known coordinate = none then (hfinite coordinate h).toFinset else ∅
    have hevent : (fun table => ¬Hit tg initial table state) =
        fun table => ∀ coordinate, state.known coordinate = none → table coordinate ∉ avoid coordinate := by
      funext table
      simp only [Hit, hrealized, false_or, not_exists, not_and]
      refine propext (forall_congr' fun coordinate => imp_congr_right fun hc => ?_)
      simp only [avoid, dite_eq_left hc, Set.Finite.mem_toFinset]
    rw [hevent, completion_avoid]
    refine le_of_eq (Finset.prod_congr rfl fun coordinate _ => ?_)
    split_ifs with hc
    · have hcard : (debts tg initial state coordinate).encard = ((avoid coordinate).card : ℕ∞) := by
        simp only [avoid, dite_eq_left hc]
        rw [Set.Finite.encard_eq_coe_toFinset_card (hfinite coordinate hc)]
      have hle : (avoid coordinate).card ≤ Fintype.card Digest := Finset.card_le_univ _
      rw [hcard, space_eq, ENat.toENNReal_coe, ENNReal.natCast_sub,
        ENNReal.sub_div (fun _ _ => by simp),
        ENNReal.div_self (by simp) (by simp)]
    · rfl

omit [SampleableType R] in
/-- At the end, the survival weight is at most the probability that completion avoids a hit. -/
theorem weight_le_noHit (state : DebtState D R ι) :
    weight tg initial state ≤ Pr{let table ← completion state.known}[¬Hit tg initial table state] := by
  by_cases hfinite : ∀ coordinate, state.known coordinate = none → (debts tg initial state coordinate).Finite
  · exact weight_le_noHit_of tg initial state hfinite
  · push Not at hfinite
    obtain ⟨coordinate, hc, hinfinite⟩ := hfinite
    have hzero : weight tg initial state = 0 := by
      unfold weight
      split_ifs
      · rfl
      · unfold survival
        refine Finset.prod_eq_zero (Finset.mem_univ coordinate) ?_
        rw [ite_eq_left hc, Set.Infinite.encard_eq hinfinite, ENat.toENNReal_top,
          ENNReal.top_div_of_ne_top (by simp [space] : space ≠ ⊤)]
        exact tsub_eq_zero_of_le le_top
    rw [hzero]
    exact bot_le

omit [SampleableType R] in
theorem weight_le_one (state : DebtState D R ι) : weight tg initial state ≤ 1 := by
  unfold weight survival
  split_ifs
  · exact zero_le_one
  · refine Finset.prod_le_one fun coordinate _ => ?_
    split_ifs
    · exact tsub_le_self
    · exact le_rfl

/-! ### Exposing a coordinate is a martingale step -/

omit [Fintype ι] [SampleableType R] in
theorem realized_expose (state : DebtState D R ι) (coordinate : ι) (value : Digest)
    (hc : state.known coordinate = none) :
    Realized tg initial (state.expose coordinate value) ↔
      Realized tg initial state ∨ value ∈ debts tg initial state coordinate := by
  simp only [Realized, fixedHit_expose, debts_expose]
  constructor
  · rintro (hfix | ⟨other, known, hk, hw⟩)
    · exact Or.inl (Or.inl hfix)
    · by_cases heq : other = coordinate
      · subst heq
        simp only [DebtState.expose, QueryCache.cacheQuery_self, Option.some.injEq] at hk
        subst hk
        exact Or.inr hw
      · simp only [DebtState.expose, QueryCache.cacheQuery_of_ne _ _ heq] at hk
        exact Or.inl (Or.inr ⟨other, known, hk, hw⟩)
  · rintro ((hfix | ⟨other, known, hk, hw⟩) | hv)
    · exact Or.inl hfix
    · have hne : other ≠ coordinate := fun h => by subst h; simp [hc] at hk
      exact Or.inr ⟨other, known, by simp only [DebtState.expose, QueryCache.cacheQuery_of_ne _ _ hne, hk], hw⟩
    · exact Or.inr ⟨coordinate, value, by simp only [DebtState.expose, QueryCache.cacheQuery_self], hv⟩

/-- The factor of one unexposed coordinate. -/
noncomputable def factor (state : DebtState D R ι) (coordinate : ι) : ℝ≥0∞ :=
  1 - ((debts tg initial state coordinate).encard : ℝ≥0∞) / space

omit [SampleableType R] in
theorem survival_expose (state : DebtState D R ι) (coordinate : ι) (value : Digest)
    (hc : state.known coordinate = none) :
    survival tg initial state = factor tg initial state coordinate *
      survival tg initial (state.expose coordinate value) := by
  unfold survival
  rw [Fintype.prod_eq_mul_prod_compl coordinate, Fintype.prod_eq_mul_prod_compl coordinate (f := fun other =>
    if (state.expose coordinate value).known other = none then
      1 - ((debts tg initial (state.expose coordinate value) other).encard : ℝ≥0∞) / space else 1)]
  simp only [hc, ite_true, DebtState.expose, QueryCache.cacheQuery_self, reduceCtorEq, ite_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun other hother => ?_
  have hne : other ≠ coordinate := by simpa using hother
  simp only [QueryCache.cacheQuery_of_ne _ _ hne]
  rfl

theorem prob_uniform_not_mem (set : Set Digest) (hfinite : set.Finite) :
    Pr{let value ← ($ᵗ Digest : ProbComp Digest)}[value ∉ set] = 1 - (set.encard : ℝ≥0∞) / space := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hfilter : (Finset.univ.filter fun value : Digest => value ∉ set) = Finset.univ \ hfinite.toFinset := by
    ext value
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Set.Finite.mem_toFinset]
  rw [hfilter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ENNReal.natCast_sub,
    Set.Finite.encard_eq_coe_toFinset_card hfinite, ENat.toENNReal_coe, space_eq,
    ENNReal.sub_div (fun _ _ => by simp),
    ENNReal.div_self (by simp) (by simp)]

omit [SampleableType R] in
/-- **Exposure.** Sampling an unexposed coordinate leaves the survival weight unchanged in
expectation: a debt is hit with exactly its share of the space. -/
theorem weight_expose_mean (state : DebtState D R ι) (coordinate : ι)
    (hc : state.known coordinate = none) (hfinite : (debts tg initial state coordinate).Finite) :
    (∑' value, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = value] *
      weight tg initial (state.expose coordinate value)) = weight tg initial state := by
  by_cases hrealized : Realized tg initial state
  · have hzero : ∀ value, weight tg initial (state.expose coordinate value) = 0 := fun value => by
      rw [weight, ite_eq_left ((realized_expose tg initial state coordinate value hc).2 (Or.inl hrealized))]
    rw [weight, ite_eq_left hrealized]
    exact (tsum_congr fun value => by rw [hzero value, mul_zero]).trans tsum_zero
  · have hrest : ∀ value, survival tg initial (state.expose coordinate value) =
        survival tg initial (state.expose coordinate 0) := by
      intro value
      unfold survival
      refine Finset.prod_congr rfl fun other _ => ?_
      by_cases heq : other = coordinate
      · subst heq
        simp [DebtState.expose, QueryCache.cacheQuery_self]
      · simp only [DebtState.expose, QueryCache.cacheQuery_of_ne _ _ heq]
        rfl
    have hpoint : ∀ value, weight tg initial (state.expose coordinate value) =
        (if value ∈ debts tg initial state coordinate then 0 else 1) *
          survival tg initial (state.expose coordinate 0) := by
      intro value
      rw [weight, hrest]
      by_cases hv : value ∈ debts tg initial state coordinate
      · rw [ite_eq_left ((realized_expose tg initial state coordinate value hc).2 (Or.inr hv)), ite_eq_left hv, zero_mul]
      · have hnot : ¬Realized tg initial (state.expose coordinate value) := fun h =>
          ((realized_expose tg initial state coordinate value hc).1 h).elim hrealized hv
        rw [ite_eq_right hnot, ite_eq_right hv, one_mul]
    simp_rw [hpoint, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    have hprob : (∑' value, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = value] *
        (if value ∈ debts tg initial state coordinate then 0 else 1)) =
        Pr{let value ← ($ᵗ Digest : ProbComp Digest)}[value ∉ debts tg initial state coordinate] := by
      rw [OracleComp.prEvent_eq_tsum_ite]
      refine tsum_congr fun value => ?_
      split_ifs <;> simp only [mul_zero, mul_one]
    rw [hprob, prob_uniform_not_mem _ hfinite, weight, ite_eq_right hrealized,
      survival_expose tg initial state coordinate 0 hc]
    rfl

/-! ### A fresh answer -/

theorem space_ne_zero : space ≠ 0 := by simp [space]

theorem space_ne_top : space ≠ ⊤ := by simp [space]

/-- Averaging the factor after one more uniformly placed debt value. -/
theorem factor_insert_mean (count : ℕ) (hcount : count ≤ 2 ^ 128) :
    (count : ℝ≥0∞) / space * (1 - (count : ℝ≥0∞) / space) +
        (1 - (count : ℝ≥0∞) / space) * (1 - ((count + 1 : ℕ) : ℝ≥0∞) / space) =
      (1 - (count : ℝ≥0∞) / space) * (1 - 1 / space) := by
  set share := (count : ℝ≥0∞) / space with hshare
  set unit := (1 : ℝ≥0∞) / space with hunit
  have hle : share ≤ 1 := by
    rw [hshare, ENNReal.div_le_iff space_ne_zero space_ne_top, one_mul, space]
    exact_mod_cast hcount
  have hsucc : ((count + 1 : ℕ) : ℝ≥0∞) / space = share + unit := by
    rw [hshare, hunit, Nat.cast_succ, ENNReal.add_div]
  rw [hsucc, ← tsub_tsub]
  rcases Nat.lt_or_ge count (2 ^ 128) with hlt | hge
  · have hsharetop : share ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hunitle : unit ≤ 1 - share := by
      rw [ENNReal.le_sub_iff_add_le_right hsharetop hle, hunit, hshare, ← ENNReal.add_div,
        ENNReal.div_le_iff space_ne_zero space_ne_top, one_mul, space]
      have h : 1 + count ≤ 2 ^ 128 := by omega
      exact_mod_cast h
    have hunittop : unit ≠ ⊤ := by rw [hunit]; exact ENNReal.div_ne_top ENNReal.one_ne_top space_ne_zero
    rw [mul_comm share, ← mul_add, add_comm share, ENNReal.sub_add_eq_add_sub hunitle hunittop,
      tsub_add_cancel_of_le hle]
  · have heq : count = 2 ^ 128 := le_antisymm hcount hge
    have hzero : 1 - share = 0 := by
      rw [hshare, heq, space, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_self (by simp) (by simp), tsub_self]
    simp only [hzero, mul_zero, zero_mul, add_zero, zero_tsub]

/-- Truncation of a uniform answer is uniform. -/
def UniformTruncation : Prop :=
  (tg.trunc <$> ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ Digest : ProbComp Digest)

omit [Fintype ι] in
theorem truncation_mean (htrunc : UniformTruncation (R := R) tg) (φ : Digest → ℝ≥0∞) :
    ∑' output, Pr{let x ← ($ᵗ R : ProbComp R)}[x = output] * φ (tg.trunc output) =
      ∑' value, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = value] * φ value := by
  rw [← OracleComp.tsum_prEvent_map_mul]
  refine tsum_congr fun value => ?_
  rw [htrunc.prEvent_eq]

theorem prob_uniform_mem (set : Set Digest) (hfinite : set.Finite) :
    Pr{let value ← ($ᵗ Digest : ProbComp Digest)}[value ∈ set] = (set.encard : ℝ≥0∞) / space := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hfilter : (Finset.univ.filter fun value : Digest => value ∈ set) = hfinite.toFinset := by
    ext value
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  rw [hfilter, Set.Finite.encard_eq_coe_toFinset_card hfinite, ENat.toENNReal_coe, space_eq]

/-- A uniform digest falls in a set or not: the mean of a two-valued function. -/
theorem uniform_split (set : Set Digest) (inside outside : ℝ≥0∞) :
    (∑' value, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = value] * (if value ∈ set then inside else outside)) =
      Pr{let value ← ($ᵗ Digest : ProbComp Digest)}[value ∈ set] * inside +
        Pr{let value ← ($ᵗ Digest : ProbComp Digest)}[value ∉ set] * outside := by
  classical
  rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
    ← tsum_add]
  refine tsum_congr fun value => ?_
  split_ifs <;> simp only [zero_mul, add_zero, zero_add]

omit [SampleableType R] in
theorem survival_split (state : DebtState D R ι) (coordinate : ι) :
    survival tg initial state = (if state.known coordinate = none then factor tg initial state coordinate else 1) *
      ∏ other ∈ ({coordinate}ᶜ : Finset ι), (if state.known other = none then
        factor tg initial state other else 1) := by
  unfold survival factor
  exact Fintype.prod_eq_mul_prod_compl coordinate _

omit [SampleableType R] in
theorem survival_store_eq (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none)
    (hkind : ∀ coordinate, tg.kind input = .hidden coordinate → state.known coordinate ≠ none) :
    survival tg initial (state.store input output) = survival tg initial state := by
  unfold survival
  refine Finset.prod_congr rfl fun coordinate _ => ?_
  have hknown : (state.store input output).known = state.known := rfl
  rw [hknown]
  split_ifs with hc
  · rw [debts_store tg initial state input output hfresh hinitial, ite_eq_right (fun h => hkind coordinate h hc)]
  · rfl

omit [Fintype ι] [SampleableType R] in
theorem realized_store_of_none (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) (hkind : tg.kind input = .none) :
    Realized tg initial (state.store input output) ↔ Realized tg initial state := by
  have hknown : (state.store input output).known = state.known := rfl
  simp only [Realized, fixedHit_store tg initial state input output hfresh hinitial, hkind,
    debts_store tg initial state input output hfresh hinitial, reduceCtorEq, ite_false, false_and,
    exists_false, or_false, hknown]

/-- The truncated values that a fresh answer must avoid, given its target. -/
def Fatal : TargetKind ι → Knowledge ι → Digest → Prop
  | .none, _, _ => False
  | .fixed value, _, output => output = value
  | .hidden coordinate, known, output => known coordinate = some output

omit [Fintype ι] [SampleableType R] in
theorem realized_store (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) :
    Realized tg initial (state.store input output) ↔
      Realized tg initial state ∨ Fatal (tg.kind input) state.known (tg.trunc output) := by
  have hknown : (state.store input output).known = state.known := rfl
  unfold Realized
  rw [fixedHit_store tg initial state input output hfresh hinitial, hknown]
  simp only [debts_store tg initial state input output hfresh hinitial]
  cases hk : tg.kind input with
  | none => simp [Fatal]
  | fixed value =>
      simp only [reduceCtorEq, ite_false, TargetKind.fixed.injEq, exists_eq_left', Fatal]
      exact or_right_comm
  | hidden coordinate =>
      simp only [reduceCtorEq, false_and, exists_false, or_false, TargetKind.hidden.injEq, Fatal]
      constructor
      · rintro (hfix | ⟨other, known, hk', hv⟩)
        · exact Or.inl (Or.inl hfix)
        · split_ifs at hv with hcc
          · subst hcc
            rcases Set.mem_insert_iff.1 hv with rfl | hmem
            · exact Or.inr hk'
            · exact Or.inl (Or.inr ⟨coordinate, known, hk', hmem⟩)
          · exact Or.inl (Or.inr ⟨other, known, hk', hv⟩)
      · rintro ((hfix | ⟨other, known, hk', hv⟩) | hfatal)
        · exact Or.inl hfix
        · refine Or.inr ⟨other, known, hk', ?_⟩
          split_ifs
          · exact Set.mem_insert_of_mem _ hv
          · exact hv
        · exact Or.inr ⟨coordinate, tg.trunc output, hfatal, by rw [ite_eq_left rfl]; exact Set.mem_insert _ _⟩

/-- The survival factors of all coordinates but one. -/
noncomputable def rest (state : DebtState D R ι) (coordinate : ι) : ℝ≥0∞ :=
  ∏ other ∈ ({coordinate}ᶜ : Finset ι), (if state.known other = none then factor tg initial state other else 1)

omit [SampleableType R] in
theorem survival_split' (state : DebtState D R ι) (coordinate : ι) :
    survival tg initial state = (if state.known coordinate = none then factor tg initial state coordinate else 1) *
      rest tg initial state coordinate := survival_split tg initial state coordinate

omit [SampleableType R] in
theorem survival_store_hidden (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) (coordinate : ι)
    (hk : tg.kind input = .hidden coordinate) (hc : state.known coordinate = none) :
    survival tg initial (state.store input output) =
      (1 - ((insert (tg.trunc output) (debts tg initial state coordinate)).encard : ℝ≥0∞) / space) *
        rest tg initial state coordinate := by
  have hknown : (state.store input output).known = state.known := rfl
  rw [survival_split' tg initial _ coordinate, hknown, ite_eq_left hc, factor,
    debts_store tg initial state input output hfresh hinitial, ite_eq_left hk]
  congr 1
  refine Finset.prod_congr rfl fun other hother => ?_
  have hne : other ≠ coordinate := by simpa using hother
  simp only [hknown, factor, debts_store tg initial state input output hfresh hinitial, hk,
    TargetKind.hidden.injEq, hne.symm, ite_false]

theorem tsum_uniform_const (value : ℝ≥0∞) :
    ∑' output, Pr{let x ← ($ᵗ R : ProbComp R)}[x = output] * value = value := by
  rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]

/-- **Fresh answer.** Storing a fresh uniform answer keeps at least a `1 - 2^-128` share of the
survival weight in expectation, whatever its target. -/
theorem weight_store_mean (htrunc : UniformTruncation (R := R) tg) (state : DebtState D R ι)
    (input : D) (hfresh : state.cache input = none) (hinitial : initial input = none)
    (hfinite : ∀ coordinate, (debts tg initial state coordinate).Finite) :
    (1 - 1 / space) * weight tg initial state ≤
      ∑' output, Pr{let x ← ($ᵗ R : ProbComp R)}[x = output] * weight tg initial (state.store input output) := by
  by_cases hrealized : Realized tg initial state
  · rw [weight, ite_eq_left hrealized, mul_zero]
    exact bot_le
  have hweight : ∀ output, weight tg initial (state.store input output) =
      if Fatal (tg.kind input) state.known (tg.trunc output) then 0
      else survival tg initial (state.store input output) := by
    intro output
    rw [weight]
    simp only [realized_store tg initial state input output hfresh hinitial, hrealized, false_or]
  simp_rw [hweight]
  rw [weight, ite_eq_right hrealized]
  -- one fatal truncated value, survival unchanged
  have hone : ∀ fatal : Digest, (∀ output, Fatal (tg.kind input) state.known (tg.trunc output) ↔
      tg.trunc output = fatal) → (∀ output, survival tg initial (state.store input output) =
        survival tg initial state) →
      (1 - 1 / space) * survival tg initial state ≤ ∑' output, Pr{let x ← ($ᵗ R : ProbComp R)}[x = output] *
        (if Fatal (tg.kind input) state.known (tg.trunc output) then 0
          else survival tg initial (state.store input output)) := by
    intro fatal hfatal hsame
    simp_rw [hfatal, hsame]
    have hmean := truncation_mean tg htrunc (fun value => if value = fatal then 0 else survival tg initial state)
    rw [hmean]
    have hsplit := uniform_split ({fatal} : Set Digest) 0 (survival tg initial state)
    simp only [Set.mem_singleton_iff] at hsplit
    have hnot := prob_uniform_not_mem ({fatal} : Set Digest) (Set.finite_singleton _)
    simp only [Set.mem_singleton_iff, Set.encard_singleton] at hnot
    rw [hsplit, mul_zero, zero_add, hnot]
    simp
  cases hk : tg.kind input with
  | none =>
      have hsame : ∀ output, survival tg initial (state.store input output) = survival tg initial state :=
        fun output => survival_store_eq tg initial state input output hfresh hinitial
          (fun coordinate h => by rw [hk] at h; cases h)
      simp only [Fatal, ite_false, hsame, tsum_uniform_const]
      exact mul_le_of_le_one_left' tsub_le_self
  | fixed value =>
      rw [hk] at hone
      exact hone value (fun output => Iff.rfl) fun output =>
        survival_store_eq tg initial state input output hfresh hinitial
          (fun coordinate h => by rw [hk] at h; cases h)
  | hidden coordinate =>
      cases hc : state.known coordinate with
      | some value =>
          rw [hk] at hone
          exact hone value (fun output => by simp only [Fatal, hc, Option.some.injEq]; exact eq_comm)
            fun output => survival_store_eq tg initial state input output hfresh hinitial
              (fun other h => by rw [hk] at h; cases h; rw [hc]; simp)
      | none =>
          have hnot : ∀ output, ¬Fatal (TargetKind.hidden coordinate) state.known (tg.trunc output) := by
            intro output h
            simp [Fatal, hc] at h
          simp only [hnot, ite_false]
          simp_rw [survival_store_hidden tg initial state input _ hfresh hinitial coordinate hk hc]
          have hmean := truncation_mean tg htrunc (fun value =>
            (1 - ((insert value (debts tg initial state coordinate)).encard : ℝ≥0∞) / space) *
              rest tg initial state coordinate)
          rw [hmean]
          set debt := debts tg initial state coordinate with hdebt
          set count := (hfinite coordinate).toFinset.card with hcount
          have hencard : (debt.encard : ℝ≥0∞) = (count : ℝ≥0∞) := by
            rw [Set.Finite.encard_eq_coe_toFinset_card (hfinite coordinate), ENat.toENNReal_coe]
          have hpoint : ∀ value, (1 - ((insert value debt).encard : ℝ≥0∞) / space) *
              rest tg initial state coordinate =
              if value ∈ debt then (1 - (count : ℝ≥0∞) / space) * rest tg initial state coordinate
              else (1 - ((count + 1 : ℕ) : ℝ≥0∞) / space) * rest tg initial state coordinate := by
            intro value
            split_ifs with hv
            · rw [Set.insert_eq_of_mem hv, hencard]
            · rw [Set.encard_insert_of_notMem hv, ENat.toENNReal_add, hencard]
              push_cast
              rfl
          simp_rw [hpoint]
          rw [uniform_split, prob_uniform_mem _ (hfinite coordinate),
            prob_uniform_not_mem _ (hfinite coordinate), hencard, survival_split' tg initial state coordinate,
            ite_eq_left hc, factor, hencard]
          have hle : count ≤ 2 ^ 128 := by
            rw [hcount, ← card_digest]
            exact Finset.card_le_univ _
          have hmean := factor_insert_mean count hle
          refine le_of_eq ?_
          calc (1 - 1 / space) * ((1 - (count : ℝ≥0∞) / space) * rest tg initial state coordinate)
              = ((1 - (count : ℝ≥0∞) / space) * (1 - 1 / space)) * rest tg initial state coordinate := by ring
            _ = _ := by rw [← hmean]; ring

/-! ### Real-valued budget -/

/-- The space size as a real number. -/
noncomputable def spaceReal : ℝ := (2 : ℝ) ^ 128

theorem spaceReal_pos : 0 < spaceReal := by unfold spaceReal; positivity

theorem space_eq_ofReal : space = ENNReal.ofReal spaceReal := by
  rw [space, spaceReal, ENNReal.ofReal_pow (by norm_num)]
  simp

theorem oneSub_div_space (count : ℕ) (hcount : count ≤ 2 ^ 128) :
    1 - (count : ℝ≥0∞) / space = ENNReal.ofReal (1 - count / spaceReal) := by
  have hle : (count : ℝ) / spaceReal ≤ 1 := by
    rw [div_le_one spaceReal_pos, spaceReal]
    exact_mod_cast hcount
  rw [ENNReal.ofReal_sub _ (div_nonneg (Nat.cast_nonneg _) spaceReal_pos.le), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos spaceReal_pos, ← space_eq_ofReal, ENNReal.ofReal_natCast]

/-- Remaining-budget weight: `((N - p - r) / (N - p))^2`, the survival of `r` further probes after
`p` probes, each of which may carry two hazards of size `1 / (N - p)`. -/
noncomputable def budget (probes remaining : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((spaceReal - probes - remaining) / (spaceReal - probes)) ^ 2)

/-- The share kept by one hazard of size `1 / (N - p)`. -/
noncomputable def probeFactor (probes : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - 1 / (spaceReal - probes))

theorem budget_le_one (probes remaining : ℕ) (hbudget : (probes + remaining : ℝ) < spaceReal) :
    budget probes remaining ≤ 1 := by
  rw [budget, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < spaceReal - probes := by linarith
  have hnum : 0 ≤ (spaceReal - probes - remaining) / (spaceReal - probes) := div_nonneg (by linarith) hden.le
  have hone : (spaceReal - probes - remaining) / (spaceReal - probes) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)])
  nlinarith

theorem budget_succ_le (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) ≤ spaceReal) :
    budget probes (remaining + 1) ≤ budget probes remaining := by
  rw [budget, budget]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < spaceReal - probes := by linarith
  push_cast
  have hlow : 0 ≤ (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) :=
    div_nonneg (by linarith) hden.le
  have hord : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) ≤
      (spaceReal - probes - remaining) / (spaceReal - probes) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  nlinarith

theorem budget_le_of_le (probes before after : ℕ) (horder : before ≤ after)
    (hbudget : (probes + after : ℝ) ≤ spaceReal) :
    budget probes after ≤ budget probes before := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le horder
  induction extra with
  | zero => rfl
  | succ extra ih =>
      have hcast : ((before + (extra + 1) : ℕ) : ℝ) = (before + extra : ℕ) + 1 := by push_cast; ring
      rw [hcast] at hbudget
      exact (budget_succ_le probes (before + extra) (by linarith)).trans
        (ih (by omega) (by linarith))

/-- One probe step: two hazards of size `1 / (N - p)` move one unit of budget into the probe count. -/
theorem budget_probe (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) < spaceReal) :
    budget probes (remaining + 1) = probeFactor probes ^ 2 * budget (probes + 1) remaining := by
  have hden : 0 < spaceReal - probes - 1 := by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)]
  have hden' : 0 < spaceReal - probes := by linarith
  have hfactor : 0 ≤ 1 - 1 / (spaceReal - probes) := by
    rw [sub_nonneg, div_le_one hden']
    linarith
  have hden1 : spaceReal - ((probes : ℝ) + 1) ≠ 0 := by linarith
  have hden0 : spaceReal - (probes : ℝ) ≠ 0 := hden'.ne'
  rw [budget, budget, probeFactor, ← ENNReal.ofReal_pow hfactor, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  have key : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) =
      (1 - 1 / (spaceReal - probes)) * ((spaceReal - (probes + 1) - remaining) / (spaceReal - (probes + 1))) := by
    field_simp
    ring
  rw [key, mul_pow]

theorem probeFactor_le_fresh (probes : ℕ) (hprobes : (probes : ℝ) < spaceReal) :
    probeFactor probes ≤ 1 - 1 / space := by
  have hone : (1 : ℕ) ≤ 2 ^ 128 := Nat.one_le_two_pow
  have h := oneSub_div_space 1 hone
  simp only [Nat.cast_one] at h
  rw [h, probeFactor]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < spaceReal - probes := by linarith
  have : 1 / spaceReal ≤ 1 / (spaceReal - probes) :=
    one_div_le_one_div_of_le hden (by linarith [(Nat.cast_nonneg probes : (0 : ℝ) ≤ probes)])
  linarith

/-- A deterministic new debt at a coordinate with at most `p` debts keeps a `probeFactor p` share. -/
theorem probeFactor_debt (count probes : ℕ) (hcount : count ≤ probes) (hprobes : (probes : ℝ) < spaceReal) :
    probeFactor probes * (1 - (count : ℝ≥0∞) / space) ≤ 1 - ((count + 1 : ℕ) : ℝ≥0∞) / space := by
  have hspace : (probes : ℝ) + 1 ≤ spaceReal := by
    have : (probes : ℝ) < spaceReal := hprobes
    have h2 : spaceReal = ((2 ^ 128 : ℕ) : ℝ) := by norm_num [spaceReal]
    rw [h2] at this ⊢
    have : probes < 2 ^ 128 := by exact_mod_cast this
    exact_mod_cast this
  have hnat : count + 1 ≤ 2 ^ 128 := by
    have h2 : spaceReal = ((2 ^ 128 : ℕ) : ℝ) := by norm_num [spaceReal]
    rw [h2] at hspace
    have : probes + 1 ≤ 2 ^ 128 := by exact_mod_cast hspace
    omega
  rw [oneSub_div_space count (by omega), oneSub_div_space (count + 1) hnat, probeFactor,
    ← ENNReal.ofReal_mul]
  · apply ENNReal.ofReal_le_ofReal
    have hden : 0 < spaceReal - probes := by linarith
    have hc : (count : ℝ) ≤ probes := by exact_mod_cast hcount
    push_cast
    have hsp : 0 < spaceReal := spaceReal_pos
    have hden0 : spaceReal - (probes : ℝ) ≠ 0 := hden.ne'
    have hu : (1 / (spaceReal - probes)) * (spaceReal - probes) = 1 := by field_simp
    have hge : 1 ≤ (1 / (spaceReal - probes)) * (spaceReal - count) := by
      calc (1 : ℝ) = _ := hu.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key : (1 - 1 / (spaceReal - probes)) * (1 - count / spaceReal) =
        (1 - (count + 1) / spaceReal) + (1 - (1 / (spaceReal - probes)) * (spaceReal - count)) / spaceReal := by
      field_simp
      ring
    rw [key]
    have : (1 - (1 / (spaceReal - probes)) * (spaceReal - count)) / spaceReal ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hsp.le
    linarith
  · have hden : 0 < spaceReal - probes := by linarith
    rw [sub_nonneg, div_le_one hden]
    linarith

theorem probeFactor_le_one (probes : ℕ) (hprobes : (probes : ℝ) < spaceReal) : probeFactor probes ≤ 1 :=
  (probeFactor_le_fresh probes hprobes).trans tsub_le_self

/-! ### Outside reads and guesses -/

omit [Fintype ι] in
theorem readOutside_cached (bytes : D) (state : DebtState D R ι) (output : R)
    (hc : state.cache bytes = some output) : readOutside bytes state = pure (output, state) := by
  rw [readOutside, outsideRead, QueryImpl.withCaching_run_some _ hc, map_pure]

omit [Fintype ι] in
theorem readOutside_fresh (bytes : D) (state : DebtState D R ι) (hc : state.cache bytes = none) :
    readOutside bytes state = (fun output => (output, state.store bytes output)) <$> ($ᵗ R : ProbComp R) := by
  rw [readOutside, outsideRead, QueryImpl.withCaching_run_none _ hc, Functor.map_map]
  rfl

/-- The prepared cache stays in the run cache. -/
def Prepared (state : DebtState D R ι) : Prop :=
  ∀ input output, initial input = some output → state.cache input = some output

omit [Fintype ι] [SampleableType R] in
theorem initial_none_of_fresh (state : DebtState D R ι) (hprepared : Prepared initial state) (bytes : D)
    (hc : state.cache bytes = none) : initial bytes = none := by
  cases hi : initial bytes with
  | none => rfl
  | some output =>
      have := hprepared bytes output hi
      rw [hc] at this
      cases this

theorem weight_readOutside_mean (htrunc : UniformTruncation (R := R) tg) (bytes : D) (state : DebtState D R ι)
    (hprepared : Prepared initial state) (hfinite : ∀ coordinate, (debts tg initial state coordinate).Finite) :
    (1 - 1 / space) * weight tg initial state ≤
      ∑' result, Pr{let x ← readOutside bytes state}[x = result] * weight tg initial result.2 := by
  cases hc : state.cache bytes with
  | some output =>
      rw [readOutside_cached bytes state output hc, OracleComp.tsum_prEvent_pure_mul]
      exact mul_le_of_le_one_left' tsub_le_self
  | none =>
      rw [readOutside_fresh bytes state hc, OracleComp.tsum_prEvent_map_mul]
      exact weight_store_mean tg initial htrunc state bytes hc
        (initial_none_of_fresh initial state hprepared bytes hc) hfinite

omit [Fintype ι] in
theorem readOutside_support (bytes : D) (state : DebtState D R ι) (result : R × DebtState D R ι)
    (hresult : result ∈ support (readOutside bytes state)) :
    result.2 = state ∨ (state.cache bytes = none ∧ result.2 = state.store bytes result.1) := by
  cases hc : state.cache bytes with
  | some output =>
      rw [readOutside_cached bytes state output hc, support_pure, Set.mem_singleton_iff] at hresult
      subst hresult
      exact Or.inl rfl
  | none =>
      rw [readOutside_fresh bytes state hc, support_map] at hresult
      obtain ⟨output, _, rfl⟩ := hresult
      exact Or.inr ⟨rfl, rfl⟩

omit [Fintype ι] [SampleableType R] in
theorem realized_record (state : DebtState D R ι) (guess : ι × Digest) (hc : state.known guess.1 = none) :
    Realized tg initial (state.record guess) ↔ Realized tg initial state := by
  have hknown : (state.record guess).known = state.known := rfl
  unfold Realized
  rw [fixedHit_record, hknown]
  simp only [debts_record]
  constructor
  · rintro (hfix | ⟨other, value, hk, hv⟩)
    · exact Or.inl hfix
    · split_ifs at hv with hother
      · subst hother
        rw [hc] at hk
        cases hk
      · exact Or.inr ⟨other, value, hk, hv⟩
  · rintro (hfix | ⟨other, value, hk, hv⟩)
    · exact Or.inl hfix
    · refine Or.inr ⟨other, value, hk, ?_⟩
      split_ifs
      · exact Set.mem_insert_of_mem _ hv
      · exact hv

omit [SampleableType R] in
theorem survival_record (state : DebtState D R ι) (guess : ι × Digest) (hc : state.known guess.1 = none) :
    survival tg initial (state.record guess) =
      (1 - ((insert guess.2 (debts tg initial state guess.1)).encard : ℝ≥0∞) / space) *
        rest tg initial state guess.1 := by
  have hknown : (state.record guess).known = state.known := rfl
  rw [survival_split' tg initial _ guess.1, hknown, ite_eq_left hc, factor, debts_record, ite_eq_left rfl]
  congr 1
  unfold rest
  refine Finset.prod_congr rfl fun other hother => ?_
  have hne : other ≠ guess.1 := by simpa using hother
  simp only [hknown, factor, debts_record, hne, ite_false]

omit [SampleableType R] in
/-- **Guess.** Recording a guess at an unexposed coordinate with at most `p` debts keeps a
`probeFactor p` share of the survival weight. -/
theorem weight_record (state : DebtState D R ι) (guess : ι × Digest) (hc : state.known guess.1 = none)
    (hfinite : (debts tg initial state guess.1).Finite) (probes : ℕ)
    (hcount : (debts tg initial state guess.1).encard ≤ probes) (hprobes : (probes : ℝ) < spaceReal) :
    probeFactor probes * weight tg initial state ≤ weight tg initial (state.record guess) := by
  by_cases hrealized : Realized tg initial state
  · rw [weight, ite_eq_left hrealized, mul_zero]
    exact bot_le
  rw [weight, weight, ite_eq_right hrealized, ite_eq_right (by rwa [realized_record tg initial state guess hc]),
    survival_record tg initial state guess hc, survival_split' tg initial state guess.1, ite_eq_left hc, factor,
    ← mul_assoc]
  refine mul_le_mul_left ?_ _
  set count := hfinite.toFinset.card with hcountdef
  have hencard : ((debts tg initial state guess.1).encard : ℝ≥0∞) = (count : ℝ≥0∞) := by
    rw [Set.Finite.encard_eq_coe_toFinset_card hfinite, ENat.toENNReal_coe]
  have hcount' : count ≤ probes := by
    have h : ((count : ℕ) : ℕ∞) ≤ probes := by
      rw [hcountdef, ← Set.Finite.encard_eq_coe_toFinset_card hfinite]
      exact hcount
    exact_mod_cast h
  by_cases hv : guess.2 ∈ debts tg initial state guess.1
  · rw [Set.insert_eq_of_mem hv]
    exact mul_le_of_le_one_left' (probeFactor_le_one probes hprobes)
  · rw [Set.encard_insert_of_notMem hv, ENat.toENNReal_add, hencard]
    have h := probeFactor_debt count probes hcount' hprobes
    push_cast at h ⊢
    exact h

/-! ### The invariant -/

/-- Invariant after `probes` hazardous queries: at most `probes` debts per coordinate, at most
`2 * probes` debts in total, and the prepared cache is kept. -/
structure Inv (state : DebtState D R ι) (probes : ℕ) : Prop where
  finite : ∀ coordinate, (debts tg initial state coordinate).Finite
  bound : ∀ coordinate, (debts tg initial state coordinate).encard ≤ probes
  total : ∑ coordinate, ((debts tg initial state coordinate).encard : ℝ≥0∞) ≤ 2 * probes
  prepared : Prepared initial state

/-- Debt growth from one state to the next, coordinate by coordinate. -/
def Growth (before after : DebtState D R ι) (extra : ι → ℕ) : Prop :=
  ∀ coordinate, (debts tg initial after coordinate).encard ≤
    (debts tg initial before coordinate).encard + extra coordinate

omit [Fintype ι] [SampleableType R] in
theorem Growth.trans {first second third : DebtState D R ι} {extra extra' : ι → ℕ}
    (h : Growth tg initial first second extra) (h' : Growth tg initial second third extra') :
    Growth tg initial first third (extra + extra') := fun coordinate => by
  calc _ ≤ _ := h' coordinate
    _ ≤ (debts tg initial first coordinate).encard + extra coordinate + extra' coordinate := by
        gcongr
        exact h coordinate
    _ = _ := by simp [add_assoc]

omit [Fintype ι] [SampleableType R] in
theorem growth_record (state : DebtState D R ι) (guess : ι × Digest) :
    Growth tg initial state (state.record guess) (fun coordinate => if coordinate = guess.1 then 1 else 0) := by
  intro coordinate
  dsimp only
  rw [debts_record]
  split_ifs
  · simpa using Set.encard_insert_le _ _
  · simp

omit [Fintype ι] [SampleableType R] in
theorem growth_store (state : DebtState D R ι) (input : D) (output : R)
    (hfresh : state.cache input = none) (hinitial : initial input = none) :
    Growth tg initial state (state.store input output)
      (fun coordinate => if tg.kind input = .hidden coordinate then 1 else 0) := by
  intro coordinate
  dsimp only
  rw [debts_store tg initial state input output hfresh hinitial]
  split_ifs
  · simpa using Set.encard_insert_le _ _
  · simp

omit [Fintype ι] [SampleableType R] in
theorem prepared_store (state : DebtState D R ι) (hprepared : Prepared initial state) (input : D) (output : R)
    (hfresh : state.cache input = none) : Prepared initial (state.store input output) := by
  intro other value hother
  by_cases heq : other = input
  · subst heq
    rw [hprepared other value hother] at hfresh
    cases hfresh
  · simp only [DebtState.store, QueryCache.cacheQuery_of_ne _ _ heq]
    exact hprepared other value hother

omit [SampleableType R] in
theorem Inv.same {state state' : DebtState D R ι} {probes : ℕ} (hinv : Inv tg initial state probes)
    (hdebts : ∀ coordinate, debts tg initial state' coordinate = debts tg initial state coordinate)
    (hprepared : Prepared initial state') : Inv tg initial state' probes where
  finite coordinate := by rw [hdebts]; exact hinv.finite coordinate
  bound coordinate := by rw [hdebts]; exact hinv.bound coordinate
  total := by simp only [hdebts]; exact hinv.total
  prepared := hprepared

omit [SampleableType R] in
theorem Inv.expose {state : DebtState D R ι} {probes : ℕ} (hinv : Inv tg initial state probes)
    (coordinate : ι) (value : Digest) : Inv tg initial (state.expose coordinate value) probes :=
  hinv.same tg initial (fun _ => rfl) hinv.prepared

omit [SampleableType R] in
theorem Inv.mono {state : DebtState D R ι} {probes probes' : ℕ} (hinv : Inv tg initial state probes)
    (hle : probes ≤ probes') : Inv tg initial state probes' where
  finite := hinv.finite
  bound coordinate := (hinv.bound coordinate).trans (by exact_mod_cast hle)
  total := hinv.total.trans (by gcongr)
  prepared := hinv.prepared

omit [SampleableType R] in
theorem Inv.grow {state state' : DebtState D R ι} {probes : ℕ} {extra : ι → ℕ}
    (hinv : Inv tg initial state probes) (hgrowth : Growth tg initial state state' extra)
    (hone : ∀ coordinate, extra coordinate ≤ 1) (htwo : ∑ coordinate, extra coordinate ≤ 2)
    (hprepared : Prepared initial state') : Inv tg initial state' (probes + 1) where
  finite coordinate := by
    have hlt : (debts tg initial state' coordinate).encard < ⊤ :=
      (hgrowth coordinate).trans_lt (ENat.add_lt_top.mpr ⟨(hinv.finite coordinate).encard_lt_top,
        ENat.natCast_lt_top _⟩)
    exact Set.encard_lt_top_iff.mp hlt
  bound coordinate := by
    calc _ ≤ _ := hgrowth coordinate
      _ ≤ (probes : ℕ∞) + 1 := add_le_add (hinv.bound coordinate) (by exact_mod_cast hone coordinate)
      _ = _ := by push_cast; rfl
  total := by
    calc ∑ coordinate, ((debts tg initial state' coordinate).encard : ℝ≥0∞)
        ≤ ∑ coordinate, (((debts tg initial state coordinate).encard : ℝ≥0∞) + (extra coordinate : ℝ≥0∞)) := by
          gcongr with coordinate
          have h := hgrowth coordinate
          calc ((debts tg initial state' coordinate).encard : ℝ≥0∞)
              ≤ (((debts tg initial state coordinate).encard + extra coordinate : ℕ∞) : ℝ≥0∞) :=
                ENat.toENNReal_le.mpr h
            _ = _ := by rw [ENat.toENNReal_add]; rfl
      _ = ∑ coordinate, ((debts tg initial state coordinate).encard : ℝ≥0∞) +
          ((∑ coordinate, extra coordinate : ℕ) : ℝ≥0∞) := by rw [Finset.sum_add_distrib]; push_cast; rfl
      _ ≤ 2 * probes + 2 := add_le_add hinv.total (by exact_mod_cast htwo)
      _ = _ := by push_cast; ring
  prepared := hprepared

/-! ### The monitored lazy run -/

section Monitor

open HiddenCost

variable (model : HiddenRows.Model D R A ι) {H : Type} [HonestInputs H D]

/-- One lazy comparison step on the cost interface; ticks change nothing, and an honest read is
answered as the raw query it stands for. -/
noncomputable def costStep : (input : (SourceCostSpec D R ι H).Domain) → DebtState D R ι →
    ProbComp ((SourceCostSpec D R ι H).Range input × DebtState D R ι)
  | .inl input, state => (lazyStep model input).run state
  | .inr (.inl _), state => pure ((), state)
  | .inr (.inr honest), state => (lazyStep model (.inr (.inl (HonestInputs.toInput honest)))).run state

/-- A digest query pays the baseline exactly when no hit is decided yet; an honest read pays
nothing. -/
noncomputable def pays (state : DebtState D R ι) : (SourceCostSpec D R ι H).Domain → ℕ
  | .inl (.inr (.inl bytes)) => if tg.digest bytes ∧ ¬Realized tg initial state then 1 else 0
  | _ => 0

omit [Fintype ι] [SampleableType R] in
theorem erase_query_bind_inl {α : Type} (input : (HiddenRows.SourceSpec D R ι).Domain)
    (next : (HiddenRows.SourceSpec D R ι).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    erase (liftM ((SourceCostSpec D R ι H).query (.inl input)) >>= next) =
      liftM ((HiddenRows.SourceSpec D R ι).query input) >>= fun value => erase (next value) := by
  simp only [erase, simulateQ_bind, simulateQ_spec_query]
  rfl

omit [Fintype ι] [SampleableType R] in
theorem erase_query_bind_inr {α : Type} (amount : ℕ)
    (next : Unit → OracleComp (SourceCostSpec D R ι H) α) :
    erase (liftM ((SourceCostSpec D R ι H).query (.inr (.inl amount))) >>= next) = erase (next ()) := by
  simp only [erase, simulateQ_bind, simulateQ_spec_query]
  rfl

omit [Fintype ι] [SampleableType R] in
theorem erase_query_bind_honest {α : Type} (honest : H)
    (next : R → OracleComp (SourceCostSpec D R ι H) α) :
    erase (liftM ((SourceCostSpec D R ι H).query (.inr (.inr honest))) >>= next) =
      liftM ((HiddenRows.SourceSpec D R ι).query (.inr (.inl (HonestInputs.toInput honest)))) >>= fun value =>
        erase (next value) := by
  simp only [erase, simulateQ_bind, simulateQ_spec_query]
  rfl

end Monitor

/-! ### Step facts -/

section Steps

open HiddenCost

variable (model : HiddenRows.Model D R A ι)

/-- Mean survival weight after one step. -/
noncomputable def meanWeight {β : Type} (step : ProbComp (β × DebtState D R ι)) : ℝ≥0∞ :=
  ∑' result, Pr{let x ← step}[x = result] * weight tg initial result.2

omit [Fintype ι] [SampleableType R] in
theorem sampleCoordinate_known (coordinate : ι) (state : DebtState D R ι) (value : Digest)
    (hc : state.known coordinate = some value) : sampleCoordinate coordinate state = pure (value, state) := by
  rw [sampleCoordinate, QueryImpl.withCaching_run_some _ hc, map_pure]

omit [Fintype ι] [SampleableType R] in
theorem sampleCoordinate_unknown (coordinate : ι) (state : DebtState D R ι) (hc : state.known coordinate = none) :
    sampleCoordinate coordinate state =
      (fun value => (value, state.expose coordinate value)) <$> ($ᵗ Digest : ProbComp Digest) := by
  rw [sampleCoordinate, QueryImpl.withCaching_run_none _ hc, Functor.map_map]
  rfl

omit [SampleableType R] in
theorem meanWeight_sample (coordinate : ι) (state : DebtState D R ι)
    (hfinite : (debts tg initial state coordinate).Finite) :
    meanWeight tg initial (sampleCoordinate coordinate state) = weight tg initial state := by
  cases hc : state.known coordinate with
  | none =>
      rw [meanWeight, sampleCoordinate_unknown coordinate state hc, OracleComp.tsum_prEvent_map_mul]
      exact weight_expose_mean tg initial state coordinate hc hfinite
  | some value => rw [meanWeight, sampleCoordinate_known coordinate state value hc, OracleComp.tsum_prEvent_pure_mul]

omit [SampleableType R] in
theorem meanWeight_map {β γ : Type} (f : β → γ) (step : ProbComp (β × DebtState D R ι)) :
    meanWeight tg initial ((fun result => (f result.1, result.2)) <$> step) = meanWeight tg initial step := by
  rw [meanWeight, meanWeight, OracleComp.tsum_prEvent_map_mul]

theorem meanWeight_readOutside_none (bytes : D) (state : DebtState D R ι) (hk : tg.kind bytes = .none)
    (hprepared : Prepared initial state) :
    meanWeight tg initial (readOutside bytes state) = weight tg initial state := by
  cases hc : state.cache bytes with
  | some output => rw [meanWeight, readOutside_cached bytes state output hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [meanWeight, readOutside_fresh bytes state hc, OracleComp.tsum_prEvent_map_mul]
      have hinitial := initial_none_of_fresh initial state hprepared bytes hc
      have hsame : ∀ output, weight tg initial (state.store bytes output) = weight tg initial state := by
        intro output
        rw [weight, weight, survival_store_eq tg initial state bytes output hc hinitial
          (fun coordinate h => by rw [hk] at h; cases h)]
        simp only [realized_store tg initial state bytes output hc hinitial, hk, Fatal, or_false]
      simp only [hsame]
      exact tsum_uniform_const _

omit [SampleableType R] in
theorem sum_target_le (input : D) :
    ∑ coordinate, (if tg.kind input = .hidden coordinate then 1 else 0 : ℕ) ≤ 1 := by
  cases tg.kind input with
  | none => simp
  | fixed value => simp
  | hidden target => simp [TargetKind.hidden.injEq]

theorem inv_readOutside (bytes : D) (state : DebtState D R ι) (probes : ℕ) (hinv : Inv tg initial state probes)
    (result : R × DebtState D R ι) (hresult : result ∈ support (readOutside bytes state)) :
    Inv tg initial result.2 (probes + 1) := by
  rcases readOutside_support bytes state result hresult with h | ⟨hc, h⟩
  · rw [h]
    exact hinv.mono tg initial (Nat.le_succ _)
  · rw [h]
    exact hinv.grow tg initial (growth_store tg initial state bytes result.1 hc
      (initial_none_of_fresh initial state hinv.prepared bytes hc))
      (fun coordinate => by split_ifs <;> omega) ((sum_target_le tg bytes).trans (by norm_num))
      (prepared_store initial state hinv.prepared bytes result.1 hc)

theorem inv_readOutside_none (bytes : D) (state : DebtState D R ι) (probes : ℕ)
    (hinv : Inv tg initial state probes) (hk : tg.kind bytes = .none)
    (result : R × DebtState D R ι) (hresult : result ∈ support (readOutside bytes state)) :
    Inv tg initial result.2 probes := by
  rcases readOutside_support bytes state result hresult with h | ⟨hc, h⟩
  · rw [h]
    exact hinv
  · rw [h]
    have hinitial := initial_none_of_fresh initial state hinv.prepared bytes hc
    refine hinv.same tg initial (fun coordinate => ?_) (prepared_store initial state hinv.prepared bytes result.1 hc)
    rw [debts_store tg initial state bytes result.1 hc hinitial, ite_eq_right (by rw [hk]; exact fun h => by cases h)]

theorem inv_guess (bytes : D) (state : DebtState D R ι) (guess : ι × Digest) (probes : ℕ)
    (hinv : Inv tg initial state probes) (hrow : tg.kind bytes ≠ .hidden guess.1)
    (result : R × DebtState D R ι) (hresult : result ∈ support (readOutside bytes (state.record guess))) :
    Inv tg initial result.2 (probes + 1) := by
  have hprepared : Prepared initial (state.record guess) := hinv.prepared
  have hfirst := growth_record tg initial state guess
  have hone : (∑ coordinate, (if coordinate = guess.1 then 1 else 0 : ℕ)) = 1 := by simp
  rcases readOutside_support bytes _ result hresult with h | ⟨hc, h⟩
  · rw [h]
    refine hinv.grow tg initial hfirst (fun coordinate => by split_ifs <;> omega) (by rw [hone]; norm_num)
      hprepared
  · rw [h]
    have hinitial := initial_none_of_fresh initial _ hprepared bytes hc
    refine hinv.grow tg initial (hfirst.trans tg initial (growth_store tg initial _ bytes result.1 hc hinitial))
      (fun coordinate => ?_) ?_ (prepared_store initial _ hprepared bytes result.1 hc)
    · simp only [Pi.add_apply]
      by_cases hcoord : coordinate = guess.1
      · subst hcoord
        rw [ite_eq_left rfl, ite_eq_right hrow]
      · rw [ite_eq_right hcoord, zero_add]
        split_ifs <;> omega
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hone]
      have := sum_target_le tg bytes
      omega

/-! ### Budget inequalities for one step -/

theorem probe_inequality (probes remaining : ℕ) (weightValue mean : ℝ≥0∞)
    (hbudget : (probes + remaining + 1 : ℝ) < spaceReal) (hmean : probeFactor probes ^ 2 * weightValue ≤ mean) :
    budget probes (remaining + 1) * weightValue ≤ budget (probes + 1) remaining * mean := by
  rw [budget_probe probes remaining hbudget, mul_comm (probeFactor probes ^ 2), mul_assoc]
  gcongr

/-- Combining one step with the induction hypothesis. -/
theorem combine {β : Type} (step : ProbComp β) (nextWeight nextPay nextEnd : β → ℝ≥0∞)
    (current payment paid nextBudget : ℝ≥0∞)
    (hstep : current + payment * paid ≤ nextBudget * ∑' x, Pr{let y ← step}[y = x] * nextWeight x)
    (hih : ∀ x ∈ support step, nextBudget * nextWeight x + payment * nextPay x ≤ nextEnd x) :
    current + payment * ∑' x, Pr{let y ← step}[y = x] * (paid + nextPay x) ≤ ∑' x, Pr{let y ← step}[y = x] * nextEnd x := by
  have hmass : ∑' x, Pr{let y ← step}[y = x] = 1 := OracleComp.tsum_prEvent_eq_one _
  calc current + payment * ∑' x, Pr{let y ← step}[y = x] * (paid + nextPay x)
      = (current + payment * paid) + ∑' x, Pr{let y ← step}[y = x] * (payment * nextPay x) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
        rw [← ENNReal.tsum_mul_left]
        simp only [mul_left_comm payment]
        ring
    _ ≤ nextBudget * (∑' x, Pr{let y ← step}[y = x] * nextWeight x) + ∑' x, Pr{let y ← step}[y = x] * (payment * nextPay x) :=
        add_le_add hstep le_rfl
    _ = ∑' x, Pr{let y ← step}[y = x] * (nextBudget * nextWeight x + payment * nextPay x) := by
        rw [← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun x => ?_
        ring
    _ ≤ ∑' x, Pr{let y ← step}[y = x] * nextEnd x := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support step
        · gcongr
          exact hih x hx
        · rw [(prEvent_eq_zero_of_not_mem_support _) hx, zero_mul, zero_mul]

end Steps

/-! ### Compatible targetings and the start state -/

section Main

open HiddenCost

variable (model : HiddenRows.Model D R A ι)

/-- Conditions linking targets to the hidden-row model: a row query never targets its own
incoming coordinate, and digest queries are plain untargeted reads. -/
structure Compatible : Prop where
  row : ∀ bytes query, model.parse bytes = some query → tg.kind bytes ≠ .hidden (model.incoming query.1)
  digestKind : ∀ bytes, tg.digest bytes → tg.kind bytes = .none
  digestParse : ∀ bytes, tg.digest bytes → model.parse bytes = none

omit [Fintype ι] in
theorem costStep_inl {H : Type} [HonestInputs H D] (input : (HiddenRows.SourceSpec D R ι).Domain)
    (state : DebtState D R ι) :
    costStep (H := H) model (.inl input) state = (lazyStep model input).run state := rfl

theorem probeFactor_sq_le (probes : ℕ) (hprobes : (probes : ℝ) < spaceReal) (weightValue : ℝ≥0∞) :
    probeFactor probes ^ 2 * weightValue ≤ (1 - 1 / space) * weightValue := by
  gcongr
  calc probeFactor probes ^ 2 = probeFactor probes * probeFactor probes := sq _
    _ ≤ 1 * probeFactor probes := by gcongr; exact probeFactor_le_one probes hprobes
    _ ≤ _ := by rw [one_mul]; exact probeFactor_le_fresh probes hprobes

theorem readOutside_step (htrunc : UniformTruncation (R := R) tg) (bytes : D) (state : DebtState D R ι)
    (probes remaining : ℕ) (hinv : Inv tg initial state probes)
    (hbudget : (probes + remaining + 1 : ℝ) < spaceReal) :
    budget probes (remaining + 1) * weight tg initial state ≤
      budget (probes + 1) remaining * meanWeight tg initial (readOutside bytes state) := by
  refine probe_inequality probes remaining _ _ hbudget ?_
  exact (probeFactor_sq_le probes (by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)]) _).trans
    (weight_readOutside_mean tg initial htrunc bytes state hinv.prepared hinv.finite)

/-- The starting state of the comparison: the prepared cache and no guesses. -/
def DebtState.start (known : Knowledge ι) : DebtState D R ι := ⟨known, initial, []⟩

omit [Fintype ι] [SampleableType R] in
theorem debts_start (known : Knowledge ι) (coordinate : ι) :
    debts tg initial (DebtState.start initial known) coordinate = ∅ := by
  ext value
  simp only [debts, DebtState.start, List.not_mem_nil, Set.ofPred_false, Set.empty_union, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro input output hcache hinitial
  rw [hcache] at hinitial
  cases hinitial

omit [SampleableType R] in
theorem inv_start (known : Knowledge ι) : Inv tg initial (DebtState.start initial known) 0 where
  finite coordinate := by rw [debts_start]; exact Set.finite_empty
  bound coordinate := by rw [debts_start]; simp
  total := by simp [debts_start]
  prepared := fun _ _ h => h

omit [SampleableType R] in
theorem weight_start (known : Knowledge ι) : weight tg initial (DebtState.start initial known) = 1 := by
  have hrealized : ¬Realized tg initial (DebtState.start initial known) := by
    rintro (⟨input, output, value, hcache, hinitial, _⟩ | ⟨coordinate, value, _, hv⟩)
    · change initial input = some output at hcache
      rw [hcache] at hinitial
      cases hinitial
    · rw [debts_start] at hv
      exact hv
  rw [weight, ite_eq_right hrealized, survival]
  refine Finset.prod_eq_one fun coordinate _ => ?_
  split_ifs
  · simp [debts_start]
  · rfl

end Main

end FORS.Security.HiddenDebt
end

end

-- FORS/LazyRun/Interpreter.lean
section

@[expose] public section

/-! One interpreter for cost-level computations: the lazy comparison step, the weighted budget
cap (stopping before a query or tick that exceeds it), the privileged reveals, the original-cost
trace and the saturation payments, all at once. It agrees with the composition of the separate
wrappers, so later arguments can follow the structure of the cost-level program. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestInputs H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Result of an interpreted run: the capped result, the reveals, the trace and, for every
ordinary query in order, its input and whether no hit was decided before it. -/
abbrev Run (D ι α : Type) := Option α × List ι × List (Entry D) × List (D × Bool)

/-- The touch record of one query. -/
noncomputable def touch (state : DebtState D R ι) : (SourceCostSpec D R ι H).Domain → List (D × Bool)
  | .inl (.inr (.inl bytes)) => [(bytes, decide (¬Realized tg initial state))]
  | _ => []

noncomputable def interp {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ℕ → DebtState D R ι → ProbComp (Run D ι α × DebtState D R ι) :=
  OracleComp.construct (fun value _ state => pure ((some value, [], [], []), state))
    (fun input _ next budget state =>
      if sourceCost input ≤ budget then
        costStep model input state >>= fun result =>
          (fun out => ((out.1.1, revealed input ++ out.1.2.1, recorded input ++ out.1.2.2.1,
              touch tg initial state input ++ out.1.2.2.2), out.2)) <$>
            next result.1 (budget - sourceCost input) result.2
      else pure ((none, [], [], []), state)) computation

omit [Fintype ι] in
theorem interp_pure {α : Type} (value : α) (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model (pure value : OracleComp (SourceCostSpec D R ι H) α) budget state =
      pure ((some value, [], [], []), state) := rfl

omit [Fintype ι] in
theorem interp_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model (liftM ((SourceCostSpec D R ι H).query input) >>= next) budget state =
      if sourceCost input ≤ budget then
        costStep model input state >>= fun result =>
          (fun out => ((out.1.1, revealed input ++ out.1.2.1, recorded input ++ out.1.2.2.1,
              touch tg initial state input ++ out.1.2.2.2), out.2)) <$>
            interp tg initial model (next result.1) (budget - sourceCost input) result.2
      else pure ((none, [], [], []), state) := rfl

omit [Fintype ι] in
theorem lazyRun_map {α β : Type} (g : α → β) (computation : OracleComp (HiddenRows.SourceSpec D R ι) α)
    (state : DebtState D R ι) :
    lazyRun model (g <$> computation) state =
      (fun result => (g result.1, result.2)) <$> lazyRun model computation state := by
  simp only [lazyRun, simulateQ_map, StateT.run_map]

omit [Fintype ι] in
theorem lazyRun_erase_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α)
    (state : DebtState D R ι) :
    lazyRun model (erase (liftM ((SourceCostSpec D R ι H).query input) >>= next)) state =
      costStep model input state >>= fun result => lazyRun model (erase (next result.1)) result.2 := by
  rcases input with input | (amount | honest)
  · rw [erase_query_bind_inl, lazyRun_query_bind]; rfl
  · rw [erase_query_bind_inr]
    change _ = (pure ((), state) >>= _)
    rw [pure_bind]
  · rw [erase_query_bind_honest, lazyRun_query_bind]; rfl

omit [Fintype ι] in
/-- The interpreter agrees with the lazy run of the wrapped computation. -/
theorem lazyRun_wrapped {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) :
    lazyRun model (erase (trace (withReveals (cap computation budget)))) state =
      (fun out => (((out.1.1, out.1.2.1), out.1.2.2.1), out.2)) <$>
        interp tg initial model computation budget state := by
  induction computation using OracleComp.inductionOn generalizing budget state with
  | pure value => rfl
  | query_bind input next ih =>
      rw [interp_query_bind]
      change lazyRun model (erase (trace (withReveals (if sourceCost input ≤ budget then
        liftM ((SourceCostSpec D R ι H).query input) >>= fun value => cap (next value) (budget - sourceCost input)
        else pure none)))) state = _
      split_ifs with hcost
      · rw [withReveals_query_bind, trace_query_bind, lazyRun_erase_query_bind, map_bind]
        refine bind_congr fun result => ?_
        rw [trace_map, erase_map, lazyRun_map, erase_map, lazyRun_map, ih, Functor.map_map,
          Functor.map_map, Functor.map_map]
      · rfl

/-! ### The saturation payments in the interpreter -/

/-- Flagged digest touches: digest queries made before any hit was decided. -/
noncomputable def flaggedCount (touches : List (D × Bool)) : ℕ :=
  (touches.filter fun entry => decide (tg.digest entry.1) && entry.2).length

omit [Fintype ι] [SampleableType R] in
theorem flaggedCount_append (first second : List (D × Bool)) :
    flaggedCount tg (first ++ second) = flaggedCount tg first + flaggedCount tg second := by
  simp [flaggedCount, List.filter_append]

omit [Fintype ι] [SampleableType R] in
theorem flaggedCount_touch (state : DebtState D R ι) (input : (SourceCostSpec D R ι H).Domain) :
    flaggedCount tg (touch tg initial state input) = pays tg initial state input := by
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · rfl
  · simp only [touch, pays, flaggedCount, List.filter_cons, List.filter_nil]
    by_cases hd : tg.digest bytes <;> by_cases hr : Realized tg initial state <;> simp [hd, hr]
  · rfl
  · rfl
  · rfl

/-! ### Expected flagged touches -/

/-- Expected number of flagged digest touches of an interpreted run. -/
noncomputable def expectedFlagged {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) : ℝ≥0∞ :=
  ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
    (flaggedCount tg out.1.2.2.2 : ℝ≥0∞)

/-! ### Sequential composition -/

/-- Continue an interpreted run with a second computation, after the first one ended normally. -/
noncomputable def interpThen {α β : Type} (next : α → OracleComp (SourceCostSpec D R ι H) β) (budget : ℕ)
    (out : Run D ι α × DebtState D R ι) : ProbComp (Run D ι β × DebtState D R ι) :=
  match out.1.1 with
  | none => pure ((none, out.1.2.1, out.1.2.2.1, out.1.2.2.2), out.2)
  | some value =>
      (fun out' => ((out'.1.1, out.1.2.1 ++ out'.1.2.1, out.1.2.2.1 ++ out'.1.2.2.1,
          out.1.2.2.2 ++ out'.1.2.2.2), out'.2)) <$>
        interp tg initial model (next value) (budget - traceCost out.1.2.2.1) out.2

omit [Fintype ι] in
theorem interp_bind {α β : Type} (first : OracleComp (SourceCostSpec D R ι H) α)
    (next : α → OracleComp (SourceCostSpec D R ι H) β) (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model (first >>= next) budget state =
      interp tg initial model first budget state >>= interpThen tg initial model next budget := by
  induction first using OracleComp.inductionOn generalizing budget state with
  | pure value =>
      rw [pure_bind, interp_pure, pure_bind]
      simp only [interpThen, traceCost, List.map_nil, List.sum_nil, Nat.sub_zero, List.nil_append]
      rw [show (fun out' : Run D ι β × DebtState D R ι =>
          ((out'.1.1, out'.1.2.1, out'.1.2.2.1, out'.1.2.2.2), out'.2)) = id from rfl, id_map]
  | query_bind input rest ih =>
      rw [bind_assoc, interp_query_bind, interp_query_bind]
      split_ifs with hcost
      · rw [bind_assoc]
        refine bind_congr fun result => ?_
        rw [ih, map_bind, bind_map_left]
        refine bind_congr fun out => ?_
        simp only [interpThen]
        cases out.1.1 with
        | none => simp
        | some value =>
            simp only [Functor.map_map, List.append_assoc, traceCost_append, recorded_cost, Nat.sub_sub]
      · rw [pure_bind]
        rfl

-- From here on `interp` is read through its equations: a hypothesis on the support of an
-- interpreted run, put in weak head normal form when passed as an argument, would run it.
attribute [irreducible] interp

end FORS.Security.HiddenDebt
end

end

-- FORS/LazyRun/Presample.lean
section

@[expose] public section

/-! Storing the answer to an untargeted, unparsed outside input changes neither the debts nor the
realized values of the interpreted lazy comparison (`debts_store_untargeted`,
`realized_store_untargeted`), and the cost of one ordinary step (`ordinaryStep`,
`costStep_ordinary`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Fintype ι] [SampleableType R] in
theorem store_cache_ne (state : DebtState D R ι) (x y : D) (hxy : y ≠ x) (u : R) :
    (state.store x u).cache y = state.cache y := by
  simp only [DebtState.store, QueryCache.cacheQuery_of_ne _ _ hxy]

/-! ### Untargeted inputs do not change the hit state -/

omit [Fintype ι] [SampleableType R] in
theorem debts_store_untargeted (state : DebtState D R ι) (x : D) (u : R) (hk : tg.kind x = .none)
    (coordinate : ι) : debts tg initial (state.store x u) coordinate = debts tg initial state coordinate := by
  ext value
  simp only [debts, DebtState.store, Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨input, out, hcache, hinit, hkind, htrunc⟩
    have hne : input ≠ x := by rintro rfl; rw [hk] at hkind; cases hkind
    exact ⟨input, out, by rwa [QueryCache.cacheQuery_of_ne _ _ hne] at hcache, hinit, hkind, htrunc⟩
  · rintro ⟨input, out, hcache, hinit, hkind, htrunc⟩
    have hne : input ≠ x := by rintro rfl; rw [hk] at hkind; cases hkind
    exact ⟨input, out, by rwa [QueryCache.cacheQuery_of_ne _ _ hne], hinit, hkind, htrunc⟩

omit [Fintype ι] [SampleableType R] in
theorem realized_store_untargeted (state : DebtState D R ι) (x : D) (u : R) (hk : tg.kind x = .none) :
    Realized tg initial (state.store x u) ↔ Realized tg initial state := by
  have hknown : (state.store x u).known = state.known := rfl
  unfold Realized
  simp only [debts_store_untargeted tg initial state x u hk, hknown]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨input, out, value, hcache, hinit, hkind, htrunc⟩
    have hne : input ≠ x := by rintro rfl; rw [hk] at hkind; cases hkind
    exact ⟨input, out, value, by simpa [DebtState.store, QueryCache.cacheQuery_of_ne _ _ hne] using hcache,
      hinit, hkind, htrunc⟩
  · rintro ⟨input, out, value, hcache, hinit, hkind, htrunc⟩
    have hne : input ≠ x := by rintro rfl; rw [hk] at hkind; cases hkind
    exact ⟨input, out, value, by simpa [DebtState.store, QueryCache.cacheQuery_of_ne _ _ hne] using hcache,
      hinit, hkind, htrunc⟩

/-! ### The ordinary step -/

/-- The ordinary-query step, read off the exposed coordinates. -/
noncomputable def ordinaryStep (bytes : D) (known : Knowledge ι) (state : DebtState D R ι) :
    ProbComp (R × DebtState D R ι) :=
  match model.parse bytes with
  | none => readOutside bytes state
  | some query => match known (model.incoming query.1) with
    | none => readOutside bytes (state.record (model.incoming query.1, query.2))
    | some canonical =>
        if query.2 = canonical then
          (fun result => (model.combine query.1 result.1, result.2)) <$>
            sampleCoordinate (model.outgoing query.1) state
        else readOutside bytes state

omit [Fintype ι] in
/-- An honest read steps as the raw query it stands for. -/
theorem costStep_honest {H : Type} [HonestInputs H D] (honest : H) (state : DebtState D R ι) :
    (costStep model (.inr (.inr honest)) state : ProbComp (R × DebtState D R ι)) =
      costStep (H := H) model (.inl (.inr (.inl (HonestInputs.toInput honest)))) state := rfl

omit [Fintype ι] in
theorem costStep_ordinary {H : Type} [HonestInputs H D] (bytes : D) (state : DebtState D R ι) :
    (costStep (H := H) model (.inl (.inr (.inl bytes))) state : ProbComp (R × DebtState D R ι)) =
      ordinaryStep model bytes state.known state := by
  rw [costStep_inl]
  cases hp : model.parse bytes with
  | none =>
      simp only [ordinaryStep, hp]
      exact lazyStep_unparsed model bytes state hp
  | some query =>
      cases hk : state.known (model.incoming query.1) with
      | none =>
          simp only [ordinaryStep, hp, hk]
          exact lazyStep_guess model bytes state query hp hk
      | some canonical =>
          by_cases heq : query.2 = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq]
            exact lazyStep_canonical model bytes state query hp canonical hk heq
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq]
            exact lazyStep_other model bytes state query hp canonical hk heq

end FORS.Security.HiddenDebt
end

end

-- FORS/CoverPotential/Presample.lean
section

@[expose] public section

/-! Fixing the answer to an untargeted, unparsed outside input in advance commutes with the
interpreted lazy comparison: the lazy oracle would draw the same uniform value on first use. So
presampling such an input can only help a final value that is monotone in the cache. The
potentials use this for the digest calls of a pair: a query of one call of a new pair is treated as
a query of all its calls (`storeAll`, `interp_presample_new`). An honest read steps as the raw query
of its input and touches nothing, so the facts hold with honest reads (`SourceCostSpec D R ι H`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Fintype ι] [SampleableType R] in
private theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- Fix the answer to an outside input in advance. -/
noncomputable def presample (x : D) (state : DebtState D R ι) : ProbComp (DebtState D R ι) :=
  match state.cache x with
  | some _ => pure state
  | none => (fun u => state.store x u) <$> ($ᵗ R : ProbComp R)

omit [Params] [Fintype ι] in
theorem presample_cached (x : D) (state : DebtState D R ι) (v : R) (hc : state.cache x = some v) :
    presample x state = pure state := by
  simp only [presample, hc]

omit [Params] [Fintype ι] in
theorem presample_fresh (x : D) (state : DebtState D R ι) (hc : state.cache x = none) :
    presample x state = (fun u => state.store x u) <$> ($ᵗ R : ProbComp R) := by
  simp only [presample, hc]

omit [Params] [Fintype ι] [SampleableType R] in
theorem store_comm (state : DebtState D R ι) (x y : D) (hxy : x ≠ y) (u v : R) :
    (state.store x u).store y v = (state.store y v).store x u := by
  simp only [DebtState.store]
  congr 1
  exact QueryCache.cacheQuery_comm _ hxy _ _

omit [Fintype ι] in
/-- Presampling commutes with an outside read. -/
theorem presample_readOutside {γ : Type} (x y : D) (state : DebtState D R ι)
    (next : R × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => readOutside y s >>= next) =ᵈ (readOutside y state >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  by_cases hxy : y = x
  · subst hxy
    cases hc : state.cache y with
    | some v =>
        simp only [presample_cached y state v hc, readOutside_cached y state v hc, pure_bind, EvalDistEq.refl]
    | none =>
        rw [presample_fresh y state hc, readOutside_fresh y state hc, bind_map_left, bind_map_left]
        apply evalDistEq_of_eq
        refine bind_congr fun u => ?_
        have hst : (state.store y u).cache y = some u := by simp [DebtState.store]
        simp only [readOutside_cached y _ u hst, presample_cached y _ u hst, pure_bind]
  · cases hcx : state.cache x with
    | some v =>
        rw [presample_cached x state v hcx, pure_bind]
        apply evalDistEq_of_eq
        apply bind_congr_of_forall_mem_support
        intro r hr
        rcases readOutside_support y state r hr with h | ⟨_, h⟩
        · obtain ⟨a, b⟩ := r
          simp only at h
          subst h
          simp only [presample_cached x _ v hcx, pure_bind]
        · obtain ⟨a, b⟩ := r
          simp only at h
          subst h
          rw [presample_cached x _ v (by rw [store_cache_ne state y x (Ne.symm hxy) a]; exact hcx), pure_bind]
    | none =>
        rw [presample_fresh x state hcx, bind_map_left]
        cases hcy : state.cache y with
        | some v =>
            rw [readOutside_cached y state v hcy, pure_bind, presample_fresh x state hcx, bind_map_left]
            apply evalDistEq_of_eq
            refine bind_congr fun u => ?_
            rw [readOutside_cached y _ v (by rw [store_cache_ne state x y hxy u]; exact hcy), pure_bind]
        | none =>
            rw [readOutside_fresh y state hcy, bind_map_left]
            have hL : ∀ u, readOutside y (state.store x u) =
                (fun v => (v, (state.store x u).store y v)) <$> ($ᵗ R : ProbComp R) := fun u =>
              readOutside_fresh y _ (by rw [store_cache_ne state x y hxy u]; exact hcy)
            simp only [hL, bind_map_left]
            refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
            apply evalDistEq_of_eq
            refine bind_congr fun v => ?_
            rw [presample_fresh x _ (by rw [store_cache_ne state y x (Ne.symm hxy) v]; exact hcx), bind_map_left]
            refine bind_congr fun u => ?_
            rw [store_comm state x y (Ne.symm hxy) u v]

omit [Fintype ι] in
theorem realized_presample (x : D) (hk : tg.kind x = .none) (state : DebtState D R ι) :
    ∀ s ∈ support (presample x state), Realized tg initial s ↔ Realized tg initial state := by
  intro s hs
  cases hc : state.cache x with
  | some v =>
      rw [presample_cached x state v hc, support_pure, Set.mem_singleton_iff] at hs
      rw [hs]
  | none =>
      rw [presample_fresh x state hc, support_map] at hs
      obtain ⟨u, _, rfl⟩ := hs
      exact realized_store_untargeted tg initial state x u hk

/-! ### Commuting with every comparison step -/

omit [Params] [Fintype ι] in
theorem presample_known (x : D) (state : DebtState D R ι) :
    ∀ s ∈ support (presample x state), s.known = state.known ∧ s.guesses = state.guesses := by
  intro s hs
  cases hc : state.cache x with
  | some v =>
      rw [presample_cached x state v hc, support_pure, Set.mem_singleton_iff] at hs
      rw [hs]
      exact ⟨rfl, rfl⟩
  | none =>
      rw [presample_fresh x state hc, support_map] at hs
      obtain ⟨u, _, rfl⟩ := hs
      exact ⟨rfl, rfl⟩

omit [Params] [Fintype ι] in
theorem presample_record (x : D) (state : DebtState D R ι) (guess : ι × Digest) :
    presample x (state.record guess) = (fun s => s.record guess) <$> presample x state := by
  cases hc : state.cache x with
  | some v =>
      rw [presample_cached x (state.record guess) v hc, presample_cached x state v hc, map_pure]
  | none =>
      rw [presample_fresh x (state.record guess) hc, presample_fresh x state hc, Functor.map_map]
      rfl

omit [Params] [Fintype ι] in
theorem presample_setKnown (x : D) (state : DebtState D R ι) (known : Knowledge ι) :
    presample x { state with known := known } = (fun s => { s with known := known }) <$> presample x state := by
  cases hc : state.cache x with
  | some v =>
      rw [presample_cached x { state with known := known } v hc, presample_cached x state v hc, map_pure]
  | none =>
      rw [presample_fresh x { state with known := known } hc, presample_fresh x state hc, Functor.map_map]
      rfl

omit [Fintype ι] in
theorem presample_sampleCoordinate {γ : Type} (x : D) (coordinate : ι) (state : DebtState D R ι)
    (next : Digest × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => sampleCoordinate coordinate s >>= next) =ᵈ (sampleCoordinate coordinate state >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  have hstep : ∀ s ∈ support (presample x state), sampleCoordinate coordinate s =
      (fun r => (r.1, { s with known := r.2 })) <$>
        (randomOracle (spec := ι →ₒ Digest) coordinate).run state.known := by
    intro s hs
    rw [sampleCoordinate, (presample_known x state s hs).1]
  have hcongr : (presample x state >>= fun s => sampleCoordinate coordinate s >>= next) =
      (presample x state >>= fun s => ((fun r => (r.1, { s with known := r.2 })) <$>
        (randomOracle (spec := ι →ₒ Digest) coordinate).run state.known) >>= next) :=
    bind_congr_of_forall_mem_support _ fun s hs => by rw [hstep s hs]
  rw [hcongr]
  simp only [sampleCoordinate, bind_map_left]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply evalDistEq_of_eq
  refine bind_congr fun r => ?_
  rw [presample_setKnown x state r.2, bind_map_left]

omit [Fintype ι] in
/-- Presampling commutes with an outside read after a deterministic update of the guesses. -/
theorem presample_readOutside_record {γ : Type} (x bytes : D) (state : DebtState D R ι) (guess : ι × Digest)
    (next : R × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => readOutside bytes (s.record guess) >>= next) =ᵈ (readOutside bytes (state.record guess) >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  refine EvalDistEq.trans ?_ (presample_readOutside x bytes (state.record guess) next)
  rw [presample_record, bind_map_left]

omit [Fintype ι] in
theorem presample_ordinaryStep {γ : Type} (x bytes : D) (state : DebtState D R ι)
    (next : R × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => ordinaryStep model bytes state.known s >>= next) =ᵈ (ordinaryStep model bytes state.known state >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  cases hp : model.parse bytes with
  | none =>
      simp only [ordinaryStep, hp]
      exact presample_readOutside x bytes state next
  | some query =>
      cases hk : state.known (model.incoming query.1) with
      | none =>
          simp only [ordinaryStep, hp, hk]
          exact presample_readOutside_record x bytes state _ next
      | some canonical =>
          by_cases heq : query.2 = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq, bind_map_left]
            exact presample_sampleCoordinate x _ state _
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq]
            exact presample_readOutside x bytes state next

omit [Params] [Fintype ι] in
theorem presample_indep {T γ : Type} (x : D) (state : DebtState D R ι) (query : ProbComp T)
    (next : T × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => ((fun v => (v, s)) <$> query) >>= next) =ᵈ (((fun v => (v, state)) <$> query) >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  simp only [bind_map_left]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

variable {H : Type} [HonestInputs H D]

omit [Fintype ι] in
theorem presample_costStep {γ : Type} (x : D) (input : (SourceCostSpec D R ι H).Domain) (state : DebtState D R ι)
    (next : (SourceCostSpec D R ι H).Range input × DebtState D R ι → ProbComp γ) :
    (presample x state >>= fun s => costStep model input s >>= next) =ᵈ (costStep model input state >>= fun r => presample x r.2 >>= fun s => next (r.1, s)) := by
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · exact presample_indep x state (liftM (unifSpec.query draw) : ProbComp _) next
  · have hcongr : (presample x state >>= fun s => costStep (H := H) model (.inl (.inr (.inl bytes))) s >>= next) =
        (presample x state >>= fun s => ordinaryStep model bytes state.known s >>= next) :=
      bind_congr_of_forall_mem_support _ fun s hs => by
        rw [costStep_ordinary, (presample_known x state s hs).1]
    rw [hcongr, costStep_ordinary]
    exact presample_ordinaryStep model x bytes state next
  · change (presample x state >>= fun s => sampleCoordinate coordinate s >>= next) =ᵈ
      (sampleCoordinate coordinate state >>= fun r => presample x r.2 >>= fun s => next (r.1, s))
    exact presample_sampleCoordinate x coordinate state next
  · change (presample x state >>= fun s => (pure ((), s) : ProbComp _) >>= next) =ᵈ
      ((pure ((), state) : ProbComp _) >>= fun r => presample x r.2 >>= fun s => next (r.1, s))
    simp only [pure_bind, EvalDistEq.refl]
  · have hcongr : (presample x state >>= fun s => costStep (H := H) model (.inr (.inr honest)) s >>= next) =
        (presample x state >>= fun s => ordinaryStep model (HonestInputs.toInput honest) state.known s >>= next) :=
      bind_congr_of_forall_mem_support _ fun s hs => by
        rw [costStep_honest, costStep_ordinary, (presample_known x state s hs).1]
    rw [hcongr, costStep_honest, costStep_ordinary]
    exact presample_ordinaryStep model x _ state next

omit [Fintype ι] in
/-- **Presampling an untargeted input commutes with the interpreter.** -/
theorem presample_interp (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget state, (presample x state >>= fun s => interp tg initial model computation budget s) =ᵈ (interp tg initial model computation budget state >>= fun out =>
        (fun s => (out.1, s)) <$> presample x out.2) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state
      simp only [interp_pure, pure_bind]
      rw [map_eq_bind_pure_comp]
      rfl
  | query_bind input next ih =>
      intro budget state
      simp only [interp_query_bind]
      split_ifs with hcost
      · set φ : Run D ι α → Run D ι α := fun run => (run.1, revealed input ++ run.2.1,
          recorded input ++ run.2.2.1, touch tg initial state input ++ run.2.2.2) with hφ
        have htouch : ∀ s ∈ support (presample x state),
            touch tg initial s input = touch tg initial state input := by
          intro s hs
          rcases input with (draw | (bytes | coordinate)) | (amount | honest)
          · rfl
          · simp only [touch, realized_presample tg initial x hk state s hs]
          · rfl
          · rfl
          · rfl
        have hcongr : (presample x state >>= fun s => costStep model input s >>= fun result =>
            (fun out => ((out.1.1, revealed input ++ out.1.2.1, recorded input ++ out.1.2.2.1,
              touch tg initial s input ++ out.1.2.2.2), out.2)) <$>
                interp tg initial model (next result.1) (budget - sourceCost input) result.2) =
            (presample x state >>= fun s => costStep model input s >>= fun result =>
              (fun out => (φ out.1, out.2)) <$>
                interp tg initial model (next result.1) (budget - sourceCost input) result.2) :=
          bind_congr_of_forall_mem_support _ fun s hs => by rw [htouch s hs]
        rw [hcongr]
        refine (presample_costStep model x input state _).trans ?_
        rw [bind_assoc]
        refine EvalDistEq.bind_right _ fun result => ?_
        have h := (ih result.1 (budget - sourceCost input) result.2).map (fun out => (φ out.1, out.2))
        simp only [map_bind, Functor.map_map, bind_map_left] at h ⊢
        exact h
      · simp only [pure_bind]
        rw [map_eq_bind_pure_comp]
        rfl

/-! ### Presampling only helps monotone final values -/

omit [Params] [Fintype ι] in
theorem presample_mass (x : D) (state : DebtState D R ι) :
    ∑' s, Pr{let y ← presample x state}[y = s] = 1 := by
  exact OracleComp.tsum_prEvent_eq_one _

omit [Fintype ι] in
/-- A final value that can only grow when an untargeted input is presampled at the end. -/
theorem interp_presample_le (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) (state : DebtState D R ι)
    (F : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hF : ∀ out (s : DebtState D R ι), s ∈ support (presample x out.2) → F out ≤ F (out.1, s)) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * F out ≤
      ∑' s, Pr{let y ← presample x state}[y = s] *
        ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * F out := by
  have heq : ∑' s, Pr{let y ← presample x state}[y = s] *
      ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * F out =
      ∑' out, Pr{let y ← (interp tg initial model computation budget state >>= fun out =>
        (fun s => (out.1, s)) <$> presample x out.2)}[y = out] * F out := by
    rw [← OracleComp.tsum_prEvent_bind_mul]
    exact tsum_congr fun out => congrArg (· * _) ((presample_interp tg initial model x hk computation budget state).prEvent_eq _)
  rw [heq, OracleComp.tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun out => ?_
  by_cases hout : out ∈ support (interp tg initial model computation budget state)
  · refine mul_le_mul_right ?_ _
    rw [OracleComp.tsum_prEvent_map_mul]
    calc F out = ∑' s, Pr{let y ← presample x out.2}[y = s] * F out := by
          rw [ENNReal.tsum_mul_right, presample_mass, one_mul]
      _ ≤ _ := tsum_le_tsum fun s => by
          by_cases hs : s ∈ support (presample x out.2)
          · exact mul_le_mul_right (hF out s hs) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hs, zero_mul, zero_mul]
  · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]

omit [Fintype ι] in
/-- A value of the run alone is unchanged by presampling. -/
theorem interp_presample_eq (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) (state : DebtState D R ι)
    (F : Run D ι α → ℝ≥0∞) :
    ∑' s, Pr{let y ← presample x state}[y = s] *
        ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * F out.1 =
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * F out.1 := by
  have heq : ∑' s, Pr{let y ← presample x state}[y = s] *
      ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * F out.1 =
      ∑' out, Pr{let y ← (interp tg initial model computation budget state >>= fun out =>
        (fun s => (out.1, s)) <$> presample x out.2)}[y = out] * F out.1 := by
    rw [← OracleComp.tsum_prEvent_bind_mul]
    exact tsum_congr fun out => congrArg (· * _) ((presample_interp tg initial model x hk computation budget state).prEvent_eq _)
  rw [heq, OracleComp.tsum_prEvent_bind_mul]
  refine tsum_congr fun out => ?_
  rw [OracleComp.tsum_prEvent_map_mul]
  simp only
  rw [ENNReal.tsum_mul_right, presample_mass, one_mul]

/-! ### Storing a family of inputs -/

/-- Store the answers `u` at the inputs `x`, in the order of the index. -/
noncomputable def storeAll : {n : ℕ} → (Fin n → D) → (Fin n → R) → DebtState D R ι → DebtState D R ι
  | 0, _, _, state => state
  | _ + 1, x, u, state => storeAll (Fin.tail x) (Fin.tail u) (state.store (x 0) (u 0))

omit [Params] [Fintype ι] [SampleableType R] in
theorem storeAll_succ {n : ℕ} (x : Fin (n + 1) → D) (u : Fin (n + 1) → R) (state : DebtState D R ι) :
    storeAll x u state = storeAll (Fin.tail x) (Fin.tail u) (state.store (x 0) (u 0)) := rfl

omit [Params] [Fintype ι] [SampleableType R] in
theorem storeAll_known : ∀ {n : ℕ} (x : Fin n → D) (u : Fin n → R) (state : DebtState D R ι),
    (storeAll x u state).known = state.known ∧ (storeAll x u state).guesses = state.guesses
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, x, u, state => storeAll_known (Fin.tail x) (Fin.tail u) (state.store (x 0) (u 0))

omit [Params] [Fintype ι] [SampleableType R] in
/-- An input outside the family keeps its cache entry. -/
theorem storeAll_cache_other : ∀ {n : ℕ} (x : Fin n → D) (u : Fin n → R) (state : DebtState D R ι) (y : D),
    (∀ i, x i ≠ y) → (storeAll x u state).cache y = state.cache y
  | 0, _, _, _, _, _ => rfl
  | _ + 1, x, u, state, y, h => by
      have hne : y ≠ x 0 := fun e => h 0 e.symm
      rw [storeAll_succ, storeAll_cache_other (Fin.tail x) (Fin.tail u) _ y fun i => h i.succ]
      simp only [DebtState.store, QueryCache.cacheQuery_of_ne _ _ hne]

omit [Params] [Fintype ι] [SampleableType R] in
/-- An input of an injective family holds its answer. -/
theorem storeAll_cache_self : ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → ∀ (u : Fin n → R)
    (state : DebtState D R ι) (i : Fin n), (storeAll x u state).cache (x i) = some (u i)
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, x, hx, u, state, i => by
      rw [storeAll_succ]
      cases i using Fin.cases with
      | zero =>
          rw [storeAll_cache_other (Fin.tail x) (Fin.tail u) _ (x 0) fun j e => Fin.succ_ne_zero j (hx e)]
          simp [DebtState.store]
      | succ j =>
          exact storeAll_cache_self (Fin.tail x) (fun a b e => Fin.succ_injective _ (hx e)) (Fin.tail u) _ j

omit [Params] [Fintype ι] [SampleableType R] in
/-- **The order of the stores does not matter.** -/
theorem storeAll_perm {n : ℕ} (x : Fin n → D) (hx : Function.Injective x) (u : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (state : DebtState D R ι) :
    storeAll (x ∘ σ) (u ∘ σ) state = storeAll x u state := by
  have hx' : Function.Injective (x ∘ σ) := hx.comp σ.injective
  have hcache : (storeAll (x ∘ σ) (u ∘ σ) state).cache = (storeAll x u state).cache := by
    ext y : 1
    by_cases hy : ∃ j, x (σ j) = y
    · obtain ⟨j, rfl⟩ := hy
      have h1 : (storeAll (x ∘ σ) (u ∘ σ) state).cache (x (σ j)) = some (u (σ j)) :=
        storeAll_cache_self (x ∘ σ) hx' (u ∘ σ) state j
      exact h1.trans (storeAll_cache_self x hx u state (σ j)).symm
    · push Not at hy
      have hy' : ∀ i, x i ≠ y := fun i => by
        have h := hy (σ.symm i)
        rwa [σ.apply_symm_apply] at h
      exact (storeAll_cache_other (x ∘ σ) (u ∘ σ) state y hy).trans
        (storeAll_cache_other x u state y hy').symm
  obtain ⟨hk1, hg1⟩ := storeAll_known (x ∘ σ) (u ∘ σ) state
  obtain ⟨hk2, hg2⟩ := storeAll_known x u state
  cases h1 : storeAll (x ∘ σ) (u ∘ σ) state
  cases h2 : storeAll x u state
  rw [h1, h2] at hcache
  rw [h1] at hk1 hg1
  rw [h2] at hk2 hg2
  simp only at hcache hk1 hg1 hk2 hg2
  rw [hcache, hk1, hk2, hg1, hg2]

/-! ### Presampling a family of inputs -/

variable [Fintype R]

omit [Fintype ι] in
/-- The mean against a uniform answer as a normalized finite sum. -/
theorem tsum_uniform_eq (G : R → ℝ≥0∞) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] * G v = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, G v := by
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [ENNReal.tsum_mul_left, tsum_fintype]

omit [Fintype ι] in
/-- Presampling one fresh untargeted input helps a final value monotone under fresh stores. -/
theorem interp_presample_fresh_le (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) (state : DebtState D R ι)
    (hx : state.cache x = none) (F : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hF : ∀ out (y : D) (v : R), out.2.cache y = none → F out ≤ F (out.1, out.2.store y v)) :
    ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
        (state.store x v))}[z = out] * F out := by
  refine le_trans (interp_presample_le tg initial model x hk computation budget state F fun out s hs => ?_) ?_
  · cases hc : out.2.cache x with
    | some w =>
        rw [presample_cached x out.2 w hc, support_pure, Set.mem_singleton_iff] at hs
        rw [hs]
    | none =>
        rw [presample_fresh x out.2 hc, support_map] at hs
        obtain ⟨v, _, rfl⟩ := hs
        exact hF out x v hc
  · rw [presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

omit [Fintype ι] in
/-- **Presampling an injective family of fresh untargeted inputs** helps a final value monotone
under fresh stores. -/
theorem interp_presampleAll_le {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ)
    (F : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hF : ∀ out (y : D) (v : R), out.2.cache y = none → F out ≤ F (out.1, out.2.store y v)) :
    ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      ∀ state : DebtState D R ι, (∀ i, state.cache (x i) = none) →
        ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out ≤
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
            ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x u state)}[z = out] * F out
  | 0, x, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      refine le_trans (interp_presample_fresh_le tg initial model (x 0) (hk 0) computation budget state
        (hfresh 0) F hF) ?_
      have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model computation budget (state.store (x 0) v)}[z = out] * F out ≤
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R, ∑' out, Pr{let z ← (interp tg initial model
            computation budget (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out := fun v =>
        interp_presampleAll_le computation budget F hF (Fin.tail x) hxt (fun i => hk i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
              (state.store (x 0) v))}[z = out] * F out
          ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out) := by
            gcongr with v
            exact hrest v
        _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll x (Fin.cons v w) state))}[z = out] * F out := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            congr 1
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl

omit [Fintype ι] in
/-- **A query of one input of a fresh family.** The uniform answer at input `c` followed by the
run is at most the run after storing uniform answers at the whole family, for a final value monotone
under fresh stores. -/
theorem interp_presample_new {α : Type} {n : ℕ} (x : Fin n → D) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) (hfresh : ∀ i, state.cache (x i) = none)
    (F : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hF : ∀ out (y : D) (v : R), out.2.cache y = none → F out ≤ F (out.1, out.2.store y v)) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] *
        ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * F out ≤
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
        ∑' out, Pr{let z ← interp tg initial model (next (u c)) budget (storeAll x u state)}[z = out] * F out := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → D := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * F out ≤
      ((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R, ∑' out, Pr{let z ← (interp tg initial model
        (next v) budget (storeAll x' (Fin.cons v w) state))}[z = out] * F out := by
    intro v
    rw [← hx'0]
    exact interp_presampleAll_le tg initial model (next v) budget F hF (Fin.tail x') hxt (fun i => hk _) _
      fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (state.store (x c) v))}[z = out] * F out
      ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
          ∑' out, Pr{let z ← interp tg initial model (next v) budget (storeAll x' (Fin.cons v w) state)}[z = out] * F out) := by
        gcongr with v
        exact hrest v
    _ = ((Fintype.card R : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → R,
          ∑' out, Pr{let z ← interp tg initial model (next (u' 0)) budget (storeAll x' u' state)}[z = out] * F out := by
        rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
          (Or.inl (ENNReal.natCast_ne_top _))]
        congr 1
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl
    _ = _ := by
        congr 1
        refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl R)) _ _ fun u' => ?_
        have hu : (σ.arrowCongr (Equiv.refl R)) u' ∘ σ = u' := by
          funext i
          simp [Equiv.arrowCongr_apply, hσ, Equiv.swap_apply_self]
        conv_lhs => rw [← hu]
        rw [storeAll_perm x hx _ σ state]
        congr 3

omit [Fintype ι] in
/-- Presampling one fresh untargeted input keeps a value of the run alone. -/
theorem interp_presample_fresh_eq (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) (state : DebtState D R ι)
    (hx : state.cache x = none) (F : Run D ι α → ℝ≥0∞) :
    ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out.1 =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
        (state.store x v))}[z = out] * F out.1 := by
  rw [← interp_presample_eq tg initial model x hk computation budget state F,
    presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

omit [Fintype ι] in
/-- **Presampling an injective family of fresh untargeted inputs** keeps a value of the run alone. -/
theorem interp_presampleAll_eq {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ)
    (F : Run D ι α → ℝ≥0∞) :
    ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      ∀ state : DebtState D R ι, (∀ i, state.cache (x i) = none) →
        ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out.1 =
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
            ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x u state)}[z = out] * F out.1
  | 0, x, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      rw [interp_presample_fresh_eq tg initial model (x 0) (hk 0) computation budget state (hfresh 0) F]
      have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model computation budget (state.store (x 0) v)}[z = out] * F out.1 =
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R, ∑' out, Pr{let z ← (interp tg initial model
            computation budget (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out.1 := fun v =>
        interp_presampleAll_eq computation budget F (Fin.tail x) hxt (fun i => hk i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
              (state.store (x 0) v))}[z = out] * F out.1
          = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out.1) :=
            congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
        _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll x (Fin.cons v w) state))}[z = out] * F out.1 := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            congr 1
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl

omit [Fintype ι] in
/-- **A query of one input of a fresh family**, for a value of the run alone: the uniform answer at
input `c` followed by the run has the same mean as the run after storing uniform answers at the
whole family. -/
theorem interp_presample_new_eq {α : Type} {n : ℕ} (x : Fin n → D) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) (hfresh : ∀ i, state.cache (x i) = none)
    (F : Run D ι α → ℝ≥0∞) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] *
        ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * F out.1 =
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
        ∑' out, Pr{let z ← interp tg initial model (next (u c)) budget (storeAll x u state)}[z = out] * F out.1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → D := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * F out.1 =
      ((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R, ∑' out, Pr{let z ← (interp tg initial model
        (next v) budget (storeAll x' (Fin.cons v w) state))}[z = out] * F out.1 := by
    intro v
    rw [← hx'0]
    exact interp_presampleAll_eq tg initial model (next v) budget F (Fin.tail x') hxt (fun i => hk _) _
      fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (state.store (x c) v))}[z = out] * F out.1
      = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
          ∑' out, Pr{let z ← interp tg initial model (next v) budget (storeAll x' (Fin.cons v w) state)}[z = out] * F out.1) :=
        congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
    _ = ((Fintype.card R : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → R,
          ∑' out, Pr{let z ← interp tg initial model (next (u' 0)) budget (storeAll x' u' state)}[z = out] * F out.1 := by
        rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
          (Or.inl (ENNReal.natCast_ne_top _))]
        congr 1
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl
    _ = _ := by
        congr 1
        refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl R)) _ _ fun u' => ?_
        have hu : (σ.arrowCongr (Equiv.refl R)) u' ∘ σ = u' := by
          funext i
          simp [Equiv.arrowCongr_apply, hσ, Equiv.swap_apply_self]
        conv_lhs => rw [← hu]
        rw [storeAll_perm x hx _ σ state]
        congr 3

end FORS.Security.HiddenDebt
end

end

-- FORS/ScanSigner/LazySigner.lean
section

@[expose] public section

/-! The signer inside the interpreted lazy comparison. Lifted private randomness is drawn as is;
lifted hash computations that avoid a set of inputs leave the cache unchanged there. These are
the ingredients of the fair-share bound for the grinding signer. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)
variable {H : Type} [HonestInputs H D]

omit [Fintype ι] in
/-- A private draw is drawn directly and changes nothing else. -/
theorem interp_draw {β : Type} (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp (SourceCostSpec D R ι H) β) (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model (liftM ((SourceCostSpec D R ι H).query (.inl (.inl draw))) >>= next) budget state =
      (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1))) >>= fun value =>
        interp tg initial model (next value) budget state := by
  rw [interp_query_bind]
  split_ifs with h
  · change ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))) >>=
        (fun result => (fun out : Run D ι β × DebtState D R ι => ((out.1.1, [] ++ out.1.2.1, [] ++ out.1.2.2.1,
          [] ++ out.1.2.2.2), out.2)) <$> interp tg initial model (next result.1) (budget - 0) result.2) = _
    rw [bind_map_left]
    refine bind_congr fun value => ?_
    simp only [List.nil_append, Nat.sub_zero]
    rw [show (fun out : Run D ι β × DebtState D R ι =>
        ((out.1.1, out.1.2.1, out.1.2.2.1, out.1.2.2.2), out.2)) = id from rfl, id_map]
  · exact absurd (Nat.zero_le budget) h

omit [Fintype ι] in
/-- Lifted private randomness is drawn directly and changes nothing else. -/
theorem interp_liftProb_bind {α β : Type} (sample : ProbComp α)
    (next : α → OracleComp (SourceCostSpec D R ι) β) (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model ((liftM sample : OracleComp (SourceCostSpec D R ι) α) >>= next) budget state =
      sample >>= fun value => interp tg initial model (next value) budget state := by
  induction sample using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, pure_bind]
  | query_bind query rest ih =>
      rw [liftM_bind, bind_assoc]
      exact (interp_draw tg initial model query _ budget state).trans
        (by rw [bind_assoc]; exact bind_congr fun value => ih value)

/-! ### Computations that avoid a set of outside inputs -/

/-- No ordinary query of the computation lies in `avoid`. -/
def Avoids (avoid : D → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next => (∀ bytes, input = .inl (.inr (.inl bytes)) → ¬avoid bytes) ∧ ∀ value, next value)
    computation

omit [Fintype ι] [SampleableType R] in
theorem avoids_pure (avoid : D → Prop) {α : Type} (value : α) :
    Avoids avoid (pure value : OracleComp (SourceCostSpec D R ι) α) := trivial

omit [Fintype ι] [SampleableType R] in
theorem avoids_query_bind (avoid : D → Prop) {α : Type} (input : (SourceCostSpec D R ι).Domain)
    (next : (SourceCostSpec D R ι).Range input → OracleComp (SourceCostSpec D R ι) α) :
    Avoids avoid (liftM ((SourceCostSpec D R ι).query input) >>= next) ↔
      (∀ bytes, input = .inl (.inr (.inl bytes)) → ¬avoid bytes) ∧ ∀ value, Avoids avoid (next value) :=
  Iff.rfl

omit [Fintype ι] [SampleableType R] in
theorem avoids_bind (avoid : D → Prop) {α β : Type} {first : OracleComp (SourceCostSpec D R ι) α}
    {next : α → OracleComp (SourceCostSpec D R ι) β} (hfirst : Avoids avoid first)
    (hnext : ∀ value, Avoids avoid (next value)) : Avoids avoid (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc, avoids_query_bind]
      obtain ⟨hin, hrest⟩ := (avoids_query_bind avoid input rest).1 hfirst
      exact ⟨hin, fun value => ih value (hrest value)⟩

omit [Fintype ι] [SampleableType R] in
theorem avoids_tick (avoid : D → Prop) (amount : ℕ) :
    Avoids avoid (tick (H := Empty) (D := D) (R := R) (ι := ι) amount) := by
  unfold tick
  rw [← bind_pure (liftM ((SourceCostSpec D R ι).query (.inr (.inl amount))))]
  exact (avoids_query_bind avoid _ _).2 ⟨fun bytes h => (by cases h), fun _ => trivial⟩

omit [Fintype ι] [SampleableType R] in
theorem avoids_reveal (avoid : D → Prop) (coordinate : ι) :
    Avoids avoid (reveal (H := Empty) (D := D) (R := R) coordinate) := by
  unfold reveal
  rw [← bind_pure (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inr coordinate)))))]
  exact (avoids_query_bind avoid _ _).2 ⟨fun bytes h => (by cases h), fun _ => trivial⟩

omit [Fintype ι] [SampleableType R] in
theorem avoids_liftProb (avoid : D → Prop) {α : Type} (sample : ProbComp α) :
    Avoids avoid (liftM sample : OracleComp (SourceCostSpec D R ι) α) := by
  induction sample using OracleComp.inductionOn with
  | pure value => exact avoids_pure avoid value
  | query_bind query rest ih =>
      rw [liftM_bind]
      exact (avoids_query_bind avoid (.inl (.inl query)) _).2 ⟨fun bytes h => (by cases h), ih⟩

omit [Fintype ι] [SampleableType R] in
/-- A hash computation lifted into the cost interface avoids every input it never queries. -/
theorem avoids_liftHash (avoid : D → Prop) {α : Type} (computation : OracleComp (D →ₒ R) α)
    (h : computation.IsQueryBoundP avoid 0) :
    Avoids avoid (liftM computation : OracleComp (SourceCostSpec D R ι) α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact avoids_pure avoid value
  | query_bind query rest ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [liftM_bind]
      refine (avoids_query_bind avoid (.inl (.inr (.inl query))) _).2 ⟨?_, fun value => ih value ?_⟩
      · intro bytes hb
        cases hb
        rcases h.1 with hnot | hpos
        · exact hnot
        · exact absurd hpos (lt_irrefl 0)
      · have := h.2 value
        split_ifs at this with hq
        · rcases h.1 with hnot | hpos
          · exact absurd hq hnot
          · exact absurd hpos (lt_irrefl 0)
        · exact this

omit [Fintype ι] in
/-- Avoided inputs keep their cache entries through the interpreter. -/
theorem interp_avoids_cache (avoid : D → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α)
    (h : Avoids avoid computation) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      ∀ x, avoid x → out.2.cache x = state.cache x := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout x _
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
  | query_bind input next ih =>
      intro budget state out hout x hx
      obtain ⟨hin, hnext⟩ := (avoids_query_bind avoid input next).1 h
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        rw [ih result.1 (hnext result.1) _ result.2 inner hinner x hx]
        -- one step keeps the avoided entry
        rcases input with (draw | (bytes | coordinate)) | (amount | honest)
        · change result ∈ support ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hresult
          rw [support_map] at hresult
          obtain ⟨v, _, rfl⟩ := hresult
          rfl
        · have hne : x ≠ bytes := fun heq => hin bytes rfl (heq ▸ hx)
          rw [costStep_ordinary] at hresult
          unfold ordinaryStep at hresult
          have hread : ∀ (s' : DebtState D R ι) (r : R × DebtState D R ι), r ∈ support (readOutside bytes s') →
              r.2.cache x = s'.cache x := by
            intro s' r hr
            rcases readOutside_support bytes s' r hr with h' | ⟨_, h'⟩
            · rw [h']
            · rw [h']
              exact store_cache_ne s' bytes x hne r.1
          split at hresult
          · exact hread _ result hresult
          · split at hresult
            · exact hread (state.record _) result hresult
            · split at hresult
              · rw [support_map] at hresult
                obtain ⟨r, hr, rfl⟩ := hresult
                rw [sampleCoordinate_expose _ state r hr]
                rfl
              · exact hread _ result hresult
        · change result ∈ support (sampleCoordinate coordinate state) at hresult
          rw [sampleCoordinate_expose _ state result hresult]
          rfl
        · change result ∈ support (pure ((), state) : ProbComp _) at hresult
          rw [support_pure, Set.mem_singleton_iff] at hresult
          rw [hresult]
        · exact Empty.elim honest
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]

/-! ### Reading untargeted inputs -/

omit [Fintype ι] in
/-- One ordinary query in the interpreter. -/
theorem interp_ordinary {β : Type} (x : D) (next : R → OracleComp (SourceCostSpec D R ι H) β)
    (budget : ℕ) (state : DebtState D R ι) :
    interp tg initial model (liftM ((SourceCostSpec D R ι H).query (.inl (.inr (.inl x)))) >>= next) budget state =
      if 1 ≤ budget then ordinaryStep model x state.known state >>= fun result =>
        (fun out => ((out.1.1, out.1.2.1, Sum.inl x :: out.1.2.2.1,
          touch (H := H) tg initial state (.inl (.inr (.inl x))) ++ out.1.2.2.2), out.2)) <$>
            interp tg initial model (next result.1) (budget - 1) result.2
      else pure ((none, [], [], []), state) := by
  rw [interp_query_bind, costStep_ordinary]
  rfl

omit [Fintype ι] [SampleableType R] in
theorem avoids_mono {avoid avoid' : D → Prop} (hsub : ∀ x, avoid' x → avoid x) {α : Type}
    {computation : OracleComp (SourceCostSpec D R ι) α} (h : Avoids avoid computation) :
    Avoids avoid' computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind input next ih =>
      obtain ⟨hin, hnext⟩ := (avoids_query_bind avoid input next).1 h
      exact (avoids_query_bind avoid' input next).2
        ⟨fun bytes hb hav => hin bytes hb (hsub bytes hav), fun value => ih value (hnext value)⟩

omit [Fintype ι] [SampleableType R] in
theorem avoids_sequenceFin (avoid : D → Prop) {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp (SourceCostSpec D R ι) α),
      (∀ i, Avoids avoid (computation i)) → Avoids avoid (Concrete.sequenceFin computation)
  | 0, _, _ => avoids_pure avoid _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact avoids_bind avoid (h 0) fun _ =>
        avoids_bind avoid (avoids_sequenceFin avoid (fun i : Fin n => computation i.succ) fun i => h i.succ)
          fun _ => avoids_pure avoid _

omit [Fintype ι] in
/-- Interpreted results are possible results of the computation. -/
theorem interp_result_mem {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      ∀ value, out.1.1 = some value → value ∈ support computation := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout v hv
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout] at hv
      cases hv
      exact (mem_support_pure_iff _ _).2 rfl
  | query_bind input next ih =>
      intro budget state out hout v hv
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, _, inner, hinner, rfl⟩ := hout
        have := ih result.1 _ result.2 inner hinner v hv
        rw [support_bind]
        exact Set.mem_iUnion₂.2 ⟨result.1, by simp, this⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hv
        cases hv

end FORS.Security.HiddenDebt
end

end

-- FORS/ScanSigner/FairShare.lean
section

@[expose] public section

/-! The grinding signer's view of message-digest blocks, and its fair share. A pair is a message
with a randomizer, and its blocks are the inputs of the `digestCalls` digest calls (`pblk`). A trial
reads only the block that carries the index (`blk`, the `firstCall` block) and tests landing on it;
the rest of the pair follows in the final assembly, and only if it landed. The encoding search and
the reveals never query a message-digest input, so after those calls the selected pair's blocks are
what the signature discloses (`all_read_bound`, `finish_boundAll`). A cached landed pair of the
signed message is selected with probability at most `1 / (n + R)` when the message has `n` cached
landed pairs: every trial picks each of them with probability `2^-128` and a fresh landed pair with
probability at least `R · 2^-128`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsSigner

variable [Params]

open Concrete HiddenCost HiddenDebt GraphView

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- A message-digest input, for any public parameter, root, message, randomizer and call. -/
def IsMsgInput (input : HashInput) : Prop :=
  ∃ parameter root message randomness call, input = messageDigestInput parameter root message randomness call

/-- No query of a hash computation is a message-digest input. -/
def NoMsg {α : Type} (computation : OracleComp HashSpec α) : Prop :=
  computation.IsQueryBoundP IsMsgInput 0

theorem NoMsg.pure' {α : Type} (value : α) : NoMsg (pure value : OracleComp HashSpec α) := trivial

theorem NoMsg.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : NoMsg oa) (hnext : ∀ value, NoMsg (next value)) : NoMsg (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [NoMsg] using this

theorem NoMsg.query {input : HashInput} (h : ¬IsMsgInput input) :
    NoMsg (oracleHash input : OracleComp HashSpec HashOutput) := by
  simp only [NoMsg, oracleHash, HasQuery.query]
  rw [isQueryBoundP_query_iff]
  exact fun hm => absurd hm h

theorem not_msg_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hpayload : payload.length ≠ 36) : ¬IsMsgInput (tweakableHashInput parameter domain payload) := by
  rintro ⟨parameter', root, message, randomness, call, heq⟩
  exact messageDigestInput_ne_tweakableHashInput parameter' parameter root message randomness call domain
    hpayload heq.symm

theorem NoMsg.tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hpayload : payload.length ≠ 36) :
    NoMsg (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  exact NoMsg.bind (NoMsg.query (not_msg_tweakable parameter domain payload hpayload)) fun _ => NoMsg.pure' _

theorem NoMsg.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : message.length = 16) (counter : Counter) :
    NoMsg (Concrete.encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  exact NoMsg.bind (NoMsg.tweakableHash _ _ _ (by simp [hmessage, bytesBE_length])) fun _ => NoMsg.pure' _

theorem NoMsg.search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : message.length = 16) : ∀ attempts start,
    NoMsg (ReferenceChoice.search parameter lay tree leaf message attempts start)
  | 0, _ => NoMsg.pure' _
  | attempts + 1, start => by
      rw [ReferenceChoice.search]
      refine NoMsg.bind (NoMsg.encode _ _ _ _ _ hmessage _) fun found => ?_
      cases found with
      | none => exact NoMsg.search parameter lay tree leaf message hmessage attempts (start + 1)
      | some _ => exact NoMsg.pure' _

end FORS.Security.ForsSigner

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Fintype ι] [SampleableType R] in
/-- One ordinary read avoids every input but its own. -/
theorem avoids_read (avoid : D → Prop) (y : D) (h : ¬avoid y) :
    Avoids avoid (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl y)))) :
      OracleComp (SourceCostSpec D R ι) R) := by
  rw [← bind_pure (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl y)))) :
    OracleComp (SourceCostSpec D R ι) R)]
  exact (avoids_query_bind avoid _ _).2 ⟨fun _ hb => by cases hb; exact h, fun _ => avoids_pure _ _⟩

/-- A family whose head is known splits off that head. -/
theorem allSome_cons {n : Nat} {α : Type} (values : Fin (n + 1) → Option α) {head : α}
    (h0 : values 0 = some head) :
    Completeness.allSome (α := fun _ => α) values =
      (Completeness.allSome (α := fun _ => α) fun index : Fin n => values index.succ).map
        fun tail => Fin.cases head tail := by
  unfold Completeness.allSome
  by_cases hall : ∀ index : Fin n, (values index.succ).isSome
  · rw [dite_eq_left hall, dite_eq_left (fun index => Fin.cases (by rw [h0]; rfl) hall index),
      Option.map_some]
    refine congrArg some (funext fun index => ?_)
    induction index using Fin.cases with
    | zero => simp [h0]
    | succ index => rfl
  · rw [dite_eq_right hall, dite_eq_right fun h => hall fun index => h index.succ, Option.map_none]

omit [Fintype ι] in
/-- The value of an option read through a map. -/
theorem elim_map {α β : Type} (values : Option α) (step : α → β) (g : β → ℝ≥0∞) :
    ((values.map step).elim 0 g : ℝ≥0∞) = values.elim 0 fun value => g (step value) := by
  cases values <;> rfl

omit [Fintype ι] in
/-- **A family of cached entries, read in order and kept.** The reads leave the entries untouched,
so a final value that only reads them is its value at their cached answers. -/
theorem all_read_bound {β : Type} : ∀ {n : Nat} (x : Fin n → D), Function.Injective x →
    (∀ index, model.parse (x index) = none) → ∀ (state : DebtState D R ι) (u : Fin n → R),
    (∀ index, state.cache (x index) = some (u index)) →
    ∀ rest : (Fin n → R) → OracleComp (SourceCostSpec D R ι) β,
    (∀ values, Avoids (fun y => ∃ index, y = x index) (rest values)) →
    ∀ (g : (Fin n → R) → ℝ≥0∞) (budget : Nat),
    ∑' out, Pr{let z ← (interp tg initial model (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) budget state)}[z = out] *
        (if out.1.1.isSome then (Completeness.allSome (α := fun _ => R) fun index =>
          out.2.cache (x index)).elim 0 g else 0) ≤ g u
  | 0, x, _, _, state, u, _, rest, _, g, budget => by
      have hvalue : ∀ values : Fin 0 → Option R,
          ((Completeness.allSome (α := fun _ => R) values).elim 0 g : ℝ≥0∞) = g u := by
        intro values
        rw [Completeness.allSome, dite_eq_left fun index => index.elim0]
        exact congrArg g (funext fun index => index.elim0)
      rw [Concrete.sequenceFin, pure_bind]
      calc _ ≤ ∑' out, Pr{let z ← interp tg initial model (rest Fin.elim0) budget state}[z = out] * g u := by
            refine tsum_le_tsum fun out => mul_le_mul_right ?_ _
            split_ifs
            · rw [hvalue]
            · exact bot_le
        _ ≤ g u := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  | n + 1, x, hx, hp, state, u, hc, rest, havoid, g, budget => by
      set tail : (Fin n → R) → OracleComp (SourceCostSpec D R ι) β := fun values =>
        rest (Fin.cases (u 0) values) with htail
      set reads : OracleComp (SourceCostSpec D R ι) (Fin n → R) := Concrete.sequenceFin fun index =>
        (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index.succ))))) :
          OracleComp (SourceCostSpec D R ι) R) with hreads
      have hsucc : ∀ index : Fin n, ¬x index.succ = x 0 := fun index heq =>
        Fin.succ_ne_zero index (hx heq)
      have havoid0 : Avoids (fun y => y = x 0) (reads >>= tail) :=
        avoids_bind _ (avoids_sequenceFin _ _ fun index => avoids_read _ _ (hsucc index))
          fun values => avoids_mono (fun y hy => ⟨0, hy⟩) (havoid _)
      have hstep : (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) =
          liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            reads >>= fun values => rest (Fin.cases head values) := by
        rw [hreads, Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, interp_ordinary]
      split_ifs with hbudget
      · rw [ordinaryStep, hp 0]
        simp only
        rw [readOutside_cached (x 0) state (u 0) (hc 0), pure_bind, OracleComp.tsum_prEvent_map_mul]
        simp only
        have hcons : (Fin.cases (u 0) fun index : Fin n => u index.succ : Fin (n + 1) → R) = u := by
          funext index
          induction index using Fin.cases with
          | zero => rfl
          | succ index => rfl
        have hsub : ∀ values : Fin n → R,
            Avoids (fun y => ∃ index : Fin n, y = x index.succ) (tail values) := by
          intro values
          simp only [htail]
          refine avoids_mono (fun y hy => ?_) (havoid (Fin.cases (u 0) values))
          obtain ⟨index, hy⟩ := hy
          exact ⟨index.succ, hy⟩
        refine le_trans (tsum_le_tsum fun out => ?_) (le_of_le_of_eq
          (all_read_bound (fun index : Fin n => x index.succ)
            (fun a b heq => Fin.succ_injective n (hx heq)) (fun index => hp index.succ) state
            (fun index => u index.succ) (fun index => hc index.succ) tail hsub
            (fun values => g (Fin.cases (u 0) values)) (budget - 1)) (congrArg g hcons))
        by_cases hout : out ∈ support (interp tg initial model (reads >>= tail) (budget - 1) state)
        · have h0 := interp_avoids_cache tg initial model _ _ havoid0 (budget - 1) state out hout
            (x 0) rfl
          refine mul_le_mul_right ?_ _
          split_ifs
          · rw [allSome_cons _ (by rw [h0]; exact hc 0), elim_map]
          · exact le_rfl
        · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
      · rw [OracleComp.tsum_prEvent_pure_mul]
        simp

end FORS.Security.HiddenDebt

namespace FORS.Security.GraphView

variable [Params]

open FORS.Base
open Concrete Completeness Prefix HiddenGraph HiddenCost HiddenDebt ForsSigner

attribute [local instance] Classical.propDecidable

/-- The final assembly after its digest call. -/
noncomputable def finishRest (parameter : PublicParameter) (data : PublicData) (_message : Message)
    (randomness : Randomness) (digest : MessageDigest) : OracleComp CostSpec (Option Signature) := do
  HiddenCost.tick (forsTrees * treeOpenCost + forsRecoverCost)
  let index := digestIndex digest
  let some found ← sequenceDep (α := fun _ => Counter × Encoding) (layerCostSearch parameter data index)
    | return none
  let values ← sequenceFin fun lay : Layer => sequenceFin fun chain => HiddenCost.reveal
    (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))
  let opening ← sequenceFin fun κ => treeCostSource data index κ (digestLeaves digest κ)
  return some ⟨randomness, opening, layerSignatures data index found values⟩

/-- Lifting a hash computation into the cost interface commutes with running a family in order. -/
theorem liftM_sequenceFin {α : Type} : ∀ {n : Nat} (computation : Fin n → OracleComp HashSpec α),
    (liftM (sequenceFin computation) : OracleComp CostSpec (Fin n → α)) =
      sequenceFin fun index => (liftM (computation index) : OracleComp CostSpec α)
  | 0, _ => by rw [sequenceFin, sequenceFin, liftM_pure]
  | _ + 1, computation => by
      rw [sequenceFin, sequenceFin]
      simp only [liftM_bind, liftM_pure, liftM_sequenceFin fun index => computation index.succ]

theorem finishCostSource_eq (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) :
    finishCostSource parameter data message randomness =
      sequenceFin (fun call => (liftM (CostSpec.query (.inl (.inr (.inl
        (Security.digestInput parameter data.root message randomness call))))) :
          OracleComp CostSpec HashOutput)) >>=
        fun outputs => finishRest parameter data message randomness (truncateMessageDigest outputs) := by
  unfold finishCostSource finishRest messageDigest messageDigestCall
  simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind, liftM_sequenceFin]
  rfl

theorem msgInput_digestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    IsMsgInput (Security.digestInput parameter root message randomness call) :=
  ⟨parameter, root, message, randomness, call, rfl⟩

/-- A FORS opening reveals its secret and its leaf value, and reads the public path. -/
theorem avoids_treeCostSource (avoid : HashInput → Prop) (data : PublicData) (index : Index)
    (κ : FTree) (leaf : FLeaf) : Avoids avoid (treeCostSource data index κ leaf) := by
  unfold treeCostSource
  exact avoids_bind _ (avoids_sequenceFin _ _ fun _ => avoids_reveal _ _) fun _ => avoids_pure _ _

theorem avoids_sequenceDep (avoid : HashInput → Prop) : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))},
    (∀ i, Avoids avoid (computation i)) → Avoids avoid (sequenceDep computation)
  | 0, _, _, _ => avoids_pure _ _
  | _ + 1, α, computation, h => by
      unfold sequenceDep
      refine avoids_bind _ (h (Fin.last _)) fun head => ?_
      rcases head with _ | head
      · exact avoids_pure _ _
      · refine avoids_bind _ (avoids_sequenceDep avoid (α := fun i => α i.castSucc) fun i => h i.castSucc)
          fun tail => ?_
        rcases tail with _ | tail <;> exact avoids_pure _ _

theorem avoids_layerCostSearch (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : Avoids IsMsgInput (layerCostSearch parameter data index lay) := by
  unfold layerCostSearch layerSearch
  have hmessage : (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)).length = 16 := by
    unfold PublicData.keyMessage
    split <;> exact bytesLE_length 16 _
  refine avoids_bind _ (avoids_liftHash _ _ (NoMsg.search _ _ _ _ _ hmessage _ _)) fun found => ?_
  rcases found with _ | pair
  · exact avoids_pure _ _
  · exact avoids_bind _ (avoids_tick _ _) fun _ => avoids_pure _ _

/-- The rest of the final assembly never queries a message-digest input. -/
theorem avoids_finishRest (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) (digest : MessageDigest) :
    Avoids IsMsgInput (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine avoids_bind _ (avoids_tick _ _) fun _ => ?_
  refine avoids_bind _ (avoids_sequenceDep _ fun lay => avoids_layerCostSearch _ _ _ lay) fun found => ?_
  rcases found with _ | found
  · exact avoids_pure _ _
  · refine avoids_bind _ (avoids_sequenceFin _ _ fun _ => avoids_sequenceFin _ _ fun _ => avoids_reveal _ _)
      fun _ => ?_
    refine avoids_bind _ (avoids_sequenceFin _ _ fun _ => avoids_treeCostSource _ _ _ _ _) fun _ => ?_
    exact avoids_pure _ _

theorem post_bind {ι : Type _} {spec : OracleSpec ι} {α β : Type} (P : β → Prop) (first : OracleComp spec α)
    {next : α → OracleComp spec β} (h : ∀ a, ∀ v ∈ support (next a), P v) :
    ∀ v ∈ support (first >>= next), P v := by
  intro v hv
  rw [support_bind] at hv
  obtain ⟨a, _, hva⟩ := Set.mem_iUnion₂.1 hv
  exact h a v hva

/-- A completed assembly signs with the trial's randomizer. -/
theorem finish_randomness (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) :
    ∀ v ∈ support (finishCostSource parameter data message randomness), ∀ sig, v = some sig →
      sig.randomness = randomness := by
  rw [finishCostSource_eq]
  refine post_bind _ _ fun a => ?_
  unfold finishRest
  refine post_bind _ _ fun _ => post_bind _ _ fun found => ?_
  rcases found with _ | found
  · intro v hv sig hsig
    rw [support_pure, Set.mem_singleton_iff] at hv
    rw [hv] at hsig
    cases hsig
  · refine post_bind _ _ fun _ => post_bind _ _ fun _ => ?_
    intro v hv sig hsig
    rw [support_pure, Set.mem_singleton_iff] at hv
    rw [hv] at hsig
    cases hsig
    rfl

/-- The digest blocks of a message with a randomizer: one input per digest call. -/
abbrev pblk (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) (call : DigestCall) : HashInput :=
  Security.digestInput parameter data.root message randomness call

/-- Distinct calls of a pair query distinct inputs. -/
theorem pblk_injective (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) : Function.Injective (pblk parameter data message randomness) := by
  intro call call' heq
  exact (Security.messageDigestInput_injective heq).2.2.2.2

/-- The blocks of a pair, once the run has cached them all. -/
noncomputable def pcache (parameter : PublicParameter) (data : PublicData) (message : Message)
    (state : DebtState HashInput HashOutput Coordinate) (randomness : Randomness) :
    Option (DigestCall → HashOutput) :=
  Completeness.allSome (α := fun _ => HashOutput) fun call =>
    state.cache (pblk parameter data message randomness call)

/-- The kept view of a digest, read from its blocks. -/
def viewOf (u : DigestCall → HashOutput) : Lifetime.KeptDigestView :=
  Lifetime.localDigestView (truncateMessageDigest u)

section FinishOne

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- **Final assembly from a cached pair.** -/
theorem finish_boundAll (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness)
    (hparse : ∀ call, model.parse (pblk parameter data message randomness call) = none)
    (state : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput)
    (hc : ∀ call, state.cache (pblk parameter data message randomness call) = some (u call))
    (g : (DigestCall → HashOutput) → ℝ≥0∞) (budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data message randomness) budget state}[x = out] *
        (if out.1.1.isSome then (pcache parameter data message out.2 randomness).elim 0 g else 0) ≤ g u := by
  simp only [pcache]
  rw [finishCostSource_eq]
  exact all_read_bound tg initial model _ (pblk_injective parameter data message randomness) hparse
    state u hc (fun outputs => finishRest parameter data message randomness (truncateMessageDigest outputs))
    (fun _ => avoids_mono (fun x hx => by
        obtain ⟨call, rfl⟩ := hx
        exact msgInput_digestInput parameter data.root message randomness call)
      (avoids_finishRest parameter data message randomness _)) g budget

end FinishOne

/-- The fresh landed view law: weighting a fresh pair by a landed view weight gives the landing
probability times the uniform average of the weight. -/
theorem fresh_view_mean (parameter : PublicParameter) (gf : Lifetime.KeptDigestView → ℝ≥0∞) :
    (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0)) =
      ForsPrice.landing * Domination.freshAvg Finset.univ gf := by
  classical
  set φ : MessageDigest → ℝ≥0∞ := fun digest =>
    if Landed parameter (digestIndex digest) then gf (Lifetime.localDigestView digest) else 0
  have hsplit : (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0)) =
      ∑' digest, Pr{let z ← (truncateMessageDigest <$>
        ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput)))}[z = digest] * φ digest := by
    rw [OracleComp.tsum_prEvent_map_mul]
    refine tsum_congr fun u => ?_
    simp only [φ, viewOf, landed_full, ite_true]
  rw [hsplit]
  have huni : ∀ digest, Pr{let z ← (truncateMessageDigest <$>
      ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput)))}[z = digest] =
      Pr{let z ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[z = digest] := by
    intro digest
    exact Security.evalDist_digestBlock_uniform.prEvent_eq _
  simp only [huni]
  have hview : ∀ digest, φ digest = ∑ view, gf view *
      (if Landed parameter (digestIndex digest) ∧ Lifetime.localDigestView digest = view then 1 else 0) := by
    intro digest
    simp only [φ]
    split_ifs with hl
    · rw [Finset.sum_eq_single (Lifetime.localDigestView digest)]
      · simp [hl]
      · intro b _ hb
        simp [hl, Ne.symm hb]
      · simp
    · simp [hl]
  simp only [hview, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hterm : ∀ view : Lifetime.KeptDigestView,
      (∑' digest, Pr{let x ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[x = digest] *
        (gf view * if Landed parameter (digestIndex digest) ∧ Lifetime.localDigestView digest = view then 1 else 0)) =
      gf view * (ForsPrice.landing * (Fintype.card Lifetime.KeptDigestView : ℝ≥0∞)⁻¹) := by
    intro view
    have hp := Lifetime.probEvent_landed_localDigest parameter (fun v => v = view)
    rw [OracleComp.prEvent_eq_tsum_ite] at hp
    rw [SampleableType.prEvent_uniformSample_eq_singleton] at hp
    calc _ = gf view * ∑' digest, (if Landed parameter (digestIndex digest) ∧
            Lifetime.localDigestView digest = view then Pr{let x ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[x = digest]
            else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun digest => ?_
          split_ifs <;> ring
      _ = _ := by rw [hp]; rfl
  simp only [hterm]
  rw [← Finset.sum_mul, Domination.freshAvg, Finset.card_univ]
  ring

section Loop

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- The block of the signed message that carries the index. A trial reads it alone; the rest of its
pair follows only in the final assembly, once it has landed. -/
abbrev blk (randomness : Randomness) : HashInput :=
  pblk parameter data message randomness firstCall

/-- Weight of a selected pair with known blocks: fresh pairs (relative to the reference state)
use `gf` (landed only), pool pairs use `gp`. -/
noncomputable def pairWeight (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (randomness : Randomness) (u : DigestCall → HashOutput) : ℝ≥0∞ :=
  if reference.cache (blk parameter data message randomness) = none then
    (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0)
  else gp randomness (viewOf u)

/-- Weight of a signing outcome: the weight of the pair it signed. -/
noncomputable def outWeight (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate) : ℝ≥0∞ :=
  match out.1.1 with
  | some (some sig) => (pcache parameter data message out.2 sig.randomness).elim 0
      (pairWeight parameter data message reference gf gp sig.randomness)
  | _ => 0

/-- Forecast weight of a cached landed pair of the reference state. -/
noncomputable def poolValue (reference : DebtState HashInput HashOutput Coordinate)
    (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞) (randomness : Randomness) : ℝ≥0∞ :=
  (pcache parameter data message reference randomness).elim 0 fun u =>
    if Landed parameter (blockIndex (u firstCall)) then gp randomness (viewOf u) else 0

/-- The state differs from the reference only by rejected trial blocks. -/
def Related (reference state : DebtState HashInput HashOutput Coordinate) : Prop :=
  ∀ ρ, state.cache (blk parameter data message ρ) = reference.cache (blk parameter data message ρ) ∨
    (reference.cache (blk parameter data message ρ) = none ∧ ∃ u,
      state.cache (blk parameter data message ρ) = some u ∧ ¬Landed parameter (blockIndex u))

/-- The state differs from the reference only by rejected trial blocks, except at one randomizer. -/
def RelatedOff (reference state : DebtState HashInput HashOutput Coordinate) (ρ : Randomness) : Prop :=
  ∀ ρ', ρ' ≠ ρ → (state.cache (blk parameter data message ρ') = reference.cache (blk parameter data message ρ') ∨
    (reference.cache (blk parameter data message ρ') = none ∧ ∃ u,
      state.cache (blk parameter data message ρ') = some u ∧ ¬Landed parameter (blockIndex u)))

/-- Randomizers whose block is cached. -/
noncomputable def cachedCount (state : DebtState HashInput HashOutput Coordinate) : ℕ :=
  (Finset.univ.filter fun ρ : Randomness => state.cache (blk parameter data message ρ) ≠ none).card

/-- Randomizers whose block is cached and lands: the pool of the message. -/
noncomputable def landedCount (state : DebtState HashInput HashOutput Coordinate) : ℕ :=
  (Finset.univ.filter fun ρ : Randomness => ∃ u0, state.cache (blk parameter data message ρ) = some u0 ∧
    Landed parameter (blockIndex u0)).card

theorem blk_ne_of_ne {ρ ρ' : Randomness} (h : ρ ≠ ρ') :
    blk parameter data message ρ ≠ blk parameter data message ρ' := fun heq =>
  h (Security.messageDigestInput_injective heq).2.2.2.1

/-- The weight of a completed assembly is the weight of its own pair. -/
theorem outWeight_finish_le (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (ρ : Randomness) (budget : ℕ) (state : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) budget state)) :
    outWeight parameter data message reference gf gp out ≤
      (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
        (pairWeight parameter data message reference gf gp ρ) else 0) := by
  unfold outWeight
  rcases hres : out.1.1 with _ | (_ | sig)
  · exact le_rfl
  · exact bot_le
  · have hmem := interp_result_mem tg initial model _ budget state out hout _ hres
    have hrand := finish_randomness parameter data message ρ _ hmem sig rfl
    simp only [Option.isSome_some, ite_true]
    subst hrand
    exact le_rfl

theorem card_randomness : Fintype.card Randomness = 2 ^ 128 := HiddenDebt.card_digest

theorem landed_mass (parameter : PublicParameter) :
    ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then (1 : ℝ≥0∞) else 0) = ForsPrice.landing := by
  have h := fresh_view_mean parameter (fun _ => 1)
  rw [Domination.freshAvg_const _ Finset.univ_nonempty, mul_one] at h
  exact h

theorem unlanded_mass (parameter : PublicParameter) :
    ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then (0 : ℝ≥0∞) else 1) = 1 - ForsPrice.landing := by
  have htot : (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then (1 : ℝ≥0∞) else 0)) +
    ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then (0 : ℝ≥0∞) else 1) = 1 := by
    rw [← tsum_add]
    calc _ = ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] := by
          refine tsum_congr fun u => ?_
          split_ifs <;> simp
      _ = 1 := OracleComp.tsum_prEvent_eq_one _
  rw [landed_mass parameter] at htot
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact htot)

/-! ### Fresh pairs completed by a signing call -/

/-- Weight of the reference-fresh landed pairs that a non-aborted signing call cached. -/
noncomputable def freshNewWeight (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate) : ℝ≥0∞ :=
  if out.1.1.isSome then ∑ ρ : Randomness,
    (if reference.cache (blk parameter data message ρ) = none then
      (pcache parameter data message out.2 ρ).elim 0 fun u =>
        if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0
    else 0)
  else 0

/-- A final assembly keeps every message-digest entry but the blocks of its own pair. -/
theorem finish_keeps_msg (ρ : Randomness) (b : ℕ) (s' : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')) :
    ∀ x, IsMsgInput x → (∀ call, x ≠ pblk parameter data message ρ call) →
      out.2.cache x = s'.cache x := by
  intro x hmsg hne
  refine interp_avoids_cache tg initial model
    (fun x => IsMsgInput x ∧ ∀ call, x ≠ pblk parameter data message ρ call) _ ?_ b s' out hout x
    ⟨hmsg, hne⟩
  rw [finishCostSource_eq]
  exact avoids_bind _ (avoids_sequenceFin _ _ fun call => avoids_read _ _ fun h => h.2 call rfl)
    fun _ => avoids_mono (fun _ hx => hx.1) (avoids_finishRest parameter data message ρ _)

end Loop

end FORS.Security.GraphView
end

end

-- FORS/Classification/Accepted.lean
section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Accepted-signature classification, walking down the layers. At each layer the verifier's fold
equals the honest root of the layer's tree on the forgery's path (the public root at the top):
either the tree classification gives a hit, or the WOTS+C classification of the layer's key gives
an exception, or the key's message is the canonical one, which makes the fold of the layer below
the honest root of its tree. At the bottom the canonical message is the FORS key. Every
exception other than a tree hit is at a key on the path of a landed index. -/

open OracleComp OracleSpec

namespace FORS.Security.SignatureWitness
open Concrete PrunedGraph

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

variable [Params]

/-- The three WOTS exceptions at the key of layer `lay` of the forgery's path. -/
def WotsException (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  let inputs := trace f pk message signature
  ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f pk.parameter seed leaf lay) inputs ∨
  Wots.LeafOutputMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) inputs ∨
  Wots.ChainException f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (chosenWord f pk.parameter seed leaf lay)
    (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) inputs

/-- A canonical WOTS and tree opening at every layer of a landed index whose FORS openings recover
roots with the canonical FORS key, `T_k` of the canonical roots. -/
def RecoveredOpening (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (referenceCounter : Layer → Counter) : Prop :=
  let leaf := index f pk message signature
  Landed pk.parameter leaf ∧
    (∀ lay, CanonicalLayer f pk seed leaf signature lay (referenceCounter lay)
      (chosenWord f pk.parameter seed leaf lay)) ∧
    evalWithAnswerFn f (forsPublicKey pk.parameter leaf (verificationFors f pk message signature)
        : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (forsPublicKey pk.parameter leaf (canonicalFors f pk.parameter seed leaf)
        : OracleComp HashSpec Digest)

/-- At a crossing above the top layer's kept subtree, the forged path enters at the boundary node. -/
theorem crossing_boundary (parameter : PublicParameter) (leaf reference : LeafIndex)
    (hreference : Kept parameter topLayer reference) (level : Nat) (hlower : keptHeight topLayer ≤ level)
    (hparent : leaf.val / 2 ^ (level + 1) = reference.val / 2 ^ (level + 1))
    (hbit : leaf.val.testBit level ≠ reference.val.testBit level) :
    leaf.val / 2 ^ level = boundaryIndex parameter level := by
  have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
  have hspine : reference.val / 2 ^ level = spineIndex parameter level := by
    have hsum : keptHeight topLayer + (level - keptHeight topLayer) = level := Nat.add_sub_of_le hlower
    rw [← hsum, Completeness.kept_div parameter topLayer reference hreference, hpos]
    simp only [spineIndex, Nat.add_sub_cancel_left]
  unfold boundaryIndex
  rw [← hspine]
  have hl : (leaf.val / 2 ^ level) / 2 = (reference.val / 2 ^ level) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact hparent
  have hbl : (leaf.val / 2 ^ level) % 2 ≠ (reference.val / 2 ^ level) % 2 := by
    intro heq
    apply hbit
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, heq]
  apply Nat.eq_of_testBit_eq
  intro bit
  show (leaf.val / 2 ^ level).testBit bit = ((reference.val / 2 ^ level) ^^^ 1).testBit bit
  rw [Nat.testBit_xor]
  cases bit with
  | zero =>
      simp only [Nat.testBit_zero]
      have h1 := Nat.mod_two_eq_zero_or_one (leaf.val / 2 ^ level)
      have h2 := Nat.mod_two_eq_zero_or_one (reference.val / 2 ^ level)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  | succ bit =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hl]
      simp [Nat.testBit_succ]

/-- The outside-subtree witness of the top layer's root tree, with the surrogate's exact boundary
address. -/
theorem outside_witness_address (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf reference : LeafIndex) (path : Nat → Digest) (value : Digest)
    (hb : 0 < keptHeight topLayer) (hreference : Kept parameter topLayer reference)
    (houtside : ¬Kept parameter topLayer leaf) (hleaf : leaf.val < 2 ^ layerHeight topLayer)
    (hrange : reference.val < 2 ^ layerHeight topLayer)
    (hfold : evalWithAnswerFn f (treeFold parameter topLayer rootTree leaf path (layerHeight topLayer) value :
      OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest)) :
    (∃ level, level < layerHeight topLayer ∧
      MerkleMatch f parameter (fun height index => .node topLayer rootTree height index)
        leaf.val reference.val path (canonicalTreePath f parameter topLayer rootTree seed reference)
        value (Completeness.node f parameter topLayer rootTree seed 0 reference.val) level) ∨
    ∃ level, level < layerHeight topLayer ∧
      SurrogatePreimage f parameter topLayer rootTree seed leaf path value level ∧
      leaf.val / 2 ^ level = boundaryIndex parameter level := by
  have hparent : leaf.val / 2 ^ layerHeight topLayer = reference.val / 2 ^ layerHeight topLayer := by
    rw [Nat.div_eq_of_lt hleaf, Nat.div_eq_of_lt hrange]
  have hroot := canonicalTreePath_root f parameter topLayer rootTree seed reference hreference
  have hfold' : merkleValue f parameter (fun height index => .node topLayer rootTree height index)
      leaf.val path value (layerHeight topLayer) =
      merkleValue f parameter (fun height index => .node topLayer rootTree height index)
        reference.val (canonicalTreePath f parameter topLayer rootTree seed reference)
        (Completeness.node f parameter topLayer rootTree seed 0 reference.val) (layerHeight topLayer) := by
    rw [hroot, merkleValue, merkleFold_treeFold]
    exact hfold
  rcases merkleFold_classification f parameter (fun height index => .node topLayer rootTree height index)
    leaf.val reference.val path (canonicalTreePath f parameter topLayer rootTree seed reference)
    value (Completeness.node f parameter topLayer rootTree seed 0 reference.val) (layerHeight topLayer)
    hparent hfold' with hgood | ⟨level, hlevel, hparent, hbit, hcross⟩ | hmatch
  · have heq : leaf = reference := Fin.ext hgood.1
    exact False.elim (houtside (heq ▸ hreference))
  · have hlower : keptHeight topLayer ≤ level := by
      by_contra hnot
      have hle : level + 1 ≤ keptHeight topLayer := by omega
      have hquot := quotient_eq_above hle hparent
      apply houtside
      unfold Kept
      exact hquot.trans hreference
    have hpositive : 0 < level := lt_of_lt_of_le hb hlower
    refine Or.inr ⟨level, hlevel, ⟨hlower, hpositive, ?_⟩,
      crossing_boundary parameter leaf reference hreference level hlower hparent hbit⟩
    rw [← merkleValue_succ, Nat.sub_add_cancel (by omega : 1 ≤ level), hcross,
      canonicalTreePath_surrogate f parameter topLayer rootTree seed reference level hlower hlevel]
  · exact Or.inl hmatch

/-- The verifier's tree exception at the layer `j` steps above the bottom: a match against the
honest tree of a retained tree at a kept reference leaf, or at the top layer a surrogate preimage at
its boundary address. -/
def TreeHit (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (j : Nat) : Prop :=
  let leaf := index f pk message signature
  let lay := layerUp j
  TreeActive pk.parameter lay (keyTree leaf lay) ∧
  ∃ value, layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
      some value ∧
    ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) ∧
    ((∃ reference : LeafIndex, KeyActive pk.parameter lay (keyTree leaf lay) reference ∧
        ∃ level, level < layerHeight lay ∧
      MerkleMatch f pk.parameter (fun height index => .node lay (keyTree leaf lay) height index)
        (keyLeaf leaf lay).val reference.val (signaturePath signature lay)
        (canonicalTreePath f pk.parameter lay (keyTree leaf lay) seed reference)
        value (Completeness.node f pk.parameter lay (keyTree leaf lay) seed 0 reference.val) level) ∨
    (lay = topLayer ∧ ∃ level, level < layerHeight lay ∧
      SurrogatePreimage f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
        (signaturePath signature lay) value level ∧
      (keyLeaf leaf lay).val / 2 ^ level = boundaryIndex pk.parameter level))

/-- The verifier gives every layer's key a 16-byte message, a `rootPayload`. -/
theorem verificationMessage_length (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (k : Nat) : (verificationMessage f pk message signature k).length = 16 := by
  cases k <;> exact bytesLE_length 16 _

/-- The canonical opening of one layer with its chosen counter. -/
def ChosenLayer (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  ∃ counter, chosenCounter f pk.parameter seed leaf lay = some counter ∧
    CanonicalLayer f pk seed leaf signature lay counter (chosenWord f pk.parameter seed leaf lay)

/-- **One layer of the walk.** If the fold of the layer `j` steps above the bottom is the honest root
of its tree on the path of a landed index, the layer is canonical and its key's message is the
canonical one, or the layer has a tree hit or a WOTS exception. -/
theorem layer_step (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed pk.parameter (index f pk message signature)) (j : Nat) (hj : j < numLayers)
    (hfold : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) j =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest)) :
    (ChosenLayer f pk seed message signature (layerUp j) ∧
        verificationMessage f pk message signature j =
          canonicalMessage f pk.parameter seed (index f pk message signature) (layerUp j)) ∨
      TreeHit f pk seed message signature j ∨
      WotsException f pk seed message signature (layerUp j) := by
  obtain ⟨-, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers
  obtain ⟨⟨value, hvalue⟩, hrunLeaf, hrunFold⟩ := hlayers j hj
  set leaf := index f pk message signature with hleafdef
  set lay := layerUp j with hlaydef
  change layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
    some value at hvalue
  have hfold' : evalWithAnswerFn f (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay) value : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter lay (keyTree leaf lay) seed :
        OracleComp HashSpec Digest) := by
    rw [← hfold]
    change _ = layerFold f pk.parameter leaf signature lay
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)
    rw [hvalue, Option.getD_some]
    rfl
  have hrunFold' : ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) := by
    have h := hrunFold
    change ContainsRun f _ (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay)
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)) at h
    rwa [hvalue, Option.getD_some] at h
  have hkept : Kept pk.parameter lay (keyLeaf leaf lay) :=
    Completeness.kept_leafIndexAt pk.parameter leaf hland lay
  have hactive : KeyActive pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) := ⟨leaf, hland, rfl, rfl⟩
  rcases inside_subtree_treeFold_witness f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
      (signaturePath signature lay) value hkept hfold' with hopen | hmatch
  · have hcanonical : evalWithAnswerFn f (otsLeaf pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (verificationMessage f pk message signature j) (signature.layers lay).counter
        (signature.layers lay).chainValues : OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)) :=
      hvalue.trans (congrArg some (hopen.1.trans (canonical_wots_leaf f pk.parameter seed _ _ _)))
    obtain ⟨candidate, hencode⟩ : ∃ candidate, evalWithAnswerFn f
        (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (verificationMessage f pk message signature j) (signature.layers lay).counter :
          OracleComp HashSpec (Option Encoding)) = some candidate := by
      cases henc : evalWithAnswerFn f
          (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
            (verificationMessage f pk message signature j) (signature.layers lay).counter :
            OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [otsLeaf, evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure,
            reduceCtorEq] at hcanonical
      | some candidate => exact ⟨candidate, rfl⟩
    rcases ReferenceChoice.otsLeaf_classification f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (canonicalMessage f pk.parameter seed leaf lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)
        (verificationMessage f pk message signature j) (verificationMessage_length f pk message signature j)
        (signature.layers lay).counter (signature.layers lay).chainValues candidate (trace f pk message signature)
        hencode hrunLeaf hcanonical with
      ⟨counter, hselected, hmsg, hcounter, hvalues⟩ | hencoding | hleafMatch | hchain
    · refine Or.inl ⟨⟨counter, ?_, hcounter, funext hvalues, ?_⟩, hmsg⟩
      · simp only [chosenCounter, ← hleafdef, hselected, Option.map_some]
      · funext level
        have hp := hopen.2 level.val level.isLt
        simpa only [signaturePath, canonicalTreePath, dite_eq_left level.isLt] using hp
    · exact Or.inr (Or.inr (Or.inl hencoding))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hleafMatch)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hchain)))
  · exact Or.inr (Or.inl ⟨⟨leaf, hland, rfl⟩, value, hvalue, hrunFold',
      Or.inl ⟨keyLeaf leaf lay, hactive, hmatch⟩⟩)

/-- **The walk down the layers.** If the fold of the layer `j` steps above the bottom is the honest
root of its tree on the path of a landed index, then the layers up to `j` are canonical and the
recovered roots give the canonical FORS key, or some layer up to `j` has a tree hit or a WOTS
exception. -/
theorem walk_classification (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed pk.parameter (index f pk message signature)) :
    ∀ j, j < numLayers →
      walkFold f pk.parameter (index f pk message signature) signature
          (verificationFors f pk message signature) j =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
          (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) →
      ((∀ j', j' ≤ j → ChosenLayer f pk seed message signature (layerUp j')) ∧
          evalWithAnswerFn f (forsPublicKey pk.parameter (index f pk message signature)
              (verificationFors f pk message signature) : OracleComp HashSpec Digest) =
            evalWithAnswerFn f (forsPublicKey pk.parameter (index f pk message signature)
              (canonicalFors f pk.parameter seed (index f pk message signature)) : OracleComp HashSpec Digest)) ∨
        (∃ j', j' ≤ j ∧ TreeHit f pk seed message signature j') ∨
        (∃ j', j' ≤ j ∧ WotsException f pk seed message signature (layerUp j')) := by
  intro j
  induction j with
  | zero =>
      intro hj hfold
      rcases layer_step f pk seed message signature hverified hland 0 hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · left
        refine ⟨fun j' hj' => by rw [Nat.le_zero.mp hj']; exact hchosen, ?_⟩
        rw [canonicalMessage_bottom] at hmsg
        have h : rootPayload (evalWithAnswerFn f (forsPublicKey pk.parameter (index f pk message signature)
            (verificationFors f pk message signature) : OracleComp HashSpec Digest)) = _ := hmsg
        exact bytesLE_injective h
      · exact Or.inr (Or.inl ⟨0, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨0, le_rfl, hwots⟩)
  | succ j ih =>
      intro hj hfold
      rcases layer_step f pk seed message signature hverified hland (j + 1) hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · rw [canonicalMessage_succ f pk.parameter seed _ j hj] at hmsg
        have hbelow : walkFold f pk.parameter (index f pk message signature) signature
            (verificationFors f pk message signature) j =
            evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
              (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) := by
          have h : rootPayload (walkFold f pk.parameter (index f pk message signature) signature
              (verificationFors f pk message signature) j) = _ := hmsg
          exact bytesLE_injective h
        rcases ih (by omega) hbelow with ⟨hall, hfors⟩ | ⟨j', hj', htree⟩ | ⟨j', hj', hwots⟩
        · refine Or.inl ⟨fun j' hj' => ?_, hfors⟩
          rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
          · exact hall j' (by omega)
          · rw [show j' = j + 1 by omega]; exact hchosen
        · exact Or.inr (Or.inl ⟨j', by omega, htree⟩)
        · exact Or.inr (Or.inr ⟨j', by omega, hwots⟩)
      · exact Or.inr (Or.inl ⟨j + 1, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨j + 1, le_rfl, hwots⟩)

/-- **Recovered canonical FORS key, a tree hit, or a WOTS exception on the path of a landed
index.** -/
theorem accepted_recovered_classification (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      RecoveredOpening f pk seed message signature counter) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed pk.parameter (index f pk message signature) ∧
      ∃ lay, WotsException f pk seed message signature lay) := by
  obtain ⟨hpk, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers hpk
  set leaf := index f pk message signature with hleafdef
  have htop : layerUp (numLayers - 1) = topLayer := layerUp_top
  have hd : numLayers - 1 < numLayers := Nat.sub_lt numLayers_pos Nat.one_pos
  have hfoldTop : walkFold f pk.parameter leaf signature (verificationFors f pk message signature)
      (numLayers - 1) = evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp (numLayers - 1))
        (keyTree leaf (layerUp (numLayers - 1))) seed : OracleComp HashSpec Digest) := by
    rw [htop]
    simp only [keyTree, Completeness.treeIndexAt_top, ← hroot]
    exact hpk
  by_cases hland : Landed pk.parameter leaf
  · rcases walk_classification f pk seed message signature hverified hland (numLayers - 1) hd hfoldTop with
      ⟨hall, hfors⟩ | ⟨j, hj, htree⟩ | ⟨j, hj, hwots⟩
    · have hchosen : ∀ lay, ChosenLayer f pk seed message signature lay := by
        intro lay
        have hlay : layerUp (numLayers - 1 - lay.val) = lay := by
          apply Fin.ext; simp only [layerUp]; have := lay.isLt; omega
        rw [← hlay]
        exact hall _ (by omega)
      choose counter hcounter hcanon using hchosen
      exact Or.inl ⟨counter, hcounter, hland, hcanon, hfors⟩
    · exact Or.inr (Or.inl ⟨j, by omega, htree⟩)
    · exact Or.inr (Or.inr ⟨hland, layerUp j, hwots⟩)
  · obtain ⟨⟨value, hvalue⟩, -, hrunFold⟩ := hlayers (numLayers - 1) hd
    obtain ⟨landed, hlanded⟩ := exists_landed pk.parameter
    rw [htop] at hvalue hrunFold
    have hfold' : evalWithAnswerFn f (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer)
        (signaturePath signature topLayer) (layerHeight topLayer) value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter topLayer rootTree seed :
          OracleComp HashSpec Digest) := by
      rw [← hroot, ← hpk]
      unfold walkFold
      rw [htop]
      change _ = layerFold f pk.parameter leaf signature topLayer
        ((layerLeaf f pk.parameter leaf signature topLayer
          (verificationMessage f pk message signature (numLayers - 1))).getD 0)
      rw [hvalue, Option.getD_some]
      unfold layerFold
      rw [Completeness.treeIndexAt_top]
    have hrunFold' : ContainsRun f (trace f pk message signature)
        (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer) (signaturePath signature topLayer)
          (layerHeight topLayer) value) := by
      have h := hrunFold
      rw [hvalue, Option.getD_some, Completeness.treeIndexAt_top] at h
      exact h
    have houtside : ¬Kept pk.parameter topLayer (keyLeaf leaf topLayer) :=
      fun h => hland (Completeness.landed_of_kept_top pk.parameter leaf h)
    have hhit : TreeHit f pk seed message signature (numLayers - 1) := by
      unfold TreeHit
      simp only [keyTree, keyLeaf]
      rw [htop, Completeness.treeIndexAt_top]
      refine ⟨treeActive_rootTree pk.parameter, value, hvalue, hrunFold', ?_⟩
      rcases outside_witness_address f pk.parameter seed (keyLeaf leaf topLayer)
          (leafIndexAt landed topLayer) (signaturePath signature topLayer) value hb
          (Completeness.kept_leafIndexAt pk.parameter landed hlanded topLayer) houtside
          (Completeness.leafIndexAt_lt leaf topLayer) (Completeness.leafIndexAt_lt landed topLayer)
          hfold' with hmatch | hsurrogate
      · exact Or.inl ⟨leafIndexAt landed topLayer,
          ⟨landed, hlanded, by rw [Completeness.treeIndexAt_top], rfl⟩, hmatch⟩
      · exact Or.inr ⟨rfl, hsurrogate⟩
    exact Or.inr (Or.inl ⟨numLayers - 1, hd, hhit⟩)

/-- **Canonical opening, a tree hit, or an exception on the path of a landed index.** -/
theorem accepted_full_classification (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed pk.parameter (index f pk message signature) ∧
      ((∃ lay, WotsException f pk seed message signature lay) ∨ ForsException f pk seed message signature)) := by
  rcases accepted_recovered_classification f pk seed message signature hb hroot hverified with
    ⟨counter, hcounter, hland, hlayers, hfors⟩ | htree | ⟨hland, hwots⟩
  · rcases Fors.recover_classification f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors
        (hfors.trans (Completeness.forsKey_eq f pk.parameter (index f pk message signature) seed).symm) with
      hforsOpening | hforsException
    · exact Or.inl ⟨counter, hcounter, hland, hlayers, hforsOpening⟩
    · refine Or.inr (Or.inr ⟨hland, Or.inr ⟨hforsException, ?_⟩⟩)
      obtain ⟨input, canonicalInput, hinput, hne, hout⟩ :=
        Fors.Exception.queried_output_match f pk.parameter (index f pk message signature) seed
          (digestLeaves (verificationDigest f pk message signature)) signature.fors
          hforsException
      exact ⟨input, canonicalInput, verification_fors_run f pk message signature input hinput, hne, hout⟩
  · exact Or.inr (Or.inl htree)
  · exact Or.inr (Or.inr ⟨hland, Or.inl hwots⟩)

end FORS.Security.SignatureWitness

namespace FORS.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.FORS.Security.Graph GraphCorrectness TargetAssignment

attribute [local instance] Classical.propDecidable

/-- The structural reference table of a consistent preparation. -/
noncomputable def graphTable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels) : TargetAssignment.Table :=
  referenceTable parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
    (PrunedGraph.active parameter) (PrunedGraph.boundary parameter (surrogates f parameter seed)) labels

theorem orderedPayload_length (bit : Bool) (current sibling : Digest) :
    (orderedPayload bit current sibling).length = 32 := by
  unfold orderedPayload
  split <;> exact nodePayload_length _ _

/-- A Merkle node input has a 32-byte payload, so it is no message-digest input. -/
theorem merkleInput_not_msg (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path : Nat → Digest) (value : Digest) (level : Nat) :
    ¬ForsSigner.IsMsgInput (merkleInput f parameter domain index path value level) :=
  ForsSigner.not_msg_tweakable _ _ _ (by rw [orderedPayload_length]; omega)

section Hits

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
  (labels : CanonicalGraphLabels)

theorem active_hit (position : Position) (hactive : PrunedGraph.active parameter position)
    (payload : HashInput)
    (hne : tweakableHashInput parameter position.domain payload ≠
      canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
        position labels)
    (hout : truncateHash (f (tweakableHashInput parameter position.domain payload)) =
      truncateHash (labels position)) :
    truncateHash (f (tweakableHashInput parameter position.domain payload)) ∈
      targets parameter (graphTable f parameter seed labels)
        (tweakableHashInput parameter position.domain payload) := by
  unfold graphTable
  rw [targets_at_entry parameter _ position.domain payload _
    (referenceTable_active parameter _ _ _ _ labels position hactive)]
  rw [ite_eq_right (fun h => hne (Option.some.inj h).symm)]
  rw [hout]
  exact Finset.mem_singleton_self _

variable (hconsistent : Consistent f parameter seed labels)

include hconsistent in
theorem leafOutput_hit (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive parameter lay tree leaf) (trace : List HashInput)
    (h : Wots.LeafOutputMatch f parameter lay tree leaf
      (Completeness.otsSecret f parameter lay tree leaf seed) trace) :
    ∃ input ∈ trace, truncateHash (f input) ∈
      targets parameter (graphTable f parameter seed labels) input ∧ ¬ForsSigner.IsMsgInput input := by
  obtain ⟨endpoints, hne, hmem, hout⟩ := h
  refine ⟨_, hmem, active_hit f parameter seed labels (.leaf lay tree leaf) hactive _ ?_ ?_,
    ForsSigner.not_msg_tweakable _ _ _ (by rw [leafPayload_length]; omega)⟩
  · rw [leaf_input f parameter seed labels hconsistent lay tree leaf hactive]
    intro heq
    exact hne (tweakableInput_injective heq).2.2
  · change truncateHash (f (tweakableHashInput parameter (.leaf lay tree leaf)
      (leafPayload endpoints))) = _
    rw [hout, leaf_value f parameter seed labels hconsistent lay tree leaf hactive,
      SignatureWitness.canonical_wots_leaf]

include hconsistent in
theorem chainOutput_hit (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive parameter lay tree leaf) (trace : List HashInput)
    (h : Wots.ChainOutputMatch f parameter lay tree leaf
      (Completeness.otsSecret f parameter lay tree leaf seed) trace) :
    ∃ input ∈ trace, truncateHash (f input) ∈
      targets parameter (graphTable f parameter seed labels) input ∧ ¬ForsSigner.IsMsgInput input := by
  obtain ⟨index, step, payload, hmem, hne, hout⟩ := h
  refine ⟨_, hmem, active_hit f parameter seed labels (.chain lay tree leaf index step) hactive _ ?_ ?_,
    ForsSigner.not_msg_tweakable _ _ _ (by rw [bytesLE_length]; omega)⟩
  · rw [chain_input f parameter seed labels hconsistent lay tree leaf hactive index step]
    intro heq
    exact hne (bytesLE_injective (tweakableInput_injective heq).2.2)
  · change truncateHash (f (tweakableHashInput parameter (.chain lay tree leaf index step)
      (bytesLE 16 payload))) = _
    rw [hout, chain_value f parameter seed labels hconsistent lay tree leaf hactive index step]
    rfl

theorem active_hit' (position : Position) (hactive : PrunedGraph.active parameter position)
    (input : HashInput) (hdom : ∃ payload, input = tweakableHashInput parameter position.domain payload)
    (hne : input ≠ canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
        position labels)
    (hout : truncateHash (f input) = truncateHash (labels position)) :
    truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input := by
  obtain ⟨payload, rfl⟩ := hdom
  exact active_hit f parameter seed labels position hactive payload hne hout

include hconsistent in
/-- The canonical `T_k` input of an instance compresses its canonical roots. -/
theorem froots_input (index : Index) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (.froots index) labels =
    tweakableHashInput parameter (.forsRoots index)
      (rootsPayload fun κ => Completeness.rootValue f parameter index seed κ) := by
  have ha := Params.forsHeight_ge
  unfold canonicalGraphInput canonicalGraphSlots
  simp only [Position.children, Position.domain, List.map_ofFn, rootsPayload]
  congr 1
  apply congrArg (fun values : List Digest => values.flatMap (bytesLE 16))
  apply congrArg List.ofFn
  funext κ'
  simp only [Function.comp_apply, Completeness.rootValue]
  have h : truncateHash (labels (.fnode index κ' Position.rootLevel ⟨0, Nat.two_pow_pos _⟩)) =
      Completeness.forsNodeValue f parameter index κ' seed (forsHeight - 1 + 1) 0 :=
    fnode_value f parameter seed labels hconsistent index κ' (forsHeight - 1 + 1) (by omega)
      ⟨0, Nat.two_pow_pos _⟩ (Nat.two_pow_pos _)
  rw [show forsHeight - 1 + 1 = forsHeight by omega] at h
  exact h

include hconsistent in
/-- A roots match hits at its `T_k` input: a first-order hit at the instance's `froots`. -/
theorem rootsMatch_hit (index : Index) (roots : ForsKey) (h : Fors.RootsMatch f parameter index seed roots) :
    truncateHash (f (tweakableHashInput parameter (.forsRoots index) (rootsPayload roots))) ∈
      targets parameter (graphTable f parameter seed labels)
        (tweakableHashInput parameter (.forsRoots index) (rootsPayload roots)) := by
  obtain ⟨hne, heq⟩ := h
  refine active_hit f parameter seed labels (.froots index) trivial (rootsPayload roots) ?_ ?_
  · rw [froots_input f parameter seed labels hconsistent index]
    intro hinput
    exact hne (rootsPayload_injective (tweakableInput_injective hinput).2.2)
  · have hkey : truncateHash (labels (.froots index)) = evalWithAnswerFn f
        (forsPublicKey parameter index (fun κ => Completeness.rootValue f parameter index seed κ)
          : OracleComp HashSpec Digest) :=
      (fors_key_value f parameter seed labels hconsistent index).trans
        (Completeness.forsKey_eq f parameter index seed)
    have hroots := heq.trans hkey.symm
    rw [Completeness.eval_forsPublicKey] at hroots
    exact hroots

/-- The domain of a FORS node above level `level` of the path of a leaf. -/
theorem forsDomain_succ (index : Index) (κ : FTree) (leaf : FLeaf) (level : ℕ) (hlevel : level < forsHeight) :
    Fors.forsDomain index κ (level + 1) (leaf.val / 2 ^ (level + 1)) =
      HashDomain.forsNode index κ ⟨level, hlevel⟩
        ⟨leaf.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt leaf.isLt⟩ := by
  rw [Fors.forsDomain, dite_eq_left ⟨by omega, by omega⟩]
  congr 2
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt leaf.isLt)

include hconsistent in
/-- A FORS node match hits at the node's input. -/
theorem nodeMatch_hit (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree)
    (level : ℕ) (hlevel : level < forsHeight)
    (h : Fors.NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level) :
    truncateHash (f (merkleInput f parameter (Fors.forsDomain index κ) (leaves κ).val
        (Fors.extendPath (opening κ).path) (Fors.leafValue f parameter index κ (leaves κ) (opening κ).secret) level)) ∈
      targets parameter (graphTable f parameter seed labels)
        (merkleInput f parameter (Fors.forsDomain index κ) (leaves κ).val
          (Fors.extendPath (opening κ).path) (Fors.leafValue f parameter index κ (leaves κ) (opening κ).secret) level) := by
  obtain ⟨-, hneq, hout⟩ := h
  have hcanon : Fors.leafValue f parameter index κ (leaves κ)
      (Completeness.forsSecretValue f parameter index κ seed (leaves κ)) =
        Completeness.forsLeafValue f parameter index κ seed (leaves κ) := by
    rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  have hl1 : level + 1 ≤ forsHeight := hlevel
  rw [hcanon] at hneq hout
  refine active_hit' f parameter seed labels (forsPosition index κ (level + 1) hl1
    ⟨(leaves κ).val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt (leaves κ).isLt⟩) trivial _
    ⟨_, by simp only [merkleInput]; rw [forsDomain_succ index κ (leaves κ) level hlevel]; rfl⟩ ?_ ?_
  · rw [fors_path_input f parameter seed labels hconsistent index κ _ level hlevel]
    exact hneq
  · rw [fors_path_value f parameter seed labels hconsistent index κ _ (level + 1) hl1]
    exact hout

include hconsistent in
theorem forsException_hit (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (h : Fors.Exception f parameter index seed leaves opening) :
    ∃ input ∈ queriedInputs f (forsRecover parameter index leaves opening >>= forsPublicKey parameter index
        : OracleComp HashSpec Digest),
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
        ¬ForsSigner.IsMsgInput input := by
  have hcanon : ∀ κ (leaf : FLeaf), Fors.leafValue f parameter index κ leaf
      (Completeness.forsSecretValue f parameter index κ seed leaf) =
        Completeness.forsLeafValue f parameter index κ seed leaf := fun κ leaf => by
    rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  rcases h with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, hm⟩ | hroots
  · refine ⟨_, queriedInputs_mono_bind_left f _ _ (Fors.leafInput_mem f parameter index leaves opening κ),
      active_hit f parameter seed labels (.fleaf index κ (leaves κ)) trivial _ ?_ ?_,
      ForsSigner.not_msg_tweakable _ _ _ (by rw [bytesLE_length]; omega)⟩
    · rw [fleaf_input f parameter seed labels index κ (leaves κ)]
      intro hinput
      exact hne (bytesLE_injective (tweakableInput_injective hinput).2.2)
    · rw [fleaf_value f parameter seed labels hconsistent, ← hcanon, ← heq]
      simp only [Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash]
      rfl
  · exact ⟨_, queriedInputs_mono_bind_left f _ _
        (Fors.nodeInput_mem f parameter index leaves opening κ level hlevel),
      nodeMatch_hit f parameter seed labels hconsistent index leaves opening κ level hlevel hm,
      merkleInput_not_msg _ _ _ _ _ _ _⟩
  · exact ⟨_, Fors.rootsInput_mem f parameter index leaves opening,
      rootsMatch_hit f parameter seed labels hconsistent index _ hroots,
      ForsSigner.not_msg_tweakable _ _ _ (by rw [rootsPayload_length]; omega)⟩

include hconsistent in
/-- A tree hit is at a queried node input of a layer's tree. -/
theorem treeHit_input (hboundary : BoundaryCorrect f parameter seed labels) (pk : PublicKey)
    (hparameter : pk.parameter = parameter) (message : Message) (signature : Signature) (j : Nat)
    (h : SignatureWitness.TreeHit f pk seed message signature j) :
    ∃ lay tree index path value level,
      merkleInput f parameter (fun height index => .node lay tree height index) index path value level ∈
        SignatureWitness.trace f pk message signature ∧
      truncateHash (f (merkleInput f parameter (fun height index => .node lay tree height index) index path value
        level)) ∈ targets parameter (graphTable f parameter seed labels)
          (merkleInput f parameter (fun height index => .node lay tree height index) index path value level) := by
  subst hparameter
  obtain ⟨-, value, -, hrun, hcase⟩ := h
  generalize hlay : layerUp j = lay at hrun hcase
  generalize htree : SignatureWitness.keyTree (SignatureWitness.index f pk message signature) lay = tree
    at hrun hcase
  generalize hleaf : SignatureWitness.keyLeaf (SignatureWitness.index f pk message signature) lay = leaf
    at hrun hcase
  generalize hpath : signaturePath signature lay = path at hrun hcase
  have hmem : ∀ level, level < layerHeight lay →
      merkleInput f pk.parameter (fun height index => .node lay tree height index) leaf.val path
        value level ∈ SignatureWitness.trace f pk message signature := by
    intro level hlevel
    apply hrun
    rw [← merkleFold_treeFold]
    exact merkleInput_mem f pk.parameter _ leaf.val path value (layerHeight lay) level hlevel
  rcases hcase with ⟨reference, hreference, level, hlevel, hparent, hne, hout⟩ |
    ⟨hlaytop, level, hlevel, ⟨hlower, hpositive, hsurrogate⟩, haddress⟩
  · refine ⟨_, _, _, _, _, _, hmem level hlevel, ?_⟩
    have hpos := active_hit f pk.parameter seed labels
      (treePosition lay tree (level + 1) (hlevel.trans_le (layerHeight_le lay))
        ⟨reference.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt reference.isLt⟩)
      (tree_path_active pk.parameter lay tree reference hreference (level + 1) hlevel)
      (orderedPayload (leaf.val.testBit level)
        (merkleValue f pk.parameter (fun height index => .node lay tree height index) leaf.val
          path value level) (path level))
      (by
        rw [tree_path_input f pk.parameter seed labels hconsistent hboundary lay tree reference
          hreference level hlevel]
        intro heq
        apply hne
        unfold merkleInput
        rw [hparent]
        exact heq)
      (by
        rw [tree_path_value f pk.parameter seed labels hconsistent hboundary lay tree reference
          hreference (level + 1) hlevel]
        change truncateHash (f (tweakableHashInput pk.parameter
          (.node lay tree (level + 1) (reference.val / 2 ^ (level + 1))) _)) = _
        rw [← hparent]
        exact hout)
    unfold merkleInput
    rw [hparent]
    exact hpos
  · subst hlaytop
    have htop : tree = rootTree := by
      rw [← htree]; exact Completeness.treeIndexAt_top _
    subst htop
    refine ⟨_, _, _, _, _, _, hmem (level - 1) (by omega), ?_⟩
    have hlevel' : level < maxLayerHeight := hlevel.trans_le (layerHeight_le _)
    have hentry := PrunedGraph.referenceTable_surrogate pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) (surrogates f pk.parameter seed) labels topLayer rootTree
      ⟨level, hlevel'⟩ hpositive rfl rfl hlower
    have hinput : merkleInput f pk.parameter (fun height index => .node topLayer rootTree height index)
        leaf.val path value (level - 1) =
        tweakableHashInput pk.parameter (.node topLayer rootTree level (boundaryIndex pk.parameter level))
          (orderedPayload (leaf.val.testBit (level - 1))
            (merkleValue f pk.parameter (fun height index => .node topLayer rootTree height index)
              leaf.val path value (level - 1)) (path (level - 1))) := by
      simp only [merkleInput, Nat.sub_add_cancel hpositive, haddress]
    rw [hinput]
    unfold graphTable
    rw [targets_at_entry _ _ _ _ _ hentry]
    simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton]
    rw [← hinput]
    exact hsurrogate


include hconsistent in
theorem treeHit_hit (hboundary : BoundaryCorrect f parameter seed labels) (pk : PublicKey)
    (hparameter : pk.parameter = parameter) (message : Message) (signature : Signature) (j : Nat)
    (h : SignatureWitness.TreeHit f pk seed message signature j) :
    ∃ input ∈ SignatureWitness.trace f pk message signature,
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
        ¬ForsSigner.IsMsgInput input := by
  obtain ⟨_, _, _, _, _, _, hmem, hhit⟩ :=
    treeHit_input f parameter seed labels hconsistent hboundary pk hparameter message signature j h
  exact ⟨_, hmem, hhit, merkleInput_not_msg _ _ _ _ _ _ _⟩
end Hits

theorem encoding_fields_injective {key key' : OtsKey}
    (h : hashDomainFields (.encoding key.1 key.2.1 key.2.2) =
      hashDomainFields (.encoding key'.1 key'.2.1 key'.2.2)) : key = key' := by
  have hd := hashFields_injective (by trivial) (by trivial) h
  simp only [HashDomain.encoding.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  obtain ⟨_, _, _⟩ := key
  obtain ⟨_, _, _⟩ := key'
  simp_all

/-- The key of an encoding tweak. -/
noncomputable def encodingAt (fields : TweakFields) : Option OtsKey :=
  if h : ∃ key : OtsKey, fields = hashDomainFields (.encoding key.1 key.2.1 key.2.2) then
    some h.choose else none

theorem encodingAt_encoding (key : OtsKey) :
    encodingAt (hashDomainFields (.encoding key.1 key.2.1 key.2.2)) = some key := by
  have hex : ∃ key' : OtsKey, hashDomainFields (.encoding key.1 key.2.1 key.2.2) =
      hashDomainFields (.encoding key'.1 key'.2.1 key'.2.2) := ⟨key, rfl⟩
  unfold encodingAt
  rw [dite_eq_left hex]
  exact congrArg some (encoding_fields_injective hex.choose_spec).symm

attribute [local irreducible] encodingAt

/-- The message of every key read from the graph labels: the root label of the tree below, or the
FORS key label at the bottom. For a retained key it is the key's canonical message. -/
def labelMessage (labels : CanonicalGraphLabels) (key : OtsKey) : HashInput :=
  (GraphView.publicData labels fun _ => 0).keyMessage key.1 key.2.1 key.2.2

/-- One encoding target per key, at its label message, exempting its canonical search input. -/
noncomputable def encodingEntry (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (labels : CanonicalGraphLabels) : TargetAssignment.Table := fun fields =>
  (encodingAt fields).map fun key =>
    ⟨ReferenceChoice.exemptInput f parameter key.1 key.2.1 key.2.2 (labelMessage labels key),
      ReferenceChoice.target f parameter key.1 key.2.1 key.2.2 (labelMessage labels key)⟩

/-- Structural targets at graph addresses, encoding targets elsewhere. -/
noncomputable def fullTable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels) : TargetAssignment.Table := fun fields =>
  match positionAt fields with
  | some _ => graphTable f parameter seed labels fields
  | none => encodingEntry f parameter labels fields

theorem graph_targets_subset (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels) (input : HashInput) :
    targets parameter (graphTable f parameter seed labels) input ⊆
      targets parameter (fullTable f parameter seed labels) input := by
  unfold targets
  cases hfields : parseFields parameter input with
  | none => exact Finset.Subset.refl _
  | some fields =>
      dsimp only
      cases hposition : positionAt fields with
      | some position => simp only [fullTable, hposition]; exact Finset.Subset.refl _
      | none =>
          have hnone : graphTable f parameter seed labels fields = none := by
            simp only [graphTable, referenceTable, hposition]
          simp only [hnone]
          exact Finset.empty_subset _

theorem encoding_positionAt (key : OtsKey) :
    positionAt (hashDomainFields (.encoding key.1 key.2.1 key.2.2)) = none := by
  cases h : positionAt (hashDomainFields (.encoding key.1 key.2.1 key.2.2)) with
  | none => rfl
  | some position =>
      have hp := (positionAt_some_iff _ position).mp h
      have hd := hashFields_injective (Position.domain_inRange position) (by trivial) hp
      cases position <;> simp [Position.domain] at hd

attribute [local irreducible] ReferenceChoice.exemptInput ReferenceChoice.target
  ReferenceChoice.selection encodingAttemptLimit

theorem encodingMatch_hit (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels) (key : OtsKey) (trace : List HashInput)
    (h : ReferenceChoice.EncodingMatch f parameter key.1 key.2.1 key.2.2
      (labelMessage labels key) trace) :
    ∃ input ∈ trace, truncateHash (f input) ∈
      targets parameter (fullTable f parameter seed labels) input ∧ ¬ForsSigner.IsMsgInput input := by
  obtain ⟨message, counter, hlength, hexempt, hmem, hout⟩ := h
  refine ⟨_, hmem, ?_, ForsSigner.not_msg_tweakable _ _ _ (by
    rw [List.length_append, hlength, bytesBE_length]; omega)⟩
  have hentry : fullTable f parameter seed labels (hashDomainFields (.encoding key.1 key.2.1 key.2.2)) =
      some ⟨ReferenceChoice.exemptInput f parameter key.1 key.2.1 key.2.2
          (labelMessage labels key),
        ReferenceChoice.target f parameter key.1 key.2.1 key.2.2 (labelMessage labels key)⟩ := by
    simp only [fullTable, encoding_positionAt, encodingEntry, encodingAt_encoding, Option.map_some]
  have hexempt' : ¬ReferenceChoice.exemptInput f parameter key.1 key.2.1 key.2.2
      (labelMessage labels key) =
        some (tweakableHashInput parameter (.encoding key.1 key.2.1 key.2.2)
          (message ++ bytesBE 4 counter)) := hexempt
  unfold Wots.encodingInput
  rw [targets_at_entry _ _ _ _ _ hentry]
  simp only []
  rw [ite_eq_right hexempt']
  exact Finset.mem_singleton.mpr hout

end FORS.Security.HiddenBridge
end

end

-- FORS/Classification/RecoveredFors.lean
section

@[expose] public section

/-! The FORS part of the classification that keeps the recovered FORS roots
(`accepted_recovered_classification`, `LazyRun/HonestRead.lean`), refined tree by tree. Roots
compressing to the canonical FORS key either are non-canonical (a roots match, a first-order hit at
the `T_k` input), or have a node match at a hashed level (a first-order hit), or, in every tree, the
canonical path and a secret that is canonical or a leaf match. It is `Fors.tree_classification`
(`GraphView/Position.lean`) with the canonical path kept in the leaf branch, where only the secret
differs. -/

open OracleComp OracleSpec

namespace FORS.Security.Fors

variable [Params]
open Concrete

section Refined

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)
  (seed : MasterSeed)

/-- One tree reaching the canonical root, keeping the path: the path is canonical and the secret is
canonical or a leaf match, or a node query hits a canonical value. -/
theorem tree_refined (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (hroot : recoveredRoot f parameter index κ leaf secret path = Completeness.rootValue f parameter index seed κ) :
    (path = canonicalPath f parameter index κ seed leaf ∧
      (secret = Completeness.forsSecretValue f parameter index κ seed leaf ∨
        LeafMatch f parameter index κ seed leaf secret)) ∨
    ∃ level, level < forsHeight ∧ NodeMatch f parameter index κ seed leaf secret path level := by
  have hfold : merkleValue f parameter (forsDomain index κ) leaf.val (extendPath path)
      (leafValue f parameter index κ leaf secret) forsHeight =
    merkleValue f parameter (forsDomain index κ) leaf.val
      (extendPath (canonicalPath f parameter index κ seed leaf))
      (leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf))
      forsHeight := by
    simp only [merkleValue, merkleFold_forsFold _ _ _ _ _ _ le_rfl]
    exact hroot.trans (canonical_root f parameter index κ seed leaf).symm
  rcases merkleFold_same_index f parameter _ leaf.val _ _ _ _ forsHeight hfold with
    ⟨hleaf, hpath⟩ | hmatch
  · refine Or.inl ⟨?_, ?_⟩
    · funext level
      simpa only [extendPath, dite_eq_left level.isLt] using hpath level.val level.isLt
    · by_cases hsecret : secret = Completeness.forsSecretValue f parameter index κ seed leaf
      · exact Or.inl hsecret
      · exact Or.inr ⟨hsecret, hleaf⟩
  · exact Or.inr hmatch

end Refined

section Key

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (seed : MasterSeed)

/-- The node branch of a recovered key that is a first-order hit: a node match at a hashed level.
The leaf match is left in the refined classification, since it is a contact at a hidden secret; the
roots match is the other first-order branch. -/
def NodeException (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  ∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level

/-- **Tree-by-tree classification of recovered roots with the canonical FORS key.** -/
theorem recovered_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsPublicKey parameter index
        (evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey))
        : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest)) :
    NodeException f parameter index seed leaves opening ∨
    RootsMatch f parameter index seed (roots f parameter index leaves opening) ∨
    ∀ κ, (opening κ).path = canonicalPath f parameter index κ seed (leaves κ) ∧
      ((opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∨
        LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) := by
  classical
  by_cases hroots : roots f parameter index leaves opening = fun κ => Completeness.rootValue f parameter index seed κ
  · by_cases hN : NodeException f parameter index seed leaves opening
    · exact Or.inl hN
    refine Or.inr (Or.inr fun κ => ?_)
    rcases tree_refined f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path
      (congrFun hroots κ) with h | ⟨level, hlevel, hnode⟩
    · exact h
    · exact absurd ⟨κ, level, hlevel, hnode⟩ hN
  · refine Or.inr (Or.inl ⟨hroots, ?_⟩)
    rw [← eval_forsRecover, hrecover, Completeness.forsKey_eq]

end Key

end FORS.Security.Fors


namespace FORS.Security.SignatureWitness

variable [Params]
open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode


/-- A recovered opening whose FORS part is the canonical opening is a canonical opening. -/
theorem RecoveredOpening.canonical {f : QueryImpl HashSpec Id} {pk : PublicKey} {seed : MasterSeed}
    {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter)
    (hopening : Fors.Opening f pk.parameter (index f pk message signature) seed
      (digestLeaves (verificationDigest f pk message signature)) signature.fors) :
    CanonicalOpening f pk seed message signature counter
      (chosenWord f pk.parameter seed (index f pk message signature)) :=
  ⟨h.1, h.2.1, hopening⟩

/-- **The refined FORS case.** -/
theorem RecoveredOpening.fors_classification {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {seed : MasterSeed} {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter) :
    Fors.NodeException f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors ∨
    Fors.RootsMatch f pk.parameter (index f pk message signature) seed
        (Fors.roots f pk.parameter (index f pk message signature)
          (digestLeaves (verificationDigest f pk message signature)) signature.fors) ∨
    ∀ κ, (signature.fors κ).path = Fors.canonicalPath f pk.parameter (index f pk message signature) κ seed
        (digestLeaves (verificationDigest f pk message signature) κ) ∧
      ((signature.fors κ).secret = Completeness.forsSecretValue f pk.parameter
          (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) ∨
        Fors.LeafMatch f pk.parameter (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) (signature.fors κ).secret) :=
  Fors.recovered_classification f pk.parameter (index f pk message signature) seed
    (digestLeaves (verificationDigest f pk message signature)) signature.fors
    (h.2.2.trans (Completeness.forsKey_eq f pk.parameter (index f pk message signature) seed).symm)

end FORS.Security.SignatureWitness
end

end

-- FORS/LazyRun/InterpreterFacts.lean
section

@[expose] public section

/-! Support facts for the interpreter: states only grow, a decided hit stays decided, reveals
follow the computation's reveal queries, and presampling an untargeted input can only help a
final value that is monotone in the cache. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestInputs H D]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### Growth of states -/

/-- The later state keeps every cache entry, exposed coordinate and guess of the earlier one. -/
def Extends (before after : DebtState D R ι) : Prop :=
  (∀ x v, before.cache x = some v → after.cache x = some v) ∧
  (∀ c v, before.known c = some v → after.known c = some v) ∧
  (∀ g ∈ before.guesses, g ∈ after.guesses)

omit [Fintype ι] [SampleableType R] in
theorem Extends.refl (state : DebtState D R ι) : Extends state state :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

omit [Fintype ι] [SampleableType R] in
theorem Extends.trans {first second third : DebtState D R ι} (h : Extends first second)
    (h' : Extends second third) : Extends first third :=
  ⟨fun x v hx => h'.1 x v (h.1 x v hx), fun c v hc => h'.2.1 c v (h.2.1 c v hc),
    fun g hg => h'.2.2 g (h.2.2 g hg)⟩

omit [Fintype ι] [SampleableType R] in
theorem extends_store (state : DebtState D R ι) (x : D) (u : R) (hc : state.cache x = none) :
    Extends state (state.store x u) := by
  refine ⟨fun y v hy => ?_, fun _ _ h => h, fun _ h => h⟩
  by_cases hyx : y = x
  · subst hyx; rw [hc] at hy; cases hy
  · rw [store_cache_ne state x y hyx u]; exact hy

omit [Fintype ι] [SampleableType R] in
theorem extends_record (state : DebtState D R ι) (guess : ι × Digest) :
    Extends state (state.record guess) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ hg => List.mem_cons_of_mem _ hg⟩

omit [Fintype ι] [SampleableType R] in
theorem extends_expose (state : DebtState D R ι) (coordinate : ι) (value : Digest)
    (hc : state.known coordinate = none) : Extends state (state.expose coordinate value) := by
  refine ⟨fun _ _ h => h, fun c v hcv => ?_, fun _ h => h⟩
  by_cases hcc : c = coordinate
  · subst hcc; rw [hc] at hcv; cases hcv
  · simp only [DebtState.expose, QueryCache.cacheQuery_of_ne _ _ hcc]; exact hcv

omit [Fintype ι] in
theorem extends_readOutside (bytes : D) (state : DebtState D R ι) :
    ∀ r ∈ support (readOutside bytes state), Extends state r.2 := by
  intro r hr
  rcases readOutside_support bytes state r hr with h | ⟨hc, h⟩
  · rw [h]; exact Extends.refl state
  · rw [h]; exact extends_store state bytes r.1 hc

omit [Fintype ι] [SampleableType R] in
theorem extends_sampleCoordinate (coordinate : ι) (state : DebtState D R ι) :
    ∀ r ∈ support (sampleCoordinate coordinate state), Extends state r.2 := by
  intro r hr
  cases hc : state.known coordinate with
  | none =>
      rw [sampleCoordinate_expose coordinate state r hr]
      exact extends_expose state coordinate r.1 hc
  | some v =>
      rw [sampleCoordinate_known coordinate state v hc, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
      exact Extends.refl state

omit [Fintype ι] in
theorem extends_costStep (input : (SourceCostSpec D R ι H).Domain) (state : DebtState D R ι) :
    ∀ r ∈ support (costStep model input state), Extends state r.2 := by
  intro r hr
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · change r ∈ support ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact Extends.refl state
  · rw [costStep_ordinary] at hr
    unfold ordinaryStep at hr
    split at hr
    · exact extends_readOutside bytes state r hr
    · split at hr
      · exact (extends_record state _).trans (extends_readOutside bytes _ r hr)
      · split at hr
        · rw [support_map] at hr
          obtain ⟨r', hr', rfl⟩ := hr
          exact extends_sampleCoordinate _ state r' hr'
        · exact extends_readOutside bytes state r hr
  · exact extends_sampleCoordinate coordinate state r hr
  · change r ∈ support (pure ((), state) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact Extends.refl state
  · rw [costStep_honest, costStep_ordinary] at hr
    unfold ordinaryStep at hr
    split at hr
    · exact extends_readOutside _ state r hr
    · split at hr
      · exact (extends_record state _).trans (extends_readOutside _ _ r hr)
      · split at hr
        · rw [support_map] at hr
          obtain ⟨r', hr', rfl⟩ := hr
          exact extends_sampleCoordinate _ state r' hr'
        · exact extends_readOutside _ state r hr

omit [Fintype ι] in
/-- Interpreted runs only grow the state. -/
theorem interp_extends {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      Extends state out.2 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact Extends.refl state
  | query_bind input next ih =>
      intro budget state out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        exact (extends_costStep model input state result hresult).trans
          (ih result.1 _ result.2 inner hinner)
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        exact Extends.refl state

omit [Fintype ι] [SampleableType R] in
theorem debts_mono {before after : DebtState D R ι} (h : Extends before after) (coordinate : ι) :
    debts tg initial before coordinate ⊆ debts tg initial after coordinate := by
  intro value hv
  rcases hv with hg | ⟨input, output, hc, hi, hk, ht⟩
  · exact Or.inl (h.2.2 _ hg)
  · exact Or.inr ⟨input, output, h.1 input output hc, hi, hk, ht⟩

omit [Fintype ι] [SampleableType R] in
/-- A decided hit stays decided. -/
theorem realized_of_extends {before after : DebtState D R ι} (h : Extends before after)
    (hr : Realized tg initial before) : Realized tg initial after := by
  rcases hr with ⟨input, output, value, hc, hi, hk, ht⟩ | ⟨coordinate, value, hk, hv⟩
  · exact Or.inl ⟨input, output, value, h.1 input output hc, hi, hk, ht⟩
  · exact Or.inr ⟨coordinate, value, h.2.1 coordinate value hk, debts_mono tg initial h coordinate hv⟩

/-! ### Reveals follow the reveal queries -/

/-- Every reveal query of the computation satisfies `allowed`. -/
def RevealsIn (allowed : ι → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next => (∀ c, input = .inl (.inr (.inr c)) → allowed c) ∧ ∀ value, next value)
    computation

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_pure (allowed : ι → Prop) {α : Type} (value : α) :
    RevealsIn allowed (pure value : OracleComp (SourceCostSpec D R ι H) α) := trivial

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_query_bind (allowed : ι → Prop) {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    RevealsIn allowed (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      (∀ c, input = .inl (.inr (.inr c)) → allowed c) ∧ ∀ value, RevealsIn allowed (next value) :=
  Iff.rfl

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_bind (allowed : ι → Prop) {α β : Type} {first : OracleComp (SourceCostSpec D R ι H) α}
    {next : α → OracleComp (SourceCostSpec D R ι H) β} (hfirst : RevealsIn allowed first)
    (hnext : ∀ value, RevealsIn allowed (next value)) : RevealsIn allowed (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc, revealsIn_query_bind]
      obtain ⟨hin, hrest⟩ := (revealsIn_query_bind allowed input rest).1 hfirst
      exact ⟨hin, fun value => ih value (hrest value)⟩

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_tick (allowed : ι → Prop) (amount : ℕ) :
    RevealsIn allowed (tick (H := H) (D := D) (R := R) (ι := ι) amount) := by
  unfold tick
  rw [← bind_pure (liftM ((SourceCostSpec D R ι H).query (.inr (.inl amount))))]
  exact (revealsIn_query_bind allowed _ _).2 ⟨fun c h => (by cases h), fun _ => trivial⟩

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_reveal (allowed : ι → Prop) (coordinate : ι) (h : allowed coordinate) :
    RevealsIn allowed (reveal (H := H) (D := D) (R := R) coordinate) := by
  unfold reveal
  rw [← bind_pure (liftM ((SourceCostSpec D R ι H).query (.inl (.inr (.inr coordinate)))))]
  refine (revealsIn_query_bind allowed _ _).2 ⟨fun c hc => ?_, fun _ => trivial⟩
  cases hc
  exact h

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_liftHash (allowed : ι → Prop) {α : Type} (computation : OracleComp (D →ₒ R) α) :
    RevealsIn allowed (liftM computation : OracleComp (SourceCostSpec D R ι H) α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact revealsIn_pure allowed value
  | query_bind query rest ih =>
      rw [liftM_bind]
      exact (revealsIn_query_bind allowed (.inl (.inr (.inl query))) _).2 ⟨fun c h => (by cases h), ih⟩

omit [Fintype ι] [SampleableType R] in
theorem revealsIn_sequenceFin (allowed : ι → Prop) {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp (SourceCostSpec D R ι H) α),
      (∀ i, RevealsIn allowed (computation i)) → RevealsIn allowed (Concrete.sequenceFin computation)
  | 0, _, _ => revealsIn_pure allowed _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact revealsIn_bind allowed (h 0) fun _ =>
        revealsIn_bind allowed (revealsIn_sequenceFin allowed (fun i : Fin n => computation i.succ)
          fun i => h i.succ) fun _ => revealsIn_pure allowed _

omit [Fintype ι] in
/-- Interpreted reveals are reveal queries of the computation. -/
theorem interp_reveals {allowed : ι → Prop} {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (h : RevealsIn allowed computation) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      ∀ c ∈ out.1.2.1, allowed c := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout c hc
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout] at hc
      cases hc
  | query_bind input next ih =>
      intro budget state out hout c hc
      obtain ⟨hin, hnext⟩ := (revealsIn_query_bind allowed input next).1 h
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, _, inner, hinner, rfl⟩ := hout
        rcases List.mem_append.1 hc with hc | hc
        · rcases input with (draw | (bytes | coordinate)) | (amount | honest)
          · cases hc
          · cases hc
          · simp only [revealed, List.mem_singleton] at hc
            subst hc
            exact hin _ rfl
          · cases hc
          · cases hc
        · exact ih result.1 (hnext result.1) _ result.2 inner hinner c hc
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hc
        cases hc

/-! ### Decomposing a sequential run -/

omit [Fintype ι] in
theorem interp_bind_mem {α β : Type} (first : OracleComp (SourceCostSpec D R ι H) α)
    (next : α → OracleComp (SourceCostSpec D R ι H) β) (budget : ℕ) (state : DebtState D R ι)
    (out : Run D ι β × DebtState D R ι)
    (hout : out ∈ support (interp tg initial model (first >>= next) budget state)) :
    ∃ o1 ∈ support (interp tg initial model first budget state),
      (o1.1.1 = none ∧ out.1.1 = none ∧ out.1.2.1 = o1.1.2.1 ∧ out.2 = o1.2) ∨
      ∃ v, o1.1.1 = some v ∧ ∃ o2 ∈ support (interp tg initial model (next v)
        (budget - traceCost o1.1.2.2.1) o1.2),
        out.1.1 = o2.1.1 ∧ out.1.2.1 = o1.1.2.1 ++ o2.1.2.1 ∧ out.2 = o2.2 := by
  rw [interp_bind, support_bind] at hout
  obtain ⟨o1, ho1, hout⟩ := Set.mem_iUnion₂.1 hout
  refine ⟨o1, ho1, ?_⟩
  unfold interpThen at hout
  cases hv : o1.1.1 with
  | none =>
      simp only [hv, support_pure, Set.mem_singleton_iff] at hout
      exact Or.inl ⟨rfl, by rw [hout], by rw [hout], by rw [hout]⟩
  | some v =>
      simp only [hv, support_map, Set.mem_image] at hout
      obtain ⟨o2, ho2, rfl⟩ := hout
      exact Or.inr ⟨v, rfl, o2, ho2, rfl, rfl, rfl⟩

/-! ### Costs and cache growth -/

omit [Fintype ι] in
theorem interp_traceCost_le {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      traceCost out.1.2.2.1 ≤ budget := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]; simp [traceCost]
  | query_bind input next ih =>
      intro budget state out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, _, inner, hinner, rfl⟩ := hout
        simp only [traceCost_append, recorded_cost]
        have := ih result.1 _ result.2 inner hinner
        omega
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]; simp [traceCost]

omit [Fintype ι] [SampleableType R] in
theorem card_filter_store_le (T : Finset D) (state : DebtState D R ι) (x : D) (u : R) :
    (T.filter fun y => (state.store x u).cache y ≠ none).card ≤ (T.filter fun y => state.cache y ≠ none).card + 1 := by
  calc (T.filter fun y => (state.store x u).cache y ≠ none).card
      ≤ (insert x (T.filter fun y => state.cache y ≠ none)).card := by
        refine Finset.card_le_card fun y hy => ?_
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases h : y = x
        · exact Or.inl h
        · exact Or.inr ⟨hy.1, by rw [store_cache_ne state x y h u] at hy; exact hy.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

omit [Fintype ι] in
theorem costStep_card_le (T : Finset D) (input : (SourceCostSpec D R ι).Domain) (state : DebtState D R ι) :
    ∀ r ∈ support (costStep model input state),
      (T.filter fun y => r.2.cache y ≠ none).card ≤ (T.filter fun y => state.cache y ≠ none).card + sourceCost input := by
  intro r hr
  have hread : ∀ (bytes : D) (s' : DebtState D R ι), s'.cache = state.cache → ∀ r ∈ support (readOutside bytes s'),
      (T.filter fun y => r.2.cache y ≠ none).card ≤ (T.filter fun y => state.cache y ≠ none).card + 1 := by
    intro bytes s' hs' r hr
    rcases readOutside_support bytes s' r hr with h | ⟨_, h⟩
    · rw [h, hs']; exact Nat.le_succ _
    · rw [h]
      have := card_filter_store_le T s' bytes r.1
      rw [hs'] at this
      exact this
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · change r ∈ support ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact Nat.le_add_right _ _
  · rw [costStep_ordinary] at hr
    unfold ordinaryStep at hr
    change _ ≤ _ + 1
    split at hr
    · exact hread bytes state rfl r hr
    · split at hr
      · exact hread bytes (state.record _) rfl r hr
      · split at hr
        · rw [support_map] at hr
          obtain ⟨r', hr', rfl⟩ := hr
          rw [sampleCoordinate_expose _ state r' hr']
          exact Nat.le_succ _
        · exact hread bytes state rfl r hr
  · change r ∈ support (sampleCoordinate coordinate state) at hr
    rw [sampleCoordinate_expose _ state r hr]
    exact Nat.le_add_right _ _
  · change r ∈ support (pure ((), state) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact Nat.le_add_right _ _
  · exact Empty.elim honest

omit [Fintype ι] in
/-- Each unit of cost adds at most one cache entry. -/
theorem interp_card_le (T : Finset D) {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget (state : DebtState D R ι), ∀ out ∈ support (interp tg initial model computation budget state),
      (T.filter fun y => out.2.cache y ≠ none).card ≤
        (T.filter fun y => state.cache y ≠ none).card + traceCost out.1.2.2.1 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]; simp [traceCost]
  | query_bind input next ih =>
      intro budget state out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        simp only [traceCost_append, recorded_cost]
        have h1 := ih result.1 _ result.2 inner hinner
        have h2 := costStep_card_le model T input state result hresult
        omega
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]; simp [traceCost]

end FORS.Security.HiddenDebt
end

end

-- FORS/LazyRun/HonestRead.lean
section

@[expose] public section

/-! Honest reads (`HiddenCost.honestRead`, the cost interface's third summand): raw queries the
honest parties make, answered by the comparison as the raw query they stand for, but free (no
cost, nothing recorded, no baseline payment) so that a budget bounds the other parties' queries
only. A potential argument pays for a query out of its budget decrement; an honest read brings
none, so it must be harmless: its raw input is unparsed (no row query, hence no guess) and either
prepared in the initial cache (answered from it, the state unchanged) or untargeted (a fresh
answer creates no debt). `HonestGood` is that condition, `HonestOk` says every honest read of a
computation meets it, and the step lemmas below are the honest case of every potential's
induction: the invariant at the same probe count and the weight in the mean. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestInputs H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### The harmless raw inputs -/

/-- A raw input an honest read may stand for: unparsed, and prepared in the initial cache or
untargeted. -/
def HonestGood (bytes : D) : Prop :=
  model.parse bytes = none ∧ (initial bytes ≠ none ∨ tg.kind bytes = .none)

/-- Every honest read of the computation stands for a harmless raw input. -/
def HonestOk {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next =>
      (∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestInputs.toInput honest)) ∧
        ∀ value, next value)
    computation

omit [Fintype ι] [SampleableType R] in
@[simp] theorem sourceCost_honest (honest : H) :
    sourceCost (D := D) (R := R) (ι := ι) (.inr (.inr honest)) = 0 := rfl

omit [Fintype ι] [SampleableType R] in
theorem honestOk_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    HonestOk tg initial model (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      (∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestInputs.toInput honest)) ∧
        ∀ value, HonestOk tg initial model (next value) :=
  Iff.rfl

omit [Fintype ι] [SampleableType R] in
/-- A query other than an honest read imposes nothing. -/
theorem honestOk_query_of_ne (input : (SourceCostSpec D R ι H).Domain)
    (hinput : ∀ honest, input ≠ .inr (.inr honest)) :
    HonestOk tg initial model
      (liftM ((SourceCostSpec D R ι H).query input) : OracleComp (SourceCostSpec D R ι H) _) := by
  rw [← bind_pure (liftM ((SourceCostSpec D R ι H).query input))]
  exact (honestOk_query_bind tg initial model input _).2
    ⟨fun honest h => absurd h (hinput honest), fun _ => trivial⟩

omit [Fintype ι] [SampleableType R] in
theorem honestOk_reveal (coordinate : ι) :
    HonestOk tg initial model (reveal (H := H) (D := D) (R := R) coordinate) :=
  honestOk_query_of_ne tg initial model _ fun _ h => by cases h

/-! ### Free steps -/

/-! ### A harmless honest read keeps the invariant and the weight -/

omit [Fintype ι] in
/-- A harmless honest read is the outside read of its raw input. -/
theorem costStep_honest_good (honest : H) (state : DebtState D R ι)
    (hgood : HonestGood tg initial model (HonestInputs.toInput honest)) :
    costStep model (.inr (.inr honest)) state = readOutside (HonestInputs.toInput honest) state := by
  rw [costStep_honest, costStep_inl]
  exact lazyStep_unparsed model _ state hgood.1

omit [Fintype ι] in
/-- A prepared raw input is answered from the cache, the state unchanged. -/
theorem readOutside_prepared (bytes : D) (state : DebtState D R ι) (hprepared : Prepared initial state)
    (hi : initial bytes ≠ none) : ∃ output, readOutside bytes state = pure (output, state) := by
  obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp hi
  exact ⟨output, readOutside_cached bytes state output (hprepared bytes output hout)⟩

/-- **A harmless honest read keeps the invariant at the same probe count.** -/
theorem inv_honest (honest : H) (state : DebtState D R ι) (probes : ℕ) (hinv : Inv tg initial state probes)
    (hgood : HonestGood tg initial model (HonestInputs.toInput honest))
    (result : R × DebtState D R ι) (hresult : result ∈ support (costStep model (.inr (.inr honest)) state)) :
    Inv tg initial result.2 probes := by
  rw [costStep_honest_good tg initial model honest state hgood] at hresult
  rcases hgood.2 with hi | hk
  · obtain ⟨output, hout⟩ := readOutside_prepared initial _ state hinv.prepared hi
    rw [hout, support_pure, Set.mem_singleton_iff] at hresult
    rw [hresult]
    exact hinv
  · exact inv_readOutside_none tg initial _ state probes hinv hk result hresult

/-- **A harmless honest read keeps the weight in the mean.** -/
theorem meanWeight_honest (honest : H) (state : DebtState D R ι) (hprepared : Prepared initial state)
    (hgood : HonestGood tg initial model (HonestInputs.toInput honest)) :
    meanWeight tg initial (costStep model (.inr (.inr honest)) state) = weight tg initial state := by
  rw [costStep_honest_good tg initial model honest state hgood]
  rcases hgood.2 with hi | hk
  · obtain ⟨output, hout⟩ := readOutside_prepared initial _ state hprepared hi
    rw [meanWeight, hout, OracleComp.tsum_prEvent_pure_mul]
  · exact meanWeight_readOutside_none tg initial _ state hk hprepared

end FORS.Security.HiddenDebt
end

end
