module

public import LeanSphincs.Proof.LazyRun.Presample

@[expose] public section

/-! The pair potential. A cached input of a pair row is canonical for a completion of the exposed
coordinates with a chance that depends on the exposed coordinates only (`pairChance`); the potential
`pairPot` is the sum of these chances over the cached inputs. It bounds the chance of `PairHit` at the end of
a run, a reveal keeps its mean, an outside read off the pair inputs keeps it, and an ordinary query raises
its mean by at most `2^-2D` when every pair row has both coordinates exposed or none (`PairsEven`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (model : HiddenRows.Model D R A ι)

/-- The chance that the input of a pair row holds the table values of its two coordinates, over the
completions of the exposed coordinates. -/
noncomputable def pairChance (known : Knowledge ι) (p : HiddenRows.PairRow R ι) : ℝ≥0∞ :=
  Pr{let table ← completion known}[HiddenRows.PairCanon table p]

/-- The pair weight of an input: the chance of its pair row, zero off the pair inputs. -/
noncomputable def pairWeight (known : Knowledge ι) (bytes : D) : ℝ≥0∞ :=
  (model.pair bytes).elim 0 (pairChance known)

/-- The pair potential: the sum of the pair weights of the cached inputs. -/
noncomputable def pairPot (state : DebtState D R ι) : ℝ≥0∞ :=
  ∑' bytes, if state.cache bytes ≠ none then pairWeight model state.known bytes else 0

theorem pairWeight_none (known : Knowledge ι) (bytes : D) (h : model.pair bytes = none) :
    pairWeight model known bytes = 0 := by
  simp only [pairWeight, h, Option.elim]

theorem pairWeight_some (known : Knowledge ι) (bytes : D) (p : HiddenRows.PairRow R ι)
    (h : model.pair bytes = some p) : pairWeight model known bytes = pairChance known p := by
  simp only [pairWeight, h, Option.elim]

/-- The chance of a pair hit, over the completions of the exposed coordinates, is at most the pair potential. -/
theorem pairHit_le_pairPot (state : DebtState D R ι) :
    Pr{let table ← completion state.known}[PairHit model table state] ≤ pairPot model state := by
  rw [OracleComp.prEvent_eq_tsum_ite]
  calc ∑' table, (if PairHit model table state then Pr{let y ← completion state.known}[y = table] else 0)
      ≤ ∑' table, ∑' bytes, (if state.cache bytes ≠ none then
          (model.pair bytes).elim 0 fun p => if HiddenRows.PairCanon table p then
            Pr{let y ← completion state.known}[y = table] else 0 else 0) := by
        refine tsum_le_tsum fun table => ?_
        split_ifs with hhit
        · obtain ⟨bytes, p, hpair, hcache, hcanon⟩ := hhit
          refine le_trans (le_of_eq ?_) (le_tsum _ bytes)
          rw [ite_eq_left hcache, hpair]
          simp only [Option.elim, ite_eq_left hcanon]
        · exact zero_le
    _ = ∑' bytes, ∑' table, (if state.cache bytes ≠ none then
          (model.pair bytes).elim 0 fun p => if HiddenRows.PairCanon table p then
            Pr{let y ← completion state.known}[y = table] else 0 else 0) := tsum_comm
    _ = pairPot model state := by
        unfold pairPot
        refine tsum_congr fun bytes => ?_
        by_cases hc : state.cache bytes ≠ none
        · simp only [ite_eq_left hc]
          cases hp : model.pair bytes with
          | none => simp only [pairWeight_none model _ bytes hp, Option.elim, tsum_zero]
          | some p =>
              rw [pairWeight_some model _ bytes p hp, pairChance, OracleComp.prEvent_eq_tsum_ite]
              rfl
        · simp only [ite_eq_right hc, tsum_zero]

/-- A reveal keeps the mean of the chance of a pair row. -/
theorem pairChance_reveal (known : Knowledge ι) (coordinate : ι) (p : HiddenRows.PairRow R ι) :
    ∑' result, Pr{let x ← (randomOracle (spec := ι →ₒ Digest) coordinate).run known}[x = result] *
        pairChance result.2 p = pairChance known p := by
  have h := completion_reveal known coordinate (fun _ table => (pure table : ProbComp (ι → Digest)))
  have h2 := h.prEvent_eq (fun table => HiddenRows.PairCanon table p)
  rw [bind_pure, OracleComp.prEvent_bind_eq_tsum] at h2
  rw [pairChance, h2]
  refine tsum_congr fun result => ?_
  rcases result with ⟨value, known'⟩
  simp only [bind_pure, pairChance]

/-- A reveal keeps the mean of the pair potential. -/
theorem pairPot_sample (coordinate : ι) (state : DebtState D R ι) :
    ∑' r, Pr{let x ← sampleCoordinate coordinate state}[x = r] * pairPot model r.2 = pairPot model state := by
  unfold sampleCoordinate
  rw [OracleComp.tsum_prEvent_map_mul]
  simp only [pairPot, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun bytes => ?_
  by_cases hc : state.cache bytes ≠ none
  · simp only [ite_eq_left hc]
    cases hp : model.pair bytes with
    | none => simp only [pairWeight_none model _ bytes hp, mul_zero, tsum_zero]
    | some p =>
        simp only [pairWeight_some model _ bytes p hp]
        exact pairChance_reveal state.known coordinate p
  · simp only [ite_eq_right hc, mul_zero, tsum_zero]

/-- Caching an input of no pair row keeps the pair potential. -/
theorem pairPot_store_plain (state : DebtState D R ι) (bytes : D) (u : R) (h : model.pair bytes = none) :
    pairPot model (state.store bytes u) = pairPot model state := by
  unfold pairPot
  refine tsum_congr fun x => ?_
  by_cases hx : x = bytes
  · rw [hx]
    simp only [pairWeight_none model _ bytes h, ite_self]
  · rw [store_cache_ne state bytes x hx u]
    rfl

/-- Caching a fresh input adds its pair weight. -/
theorem pairPot_store_fresh (state : DebtState D R ι) (bytes : D) (u : R) (hc : state.cache bytes = none) :
    pairPot model (state.store bytes u) = pairPot model state + pairWeight model state.known bytes := by
  unfold pairPot
  rw [← tsum_ite_eq bytes (fun _ => pairWeight model state.known bytes), ← tsum_add]
  refine tsum_congr fun x => ?_
  by_cases hx : x = bytes
  · subst hx
    simp [DebtState.store, hc]
  · rw [store_cache_ne state bytes x hx u]
    simp [hx, DebtState.store]

/-- A pair row with both coordinates exposed, at other values than its own, is canonical for no completion. -/
theorem pairChance_of_exposed (known : Knowledge ι) (p : HiddenRows.PairRow R ι) (hl : known p.left ≠ none)
    (hr : known p.right ≠ none) (hk : ¬HiddenRows.PairKnown known p) : pairChance known p = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun table htable hcanon => hk ?_
  have hag := HiddenRows.knownAgrees_of_mem_completion htable
  obtain ⟨vl, hvl⟩ := Option.ne_none_iff_exists'.1 hl
  obtain ⟨vr, hvr⟩ := Option.ne_none_iff_exists'.1 hr
  exact ⟨by rw [hvl, ← hag _ vl hvl, hcanon.1], by rw [hvr, ← hag _ vr hvr, hcanon.2]⟩

/-- A pair row with two distinct unexposed coordinates is canonical with chance `2^-2D`. -/
theorem pairChance_hidden (known : Knowledge ι) (p : HiddenRows.PairRow R ι) (hne : p.left ≠ p.right)
    (hl : known p.left = none) (hr : known p.right = none) :
    pairChance known p ≤ ((2 : ℝ≥0∞) ^ digestBits)⁻¹ * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
  rw [← pairChance_reveal known p.left p, QueryImpl.withCaching_run_none _ hl,
    OracleComp.tsum_prEvent_map_mul]
  have hstep : ∀ value : Digest, pairChance (known.cacheQuery p.left value) p ≤
      if value = p.leftValue then ((2 : ℝ≥0∞) ^ digestBits)⁻¹ else 0 := by
    intro value
    have hkl : (known.cacheQuery p.left value) p.left = some value := QueryCache.cacheQuery_self _ _ _
    split_ifs with hv
    · have hkr : (known.cacheQuery p.left value) p.right = none := by
        rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hne h.symm)]
        exact hr
      have hguess := completion_guess (known.cacheQuery p.left value) p.right p.rightValue hkr
      rw [one_div] at hguess
      rw [← hguess]
      exact prEvent_mono_of_support _ _ _ fun table _ hcanon => hcanon.2
    · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun table htable hcanon => hv ?_)
      rw [← HiddenRows.knownAgrees_of_mem_completion htable _ value hkl, hcanon.1]
  calc ∑' value, Pr{let y ← ($ᵗ Digest : ProbComp Digest)}[y = value] *
        pairChance (known.cacheQuery p.left value) p
      ≤ ∑' value, Pr{let y ← ($ᵗ Digest : ProbComp Digest)}[y = value] *
          (if value = p.leftValue then ((2 : ℝ≥0∞) ^ digestBits)⁻¹ else 0) :=
        tsum_le_tsum fun value => mul_le_mul' le_rfl (hstep value)
    _ = Pr{let y ← ($ᵗ Digest : ProbComp Digest)}[y = p.leftValue] * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
        rw [tsum_eq_single p.leftValue fun value hv => by rw [ite_eq_right hv, mul_zero], ite_eq_left rfl]
    _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton, card_digest, Nat.cast_pow, Nat.cast_ofNat]

/-- Every pair row reads two distinct coordinates, both exposed or none. -/
def PairsEven (known : Knowledge ι) : Prop :=
  ∀ bytes p, model.pair bytes = some p → p.left ≠ p.right ∧ (known p.left = none ↔ known p.right = none)

/-- With even pair rows, an input that is no exposed pair input has pair weight at most `2^-2D`. -/
theorem pairWeight_le (known : Knowledge ι) (heven : PairsEven model known) (bytes : D)
    (hka : knownAnswer model known bytes = none) :
    pairWeight model known bytes ≤ ((2 : ℝ≥0∞) ^ digestBits)⁻¹ * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
  cases hp : model.pair bytes with
  | none =>
      rw [pairWeight_none model known bytes hp]
      exact zero_le
  | some p =>
      rw [pairWeight_some model known bytes p hp]
      obtain ⟨hne, hboth⟩ := heven bytes p hp
      have hnk : ¬HiddenRows.PairKnown known p := by
        intro hk
        simp only [knownAnswer, hp, Option.bind_some, ite_eq_left hk] at hka
        cases hka
      by_cases hl : known p.left = none
      · exact pairChance_hidden known p hne hl (hboth.1 hl)
      · rw [pairChance_of_exposed known p hl (fun h => hl (hboth.2 h)) hnk]
        exact zero_le

/-- An outside read at an input of no pair row keeps the pair potential. -/
theorem pairPot_readOutside_plain (bytes : D) (state : DebtState D R ι) (h : model.pair bytes = none) :
    ∑' r, Pr{let x ← readOutside bytes state}[x = r] * pairPot model r.2 = pairPot model state := by
  refine OracleComp.tsum_prEvent_mul_of_const_on_support _ fun r hr => ?_
  rcases readOutside_support bytes state r hr with hsame | ⟨_, hstore⟩
  · rw [hsame]
  · rw [hstore, pairPot_store_plain model state bytes r.1 h]

/-- An ordinary query at an input of no pair row keeps the mean of the pair potential. -/
theorem pairPot_ordinary_plain (bytes : D) (state : DebtState D R ι) (h : model.pair bytes = none) :
    ∑' r, Pr{let x ← ordinaryStep model bytes state.known state}[x = r] * pairPot model r.2 =
      pairPot model state := by
  cases hp : model.parse bytes with
  | none =>
      rw [ordinaryStep_plain model bytes state.known state ⟨hp, h⟩]
      exact pairPot_readOutside_plain model bytes state h
  | some query =>
      cases hk : state.known (model.incoming query.1) with
      | none =>
          simp only [ordinaryStep, hp, hk]
          exact pairPot_readOutside_plain model bytes (state.record _) h
      | some canonical =>
          by_cases heq : query.2 = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq]
            rw [OracleComp.tsum_prEvent_map_mul]
            exact pairPot_sample model _ state
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq]
            exact pairPot_readOutside_plain model bytes state h

/-- With even pair rows, an ordinary query raises the mean of the pair potential by at most `2^-2D`. -/
theorem pairPot_ordinary_le (hrow : ∀ bytes, model.pair bytes ≠ none → model.parse bytes = none) (bytes : D)
    (state : DebtState D R ι) (heven : PairsEven model state.known) :
    ∑' r, Pr{let x ← ordinaryStep model bytes state.known state}[x = r] * pairPot model r.2 ≤
      pairPot model state + ((2 : ℝ≥0∞) ^ digestBits)⁻¹ * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
  by_cases hpair : model.pair bytes = none
  · rw [pairPot_ordinary_plain model bytes state hpair]
    exact le_self_add
  rw [ordinaryStep_unparsed model bytes state.known state (hrow bytes hpair)]
  cases hka : knownAnswer model state.known bytes with
  | some answer =>
      rw [unparsedStep_of_some model bytes _ state answer hka, OracleComp.tsum_prEvent_pure_mul]
      exact le_self_add
  | none =>
      rw [unparsedStep_of_none model bytes _ state hka]
      cases hc : state.cache bytes with
      | some u =>
          rw [readOutside_cached bytes state u hc, OracleComp.tsum_prEvent_pure_mul]
          exact le_self_add
      | none =>
          rw [readOutside_fresh bytes state hc, OracleComp.tsum_prEvent_map_mul]
          simp only [pairPot_store_fresh model state bytes _ hc]
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
          exact add_le_add le_rfl (pairWeight_le model state.known heven bytes hka)

/-! ### Exposed coordinates after an exposure -/

theorem expose_known_ne (s : DebtState D R ι) (c c' : ι) (v : Digest) (h : c' ≠ c) :
    (s.expose c v).known c' = s.known c' := by
  simp only [DebtState.expose, QueryCache.cacheQuery_of_ne _ _ h]

theorem expose_known_self (s : DebtState D R ι) (c : ι) (v : Digest) : (s.expose c v).known c = some v := by
  simp only [DebtState.expose, QueryCache.cacheQuery_self]

theorem expose_none_iff_of_known (s : DebtState D R ι) (c : ι) (v : Digest) (hc : s.known c ≠ none)
    (c' : ι) : (s.expose c v).known c' = none ↔ s.known c' = none := by
  by_cases h : c' = c
  · rw [h, expose_known_self]
    exact ⟨fun h' => absurd h' (Option.some_ne_none _), fun h' => absurd h' hc⟩
  · rw [expose_known_ne s c c' v h]

theorem expose_ne_none_iff (s : DebtState D R ι) (c : ι) (v : Digest) (c' : ι) :
    (s.expose c v).known c' ≠ none ↔ (s.known c' ≠ none ∨ c' = c) := by
  by_cases h : c' = c
  · rw [h, expose_known_self]
    exact ⟨fun _ => Or.inr rfl, fun _ => Option.some_ne_none _⟩
  · rw [expose_known_ne s c c' v h]
    exact ⟨Or.inl, fun h' => h'.resolve_right h⟩

end leanSphincs.Security.HiddenDebt
