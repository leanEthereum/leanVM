module

public import FORS.LazyRun.HonestRead
import all PolyFun.PFunctor.Handler.Instrumentation
public import FORS.LazyRun.PreparedEncodings
public import FORS.Scheme.RandomOracle

/-!
# Scan

In parts:

* Honest read from
* Replay
* Honest game
* Honest signer
* Prepared search
* Game h
* Honest coupling
* Survival weight
* Adv count game
* Until seed h
* Win value adv
* Seed elimination adv
* After signing
* Scan
-/

/-! ## Honest read from -/
@[expose] public section

/-! Honest reads from a prepared state. `HonestOk` asks every honest read of a computation, along
every answer, to be harmless; an honest search that stops at its first success then fails the
check at the trials past it, which no run from a prepared state reaches (the earlier trials are
answered from the initial cache and the search stops where it stopped when the cache was made).
`HonestOkFrom` asks less: at an honest read of a prepared raw input only the continuation of its
initial answer is constrained, the one answer the comparison gives from a prepared state
(`readOutside_cached`). `honestOkFrom_step` is what a potential's induction uses at an honest
step: the read is harmless, and every continuation the step can reach is again `HonestOkFrom`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestInputs H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- The answers a run from a prepared state can give a query: the initial answer at an honest read
of a prepared raw input, any answer otherwise. -/
def AllowedAnswer : (input : (SourceCostSpec D R ι H).Domain) → (SourceCostSpec D R ι H).Range input → Prop
  | .inr (.inr honest), value => ∀ output, initial (HonestInputs.toInput honest) = some output → value = output
  | .inl _, _ => True
  | .inr (.inl _), _ => True

/-- Every honest read the computation can reach from a prepared state stands for a harmless raw
input. -/
def HonestOkFrom {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next =>
      (∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestInputs.toInput honest)) ∧
        ∀ value, AllowedAnswer initial input value → next value)
    computation

omit [Fintype ι] [SampleableType R] in
theorem honestOkFrom_pure {α : Type} (value : α) :
    HonestOkFrom tg initial model (pure value : OracleComp (SourceCostSpec D R ι H) α) := trivial

omit [Fintype ι] [SampleableType R] in
theorem honestOkFrom_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    HonestOkFrom tg initial model (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      (∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestInputs.toInput honest)) ∧
        ∀ value, AllowedAnswer initial input value → HonestOkFrom tg initial model (next value) :=
  Iff.rfl

omit [Fintype ι] [SampleableType R] in
theorem honestOkFrom_bind {α β : Type} {first : OracleComp (SourceCostSpec D R ι H) α}
    {next : α → OracleComp (SourceCostSpec D R ι H) β} (hfirst : HonestOkFrom tg initial model first)
    (hnext : ∀ value, HonestOkFrom tg initial model (next value)) :
    HonestOkFrom tg initial model (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc, honestOkFrom_query_bind]
      obtain ⟨hin, hrest⟩ := (honestOkFrom_query_bind tg initial model input rest).1 hfirst
      exact ⟨hin, fun value hv => ih value (hrest value hv)⟩

omit [Fintype ι] [SampleableType R] in
/-- `HonestOk` asks more. -/
theorem honestOkFrom_of_honestOk {α : Type} {computation : OracleComp (SourceCostSpec D R ι H) α}
    (h : HonestOk tg initial model computation) : HonestOkFrom tg initial model computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestOkFrom_pure tg initial model value
  | query_bind input next ih =>
      obtain ⟨hin, hrest⟩ := (honestOk_query_bind tg initial model input next).1 h
      exact (honestOkFrom_query_bind tg initial model input next).2 ⟨hin, fun value _ => ih value (hrest value)⟩

omit [Fintype ι] [SampleableType R] in
/-- A query other than an honest read imposes nothing. -/
theorem honestOkFrom_query_of_ne (input : (SourceCostSpec D R ι H).Domain)
    (hinput : ∀ honest, input ≠ .inr (.inr honest)) :
    HonestOkFrom tg initial model
      (liftM ((SourceCostSpec D R ι H).query input) : OracleComp (SourceCostSpec D R ι H) _) :=
  honestOkFrom_of_honestOk tg initial model (honestOk_query_of_ne tg initial model input hinput)

omit [Fintype ι] [SampleableType R] in
theorem honestOkFrom_reveal (coordinate : ι) :
    HonestOkFrom tg initial model (reveal (H := H) (D := D) (R := R) coordinate) :=
  honestOkFrom_of_honestOk tg initial model (honestOk_reveal tg initial model coordinate)

omit [Fintype ι] [SampleableType R] in
/-- An honest read of a harmless raw input, then a continuation constrained at the answers a
prepared state allows. -/
theorem honestOkFrom_honestRead_bind {α : Type} (honest : H) (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (hgood : HonestGood tg initial model (HonestInputs.toInput honest))
    (hnext : ∀ value, (∀ output, initial (HonestInputs.toInput honest) = some output → value = output) →
      HonestOkFrom tg initial model (next value)) :
    HonestOkFrom tg initial model (honestRead (D := D) (R := R) (ι := ι) honest >>= next) := by
  unfold honestRead
  refine (honestOkFrom_query_bind tg initial model (.inr (.inr honest)) next).2
    ⟨fun honest' h => ?_, fun value hv => hnext value hv⟩
  cases h
  exact hgood

omit [Fintype ι] [SampleableType R] in
theorem honestOkFrom_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp (SourceCostSpec D R ι H) α),
      (∀ i, HonestOkFrom tg initial model (computation i)) →
        HonestOkFrom tg initial model (Concrete.sequenceFin computation)
  | 0, _, _ => honestOkFrom_pure tg initial model _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact honestOkFrom_bind tg initial model (h 0) fun _ =>
        honestOkFrom_bind tg initial model (honestOkFrom_sequenceFin (fun i : Fin n => computation i.succ)
          fun i => h i.succ) fun _ => honestOkFrom_pure tg initial model _

/-! ### The honest step from a prepared state -/

omit [Fintype ι] in
/-- **The honest case of a potential's induction.** From a prepared state, an honest read the
computation can reach is harmless, and every result of its comparison step leaves a continuation
that is again `HonestOkFrom`. -/
theorem honestOkFrom_step {α : Type} (honest : H) (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (state : DebtState D R ι) (hprepared : Prepared initial state)
    (h : HonestOkFrom tg initial model
      (liftM ((SourceCostSpec D R ι H).query (.inr (.inr honest))) >>= next)) :
    HonestGood tg initial model (HonestInputs.toInput honest) ∧
      ∀ result ∈ support (costStep model (.inr (.inr honest)) state),
        HonestOkFrom tg initial model (next result.1) := by
  obtain ⟨hin, hrest⟩ := (honestOkFrom_query_bind tg initial model (.inr (.inr honest)) next).1 h
  have hgood := hin honest rfl
  refine ⟨hgood, fun result hresult => hrest result.1 ?_⟩
  rw [costStep_honest_good tg initial model honest state hgood] at hresult
  intro output hout
  rw [readOutside_cached _ state output (hprepared _ output hout), support_pure,
    Set.mem_singleton_iff] at hresult
  rw [hresult]

end FORS.Security.HiddenDebt
end

/-! ## Replay -/
@[expose] public section

/-! Replaying a recorded hash computation: once every answer of a lazily sampled run is cached,
the interpreter returns the same result. Applied to the prepared encoding searches, a failed
final assembly happens only at an index whose prepared search failed. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- A lazily sampled run only grows its cache. -/
theorem randomOracle_run_grows [DecidableEq D] {α : Type} (c : OracleComp (D →ₒ R) α) :
    ∀ (cache0 : QueryCache (D →ₒ R)), ∀ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) c).run cache0),
      ∀ x v, cache0 x = some v → r.2 x = some v := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro cache0 r hr x v hx
      rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]; exact hx
  | query_bind t next ih =>
      intro cache0 r hr x v hx
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind] at hr
      obtain ⟨a, ha, hr⟩ := Set.mem_iUnion₂.1 hr
      change a ∈ support ((randomOracle (spec := D →ₒ R) t).run cache0) at ha
      cases hc : cache0 t with
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact ih u cache0 r hr x v hx
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, support_map] at ha
          obtain ⟨u, _, rfl⟩ := ha
          refine ih u _ r hr x v ?_
          by_cases hxt : x = t
          · subst hxt; rw [hc] at hx; cases hx
          · show (cache0.cacheQuery t u) x = some v
            rw [QueryCache.cacheQuery_of_ne _ _ hxt]; exact hx

omit [Fintype ι] in
/-- **Replay.** The interpreter returns the recorded result once all answers are cached. -/
theorem interp_liftHash_replay [DecidableEq D] {α : Type} (c : OracleComp (D →ₒ R) α)
    (hrow : c.IsQueryBoundP (fun x => model.parse x ≠ none) 0) :
    ∀ (cache0 : QueryCache (D →ₒ R)), ∀ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) c).run cache0),
      ∀ budget (s : DebtState D R ι), (∀ x v, r.2 x = some v → s.cache x = some v) →
        ∀ out ∈ support (interp tg initial model (liftM c : OracleComp (SourceCostSpec D R ι) α) budget s),
          ∀ v, out.1.1 = some v → v = r.1 := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro cache0 r hr budget s _ out hout v hv
      rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [liftM_pure, interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout] at hv
      cases hv
      rw [hr]
  | query_bind t next ih =>
      intro cache0 r hr budget s hcache out hout v hv
      rw [isQueryBoundP_query_bind_iff] at hrow
      have hparse : model.parse t = none := by
        rcases hrow.1 with h | h
        · exact Classical.not_not.mp h
        · exact absurd h (lt_irrefl 0)
      have hnext : ∀ u, (next u).IsQueryBoundP (fun x => model.parse x ≠ none) 0 := by
        intro u
        have := hrow.2 u
        split_ifs at this with hq
        · exact absurd hparse hq
        · exact this
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind] at hr
      obtain ⟨a, ha, hr⟩ := Set.mem_iUnion₂.1 hr
      change a ∈ support ((randomOracle (spec := D →ₒ R) t).run cache0) at ha
      -- the answer and the cache after the query
      have hans : a.2 t = some a.1 := by
        cases hc : cache0 t with
        | some u =>
            rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at ha
            subst ha; exact hc
        | none =>
            rw [QueryImpl.withCaching_run_none _ hc, support_map] at ha
            obtain ⟨u, _, rfl⟩ := ha
            simp
      have hst : s.cache t = some a.1 := hcache t a.1 (randomOracle_run_grows (next a.1) a.2 r hr t a.1 hans)
      rw [liftM_bind] at hout
      change out ∈ support (interp tg initial model
        (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl t)))) >>= fun u =>
          (liftM (next u) : OracleComp (SourceCostSpec D R ι) α)) budget s) at hout
      rw [interp_ordinary] at hout
      split_ifs at hout with h1
      · rw [ordinaryStep, hparse] at hout
        simp only at hout
        rw [readOutside_cached t s a.1 hst, pure_bind, support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih a.1 (hnext a.1) a.2 r hr (budget - 1) s hcache o ho v hv
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hv
        cases hv

/-- Every part of a recorded sequence was recorded from some cache, inside the final cache. -/
theorem sequenceFin_parts [DecidableEq D] {α : Type} :
    ∀ {n : ℕ} (f : Fin n → OracleComp (D →ₒ R) α) (cache0 : QueryCache (D →ₒ R)),
      ∀ res ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) (Concrete.sequenceFin f)).run cache0),
        ∀ i, ∃ c0, ∃ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) (f i)).run c0),
          r.1 = res.1 i ∧ ∀ x v, r.2 x = some v → res.2 x = some v
  | 0, f, _, res, _, i => i.elim0
  | n + 1, f, cache0, res, hres, i => by
      unfold Concrete.sequenceFin at hres
      simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨h, hh, t, ht, rfl⟩ := hres
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨cache0, h, hh, rfl, fun x v hx => randomOracle_run_grows _ _ t ht x v hx⟩
      · obtain ⟨c0, r, hr, h1, h2⟩ := sequenceFin_parts (fun j : Fin n => f j.succ) h.2 t ht j
        exact ⟨c0, r, hr, h1, h2⟩

/-- A recorded run keeps the cache at inputs it never queries. -/
theorem randomOracle_run_avoid [DecidableEq D] {P : D → Prop} [DecidablePred P] {α : Type}
    (c : OracleComp (D →ₒ R) α) (h : c.IsQueryBoundP P 0) :
    ∀ (cache0 : QueryCache (D →ₒ R)), ∀ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) c).run cache0),
      ∀ x, P x → r.2 x = cache0 x := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro cache0 r hr x _
      rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]
  | query_bind t next ih =>
      intro cache0 r hr x hx
      rw [isQueryBoundP_query_bind_iff] at h
      have ht : ¬P t := by
        rcases h.1 with h1 | h1
        · exact h1
        · exact absurd h1 (lt_irrefl 0)
      have hnext : ∀ u, (next u).IsQueryBoundP P 0 := by
        intro u
        have := h.2 u
        simpa [ht] using this
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind] at hr
      obtain ⟨a, ha, hr⟩ := Set.mem_iUnion₂.1 hr
      change a ∈ support ((randomOracle (spec := D →ₒ R) t).run cache0) at ha
      have hxt : x ≠ t := fun e => ht (e ▸ hx)
      cases hc : cache0 t with
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact ih u (hnext u) cache0 r hr x hx
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, support_map] at ha
          obtain ⟨u, _, rfl⟩ := ha
          rw [ih u (hnext u) _ r hr x hx]
          show (cache0.cacheQuery t u) x = cache0 x
          rw [QueryCache.cacheQuery_of_ne _ _ hxt]

/-- One component of a recorded sequence fails with at most the bound of one run, provided an
invariant of the cache is kept by the other components. -/
theorem sequenceFin_prob [DecidableEq D] {α : Type} (Inv : QueryCache (D →ₒ R) → Prop) (bad : α → Prop)
    (B : ℝ≥0∞) :
    ∀ {n : ℕ} (f : Fin n → OracleComp (D →ₒ R) α) (i : Fin n),
      (∀ j, j ≠ i → ∀ c, Inv c → ∀ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) (f j)).run c), Inv r.2) →
      (∀ c, Inv c → Pr{let r ← (simulateQ (randomOracle (spec := D →ₒ R)) (f i)).run c}[bad r.1] ≤ B) →
      ∀ c0, Inv c0 → Pr{let res ← (simulateQ (randomOracle (spec := D →ₒ R)) (Concrete.sequenceFin f)).run c0}[bad (res.1 i)] ≤ B
  | 0, _, i, _, _, _, _ => i.elim0
  | n + 1, f, i, hkeep, hone, c0, hc0 => by
      unfold Concrete.sequenceFin
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine Fin.cases ?_ (fun j => ?_) i hkeep hone
      · intro _ hone0
        calc _ ≤ ∑' a, Pr{let x ← (simulateQ (randomOracle (spec := D →ₒ R)) (f 0)).run c0}[x = a] *
              (if bad a.1 then 1 else 0) := by
              refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
              split_ifs with hb
              · exact (prEvent_le_one _)
              · refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun res hres hbad => hb ?_)
                rw [support_bind] at hres
                obtain ⟨t, _, ht⟩ := Set.mem_iUnion₂.1 hres
                rw [support_pure, Set.mem_singleton_iff] at ht
                rw [ht] at hbad
                exact hbad
          _ = Pr{let r ← (simulateQ (randomOracle (spec := D →ₒ R)) (f 0)).run c0}[bad r.1] := by
              rw [OracleComp.prEvent_eq_tsum_ite]
              refine tsum_congr fun a => ?_
              split_ifs <;> simp
          _ ≤ B := hone0 c0 hc0
      · intro hkeep' hone'
        calc _ ≤ ∑' a, Pr{let x ← (simulateQ (randomOracle (spec := D →ₒ R)) (f 0)).run c0}[x = a] * B := by
              refine tsum_le_tsum fun a => ?_
              by_cases ha : a ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) (f 0)).run c0)
              · refine mul_le_mul_right ?_ _
                have hinv := hkeep' 0 (Fin.succ_ne_zero j).symm c0 hc0 a ha
                have h := sequenceFin_prob Inv bad B (fun j' : Fin n => f j'.succ) j
                  (fun j' hj' c hc r hr => hkeep' j'.succ (fun e => hj' (Fin.succ_injective _ e)) c hc r hr)
                  hone' a.2 hinv
                refine le_trans (le_of_eq ?_) h
                rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
                refine tsum_congr fun t => ?_
                rw [prEvent_pure]
                simp only [Fin.cases_succ]
                split_ifs <;> simp
              · rw [(prEvent_eq_zero_of_not_mem_support _) ha, zero_mul, zero_mul]
          _ ≤ B := by
              rw [ENNReal.tsum_mul_right]
              exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end FORS.Security.HiddenDebt
end

/-! ## Honest game -/
@[expose] public section

section

/-! The graph-reveal signer with honest reads: the signer's hash computations (its WOTS+C counter
searches, the message digest and the landing call) are honest reads of the cost interface, free and
unrecorded, and its honest-work ticks are gone. Key generation's tick, the coordinate reveals and
the adversary's and the verifier's raw queries keep their cost. On a fixed answer function the
signer's answer is the counted signer's (`assembled`), at the cost of its reveals only
(`fixed_finishCostSource`). -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph
attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  Seeded.finishSign digestAttemptLimit sequenceFin

/-- The cost interface with honest reads of raw hash inputs. -/
abbrev CostSpecH := HiddenCost.SourceCostSpec HashInput HashOutput Coordinate HashInput

/-- A hash query as an honest read. -/
noncomputable def honestHash : QueryImpl HashSpec (OracleComp CostSpecH) := fun bytes =>
  HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) bytes

/-- A hash computation run through honest reads. -/
noncomputable def liftHonest {α : Type} (computation : OracleComp HashSpec α) : OracleComp CostSpecH α :=
  simulateQ honestHash computation

/-- A hash query as a raw (charged, recorded) query. `liftM` from `HashSpec` into `CostSpecH` is NOT
this: it lands on the honest summand (both summands have the oracle type `HashInput →ₒ HashOutput`),
so a charged hash computation must be lifted with `liftRawH`. -/
def rawHashH : QueryImpl HashSpec (OracleComp CostSpecH) := fun bytes =>
  liftM (CostSpecH.query (.inl (.inr (.inl bytes))))

/-- A hash computation with every read raw (charged). -/
noncomputable def liftRawH {α : Type} (computation : OracleComp HashSpec α) : OracleComp CostSpecH α :=
  simulateQ rawHashH computation

theorem liftRawH_pure {α : Type} (a : α) : liftRawH (pure a : OracleComp HashSpec α) = pure a := by
  simp [liftRawH]

theorem liftRawH_query_bind {α : Type} (q : HashInput) (rest : HashOutput → OracleComp HashSpec α) :
    liftRawH ((liftM (HashSpec.query q) : OracleComp HashSpec HashOutput) >>= rest) =
      liftM (CostSpecH.query (.inl (.inr (.inl q)))) >>= fun v => liftRawH (rest v) := by
  unfold liftRawH
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

/-- The cost interface's answers with a fixed answer function, honest reads answered as the raw
query they stand for. -/
noncomputable def fixedCostAnswer (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl CostSpecH PMF
  | .inl request => fixedSource f table request
  | .inr (.inl _) => PMF.pure ()
  | .inr (.inr honest) => fixedSource f table (.inr (.inl honest))

noncomputable def fixedCostSource (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl CostSpecH (AddWriterT Nat PMF) :=
  QueryImpl.withAddCost (spec := CostSpecH) (fixedCostAnswer f table) HiddenCost.sourceCost

theorem fixedCostSourceH_honestRead (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (bytes : HashInput) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) bytes) =
      pure (f bytes) := by
  rw [HiddenCost.honestRead, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, fixedCostAnswer, QueryImpl.withAddCost, QueryImpl.withCost,
    HiddenCost.sourceCost, fixedSource, fixedView]
  change (fun a => (a, (1 : Multiplicative Nat))) <$> PMF.pure (f bytes) = _
  simp only [← PMF.monad_pure_eq_pure, map_pure]

/-- An honest hash computation on a fixed answer function: its value, at no cost. -/
theorem fixedCostSourceH_liftHonest (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedCostSource f table) (liftHonest computation) =
      pure (evalWithAnswerFn f computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftHonest, simulateQ_pure, evalWithAnswerFn_pure]
  | query_bind input next ih =>
      simp only [liftHonest] at ih ⊢
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
        id_map]
      simp only [honestHash, fixedCostSourceH_honestRead, pure_bind, ih, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query]

theorem fixedCostSourceH_reveal (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (coordinate : Coordinate) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput) coordinate) =
      pure (table coordinate) := by
  rw [HiddenCost.reveal, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, fixedCostAnswer, QueryImpl.withAddCost, QueryImpl.withCost,
    HiddenCost.sourceCost, fixedSource, fixedView]
  change (fun a => (a, (1 : Multiplicative Nat))) <$> PMF.pure (table coordinate) = _
  simp only [← PMF.monad_pure_eq_pure, map_pure]

theorem fixedCostSourceH_sequenceFin_pure (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} {n : Nat} (computation : Fin n → OracleComp CostSpecH α) (values : Fin n → α)
    (h : ∀ i, simulateQ (fixedCostSource f table) (computation i) = pure (values i)) :
    simulateQ (fixedCostSource f table) (sequenceFin computation) = pure values := by
  induction n with
  | zero =>
      simp only [sequenceFin, simulateQ_pure]
      congr 1
      funext index
      exact index.elim0
  | succ n ih =>
      simp only [sequenceFin, simulateQ_bind, h 0, pure_bind, simulateQ_pure,
        ih (fun index => computation index.succ) (fun index => values index.succ) (fun i => h i.succ)]
      congr 1
      funext index
      cases index using Fin.cases <;> rfl

theorem fixedCostSourceH_sequence_reveal (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {n : Nat} (which : Fin n → Coordinate) :
    simulateQ (fixedCostSource f table) (sequenceFin fun index =>
      HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput) (which index)) =
      pure (fun index => table (which index)) :=
  fixedCostSourceH_sequenceFin_pure f table _ _ fun i => fixedCostSourceH_reveal f table (which i)

/-- Sequencing honest computations of fixed results. -/
theorem fixedCostSourceH_sequenceDep_pure (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    ∀ {n : Nat} {α : Fin n → Type} (computation : (i : Fin n) → OracleComp CostSpecH (Option (α i)))
      (results : (i : Fin n) → Option (α i)),
      (∀ i, simulateQ (fixedCostSource f table) (computation i) = pure (results i)) →
      simulateQ (fixedCostSource f table) (sequenceDep computation) =
        pure (Completeness.allSome results)
  | 0, _, _, _, _ => by
      simp only [sequenceDep, simulateQ_pure, Completeness.allSome]
      rw [dite_eq_left (fun i => Fin.elim0 i)]
      congr 2
      funext i
      exact i.elim0
  | n + 1, α, computation, results, h => by
      have ih := fixedCostSourceH_sequenceDep_pure f table (α := fun i => α i.castSucc)
        (fun i => computation i.castSucc) (fun i => results i.castSucc) (fun i => h i.castSucc)
      rw [sequenceDep, simulateQ_bind, h (Fin.last _)]
      cases hhead : results (Fin.last _) with
      | none =>
          simp only [pure_bind, simulateQ_pure]
          congr 1
          unfold Completeness.allSome
          rw [dite_eq_right (fun hall => by simpa [hhead] using hall (Fin.last _))]
      | some head =>
          simp only [pure_bind, simulateQ_bind, ih]
          by_cases hall : ∀ i : Fin n, (results i.castSucc).isSome
          · have hsome : Completeness.allSome (fun i : Fin n => results i.castSucc) =
                some fun i => (results i.castSucc).get (hall i) := dite_eq_left hall
            have hall' : ∀ i : Fin (n + 1), (results i).isSome := by
              intro i
              refine Fin.lastCases ?_ (fun j => hall j) i
              simp [hhead]
            have hsome' : Completeness.allSome results = some fun i => (results i).get (hall' i) :=
              dite_eq_left hall'
            simp only [hsome, hsome', simulateQ_pure]
            congr 2
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hhead]
            · simp
          · have hnone : Completeness.allSome (fun i : Fin n => results i.castSucc) = none :=
              dite_eq_right hall
            have hnone' : Completeness.allSome results = none :=
              dite_eq_right (fun hall' => hall fun i => hall' i.castSucc)
            simp only [hnone, hnone', simulateQ_pure]

/-- One tree's opening with honest reads (the same reveals). -/
noncomputable def treeCostSourceH (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OracleComp CostSpecH TreeOpening := do
  let values ← sequenceFin fun k : Fin 2 =>
    HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput) (.fors index κ leaf k)
  return ⟨values 0, data.forsPath index κ leaf⟩

theorem fixed_forsCostSource (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) (data : PublicData)
    (index : Index) (leaves : FTree → FLeaf) :
    simulateQ (fixedCostSource f table) (sequenceFin fun κ => treeCostSourceH data index κ (leaves κ)) =
      pure (assembledFors data table index leaves) := by
  apply fixedCostSourceH_sequenceFin_pure
  intro κ
  rw [treeCostSourceH, simulateQ_bind, fixedCostSourceH_sequence_reveal, pure_bind, simulateQ_pure]
  rfl

/-- One layer's WOTS+C counter search, as honest reads (no tick). -/
noncomputable def layerCostSearchH (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : OracleComp CostSpecH (Option (Counter × Encoding)) :=
  liftHonest (layerSearch parameter data index lay)

/-- The signer after landing, its hash computations as honest reads. -/
noncomputable def finishCostSourceH (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) : OracleComp CostSpecH (Option Signature) := do
  let digest ← liftHonest (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  let index := digestIndex digest
  let some found ← sequenceDep (α := fun _ => Counter × Encoding) (layerCostSearchH parameter data index)
    | return none
  let values ← sequenceFin fun lay : Layer => sequenceFin fun chain =>
    HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput)
      (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))
  let opening ← sequenceFin fun κ => treeCostSourceH data index κ (digestLeaves digest κ)
  return some ⟨randomness, opening, layerSignatures data index found values⟩

/-- **The honest signer after landing, on a fixed answer function**: the counted signer's
signature (`fixed_finishCostSource`), at no cost. -/
theorem fixed_finishCostSource (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message) (randomness : Randomness) :
    simulateQ (fixedCostSource f table) (finishCostSourceH parameter data message randomness) =
      pure (assembled f parameter data table message randomness) := by
  have hlayers : simulateQ (fixedCostSource f table)
      (sequenceDep (α := fun _ => Counter × Encoding) (layerCostSearchH parameter data
        (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
          OracleComp HashSpec MessageDigest))))) =
      pure (assembledEncodings f parameter data (digestIndex (evalWithAnswerFn f
        (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest)))) := by
    apply fixedCostSourceH_sequenceDep_pure
    intro lay
    rw [layerCostSearchH, fixedCostSourceH_liftHonest]
    simp only [layerSearch, ReferenceChoice.eval_search]
  simp only [finishCostSourceH, simulateQ_bind, fixedCostSourceH_liftHonest, pure_bind, hlayers,
    assembled]
  cases hs : assembledEncodings f parameter data (digestIndex (evalWithAnswerFn f
      (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest))) with
  | none => simp only [simulateQ_pure, Option.map_none]
  | some found =>
      rw [simulateQ_bind, fixedCostSourceH_sequenceFin_pure f table _ _
        (fun lay => fixedCostSourceH_sequence_reveal f table _), pure_bind, simulateQ_bind,
        fixed_forsCostSource, pure_bind, simulateQ_pure]
      rfl

/-- The scan from a start with a step, the landing calls as honest reads. -/
noncomputable def signCostSourceLoopH (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) : Nat → Randomness → OracleComp CostSpecH (Option Signature)
  | 0, _ => pure none
  | attempts + 1, randomness => do
      let first ← liftHonest (messageDigestCall parameter data.root message randomness firstCall :
        OracleComp HashSpec HashOutput)
      if Landed parameter (blockIndex first) then
        finishCostSourceH parameter data message randomness
      else signCostSourceLoopH parameter data message step attempts (randomness + step)

/-- The honest signer: one uniform start, then the scan with the message's step. -/
noncomputable def signCostSourceH (parameter : PublicParameter) (data : PublicData)
    (message : Message) : OracleComp CostSpecH (Option Signature) := do
  let start ← liftM ($ᵗ Randomness : ProbComp Randomness)
  signCostSourceLoopH parameter data message (data.step message) digestAttemptLimit start

/-- The adversary's queries as raw (charged) queries of the honest interface. -/
def ordinaryCostSourceH : QueryImpl OracleWorld (OracleComp CostSpecH)
  | .inl request => liftM (CostSpecH.query (.inl (.inl request)))
  | .inr request => liftM (CostSpecH.query (.inl (.inr (.inl request))))

noncomputable def costInteractionH (parameter : PublicParameter) (data : PublicData) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp CostSpecH)) :=
  QueryImpl.add (ordinaryCostSourceH.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpecH)))
    (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
      (fun message => signCostSourceH parameter data message))

/-- The game after key generation: the adversary's and the verifier's queries charged, the
signer's honest. -/
noncomputable def costRest (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp CostSpecH Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteractionH parameter data) (adversary.main pk)).run
  let verified ← liftRawH (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The honest-reading game: key generation's cost as a tick, then `costRest`. -/
noncomputable def costGame (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp CostSpecH Bool := do
  HiddenCost.tick (H := HashInput) keygenHashCost
  costRest parameter data adversary

theorem fixedCostSourceH_ordinary (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (request : OracleWorld.Domain) :
    simulateQ (fixedCostSource f table) (ordinaryCostSourceH request) = fixedWorldCost f request := by
  cases request <;> rw [ordinaryCostSourceH, simulateQ_spec_query] <;>
    simp only [fixedCostSource, fixedWorldCost, QueryImpl.withAddCost_apply] <;> rfl

/-- A raw-lifted hash computation on a fixed answer function: its value at one cost per call. -/
theorem fixedCostSourceH_liftRawH (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedCostSource f table) (liftRawH computation) =
      simulateQ (fixedWorldCost f) (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftRawH, liftM_pure, simulateQ_pure]
  | query_bind input next ih =>
      simp only [liftRawH] at ih
      simp only [liftRawH, liftM_bind, simulateQ_bind, simulateQ_spec_query, ih]
      rfl

end FORS.Security.GraphView

end
end

/-! ## Honest signer -/
@[expose] public section

section

/-! The honest signer's reads are harmless from a prepared state (`honestOkFrom_signCostSourceH`):
its message-digest calls read message-digest inputs, and its WOTS+C counter searches read only
trials the initial cache answers, stopping where the cache's answers stop them (`SearchCached`).
The trials past a search's first success are neither prepared nor untargeted, so the signer is
not `HonestOk`; no run from a prepared state reaches them, which `HonestOkFrom` accounts for. -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph HiddenDebt HiddenCost
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

/-! ### Reads of a hash computation from a prepared state -/

/-- Every query of a hash computation a run from `initial` can reach satisfies `good`: at a cached
input only the cached answer's continuation counts. -/
def ReadsFrom (good : HashInput → Prop) (initial : QueryCache HashSpec) {α : Type}
    (computation : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next =>
      good input ∧ ∀ value : HashOutput, (∀ output, initial input = some output → value = output) → next value)
    computation

theorem readsFrom_pure (good : HashInput → Prop) (initial : QueryCache HashSpec) {α : Type} (value : α) :
    ReadsFrom good initial (pure value : OracleComp HashSpec α) := trivial

theorem readsFrom_query_bind (good : HashInput → Prop) (initial : QueryCache HashSpec) {α : Type}
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) :
    ReadsFrom good initial (liftM (HashSpec.query input) >>= next) ↔
      good input ∧ ∀ value, (∀ output, initial input = some output → value = output) →
        ReadsFrom good initial (next value) :=
  Iff.rfl

theorem readsFrom_bind (good : HashInput → Prop) (initial : QueryCache HashSpec) {α β : Type}
    {first : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (hfirst : ReadsFrom good initial first) (hnext : ∀ value, ReadsFrom good initial (next value)) :
    ReadsFrom good initial (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc]
      obtain ⟨hin, hrest⟩ := (readsFrom_query_bind good initial input rest).1 hfirst
      exact (readsFrom_query_bind good initial input _).2 ⟨hin, fun value hv => ih value (hrest value hv)⟩

theorem readsFrom_sequenceFin (good : HashInput → Prop) (initial : QueryCache HashSpec) {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp HashSpec α),
      (∀ i, ReadsFrom good initial (computation i)) → ReadsFrom good initial (sequenceFin computation)
  | 0, _, _ => readsFrom_pure good initial _
  | n + 1, computation, h => by
      unfold sequenceFin
      exact readsFrom_bind good initial (h 0) fun _ =>
        readsFrom_bind good initial (readsFrom_sequenceFin good initial (fun i : Fin n => computation i.succ)
          fun i => h i.succ) fun _ => readsFrom_pure good initial _

/-- An oracle hash of a good input, then a continuation constrained at the allowed answers. -/
theorem readsFrom_oracleHash_bind (good : HashInput → Prop) (initial : QueryCache HashSpec) {α : Type}
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) (hgood : good input)
    (hnext : ∀ value, (∀ output, initial input = some output → value = output) →
      ReadsFrom good initial (next value)) :
    ReadsFrom good initial ((oracleHash input : OracleComp HashSpec HashOutput) >>= next) :=
  (readsFrom_query_bind good initial input next).2 ⟨hgood, hnext⟩

variable (tg : HiddenDebt.Targeting HashInput HashOutput Coordinate) (initial : QueryCache HashSpec)
  {A : Type} (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- **A hash computation run through honest reads** is `HonestOkFrom` when every input it can
reach from `initial` is harmless. -/
theorem honestOkFrom_liftHonest {α : Type} (computation : OracleComp HashSpec α)
    (h : ReadsFrom (HonestGood tg initial model) initial computation) :
    HonestOkFrom tg initial model (liftHonest computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestOkFrom_pure tg initial model value
  | query_bind input next ih =>
      obtain ⟨hin, hrest⟩ := (readsFrom_query_bind _ initial input next).1 h
      have hlift : liftHonest (liftM (HashSpec.query input) >>= next) =
          HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) input >>=
            fun value => liftHonest (next value) := by
        simp only [liftHonest, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map, honestHash]
      rw [hlift]
      exact honestOkFrom_honestRead_bind tg initial model input _ hin fun value hv => ih value (hrest value hv)

/-! ### The signer's reads -/

/-- A message-digest call reads one message-digest input. -/
theorem readsFrom_messageDigestCall (good : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, good (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness)
    (call : DigestCall) :
    ReadsFrom good initial (messageDigestCall parameter root message randomness call : OracleComp HashSpec HashOutput) := by
  rw [messageDigestCall, ← bind_pure (oracleHash _)]
  exact readsFrom_oracleHash_bind good initial _ _ (hmsg _ _ _ _ _) fun _ _ => readsFrom_pure good initial _

theorem readsFrom_messageDigest (good : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, good (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    ReadsFrom good initial (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest) := by
  rw [messageDigest]
  exact readsFrom_bind good initial (readsFrom_sequenceFin good initial _ fun call =>
    readsFrom_messageDigestCall initial good hmsg parameter root message randomness call)
    fun _ => readsFrom_pure good initial _

/-- The raw input of trial `start` of a key's WOTS+C counter search. -/
def trialInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (start : ℕ) : HashInput :=
  tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 (BitVec.ofNat counterBits start))

/-- The trials a key's counter search makes from `start`, answered by `cache`, are all cached:
each trial is, and the search goes on only past a trial whose cached answer encodes nothing. -/
def SearchCached (cache : QueryCache HashSpec) (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) : ℕ → ℕ → Prop
  | 0, _ => True
  | attempts + 1, start => ∃ output, cache (trialInput parameter lay tree leaf message start) = some output ∧
      (TargetSum.decodeDigest (truncateHash output) = none →
        SearchCached cache parameter lay tree leaf message attempts (start + 1))

theorem searchCached_mono {cache cache' : QueryCache HashSpec}
    (hext : ∀ input output, cache input = some output → cache' input = some output)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ attempts start, SearchCached cache parameter lay tree leaf message attempts start →
      SearchCached cache' parameter lay tree leaf message attempts start
  | 0, _, _ => trivial
  | attempts + 1, start, ⟨output, hout, hnext⟩ =>
      ⟨output, hext _ _ hout, fun hnone =>
        searchCached_mono hext parameter lay tree leaf message attempts (start + 1) (hnext hnone)⟩

/-- A counter search whose trials are cached reads only harmless inputs: cached and unparsed. -/
theorem readsFrom_search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput)
    (hparse : ∀ start, model.parse (trialInput parameter lay tree leaf message start) = none) :
    ∀ attempts start, SearchCached initial parameter lay tree leaf message attempts start →
      ReadsFrom (HonestGood tg initial model) initial
        (ReferenceChoice.search parameter lay tree leaf message attempts start)
  | 0, _, _ => by
      rw [ReferenceChoice.search]
      exact readsFrom_pure _ initial _
  | attempts + 1, start, ⟨output, hout, hnext⟩ => by
      rw [ReferenceChoice.search, encode, tweakableHash, bind_assoc, bind_assoc]
      refine readsFrom_oracleHash_bind _ initial _ _ ⟨hparse start, Or.inl ?_⟩ fun value hv => ?_
      · change initial (trialInput parameter lay tree leaf message start) ≠ none
        rw [hout]
        exact Option.some_ne_none _
      · rw [hv output hout, pure_bind, pure_bind]
        cases hdec : TargetSum.decodeDigest (truncateHash output) with
        | none =>
            exact readsFrom_search parameter lay tree leaf message hparse attempts (start + 1) (hnext hdec)
        | some encoding => exact readsFrom_pure _ initial _

/-! ### The honest signer -/

theorem honestOkFrom_liftCoins {α : Type} (computation : ProbComp α) :
    HonestOkFrom tg initial model (liftM computation : OracleComp CostSpecH α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestOkFrom_pure tg initial model value
  | query_bind draw rest ih =>
      rw [liftM_bind]
      exact (honestOkFrom_query_bind tg initial model (.inl (.inl draw)) _).2
        ⟨fun _ h => (by cases h), fun value _ => ih value⟩

theorem honestOkFrom_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type} (computation : (i : Fin n) → OracleComp CostSpecH (Option (α i))),
      (∀ i, HonestOkFrom tg initial model (computation i)) →
        HonestOkFrom tg initial model (sequenceDep computation)
  | 0, _, _, _ => honestOkFrom_pure tg initial model _
  | n + 1, α, computation, h => by
      rw [sequenceDep]
      refine honestOkFrom_bind tg initial model (h (Fin.last n)) fun last => ?_
      cases last with
      | none => exact honestOkFrom_pure tg initial model _
      | some last =>
          refine honestOkFrom_bind tg initial model
            (honestOkFrom_sequenceDep (α := fun i => α i.castSucc) (fun i => computation i.castSucc)
              fun i => h i.castSucc) fun init => ?_
          cases init with
          | none => exact honestOkFrom_pure tg initial model _
          | some init => exact honestOkFrom_pure tg initial model _

/-- The harmless inputs the signer reads: message-digest inputs, and the cached, unparsed trials
of every key's counter search on its public message. -/
structure SignerReadsGood (parameter : PublicParameter) (data : PublicData) : Prop where
  digest : ∀ parameter' root message randomness call,
    HonestGood tg initial model (messageDigestInput parameter' root message randomness call)
  trialParse : ∀ lay tree leaf message start, model.parse (trialInput parameter lay tree leaf message start) = none
  searched : ∀ lay tree leaf, SearchCached initial parameter lay tree leaf (data.keyMessage lay tree leaf)
    encodingAttemptLimit 0

theorem honestOkFrom_finishCostSourceH (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood tg initial model parameter data) (message : Message) (randomness : Randomness) :
    HonestOkFrom tg initial model (finishCostSourceH parameter data message randomness) := by
  rw [finishCostSourceH]
  refine honestOkFrom_bind tg initial model (honestOkFrom_liftHonest tg initial model _
    (readsFrom_messageDigest initial _ hgood.digest parameter data.root message randomness)) fun digest => ?_
  refine honestOkFrom_bind tg initial model (honestOkFrom_sequenceDep tg initial model _ fun lay =>
    honestOkFrom_liftHonest tg initial model _ (readsFrom_search tg initial model parameter lay _ _ _
      (hgood.trialParse lay _ _ _) _ _ (hgood.searched lay _ _))) fun found => ?_
  cases found with
  | none => exact honestOkFrom_pure tg initial model _
  | some found =>
      refine honestOkFrom_bind tg initial model (honestOkFrom_sequenceFin tg initial model _ fun lay =>
        honestOkFrom_sequenceFin tg initial model _ fun chain => honestOkFrom_reveal tg initial model _)
        fun values => ?_
      refine honestOkFrom_bind tg initial model (honestOkFrom_sequenceFin tg initial model _ fun κ => ?_)
        fun _ => honestOkFrom_pure tg initial model _
      rw [treeCostSourceH]
      exact honestOkFrom_bind tg initial model (honestOkFrom_sequenceFin tg initial model _ fun _ =>
        honestOkFrom_reveal tg initial model _) fun _ => honestOkFrom_pure tg initial model _

theorem honestOkFrom_signCostSourceLoopH (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood tg initial model parameter data) (message : Message) (step : Randomness) :
    ∀ attempts randomness,
      HonestOkFrom tg initial model (signCostSourceLoopH parameter data message step attempts randomness)
  | 0, _ => by
      rw [signCostSourceLoopH]
      exact honestOkFrom_pure tg initial model _
  | attempts + 1, randomness => by
      rw [signCostSourceLoopH]
      refine honestOkFrom_bind tg initial model (honestOkFrom_liftHonest tg initial model _
        (readsFrom_messageDigestCall initial _ hgood.digest parameter data.root message randomness firstCall))
        fun first => ?_
      split
      · exact honestOkFrom_finishCostSourceH tg initial model parameter data hgood message randomness
      · exact honestOkFrom_signCostSourceLoopH parameter data hgood message step attempts (randomness + step)

/-- **The honest signer's reads are harmless from a prepared state.** -/
theorem honestOkFrom_signCostSourceH (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood tg initial model parameter data) (message : Message) :
    HonestOkFrom tg initial model (signCostSourceH parameter data message) := by
  rw [signCostSourceH]
  exact honestOkFrom_bind tg initial model (honestOkFrom_liftCoins tg initial model _) fun start =>
    honestOkFrom_signCostSourceLoopH tg initial model parameter data hgood message _ _ start

end FORS.Security.GraphView

end
end

/-! ## Prepared search -/
@[expose] public section

section

/-! The preparation's cache covers every key's counter search (`searchCached_preparation`): a
lazily sampled search caches each trial it makes and goes on only past a trial that encodes
nothing, and the later searches only grow the cache. With it the honest signer's searches read
only prepared trials (`SignerReadsGood.searched`). -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph HiddenDebt HiddenBridge
attribute [local irreducible] encodingAttemptLimit

/-- A lazily sampled query caches its answer. -/
theorem randomOracle_query_cached (input : HashInput) (cache0 : QueryCache HashSpec)
    (first : HashOutput × QueryCache HashSpec)
    (hfirst : first ∈ support ((simulateQ randomOracle (liftM (HashSpec.query input) :
      OracleComp HashSpec HashOutput)).run cache0)) :
    first.2 input = some first.1 := by
  rw [simulateQ_spec_query] at hfirst
  change first ∈ support ((randomOracle (spec := HashSpec) input).run cache0) at hfirst
  cases hc : cache0 input with
  | some u =>
      rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hfirst
      subst hfirst
      exact hc
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at hfirst
      obtain ⟨u, _, rfl⟩ := hfirst
      exact QueryCache.cacheQuery_self _ _ _

/-- A search's trials from `start` are cached in `cache`, the search going on past a trial whose
answer does not stop it. -/
def TrialsCached (cache : QueryCache HashSpec) (trial : ℕ → HashInput) (stop : HashOutput → Prop) :
    ℕ → ℕ → Prop
  | 0, _ => True
  | attempts + 1, start => ∃ output, cache (trial start) = some output ∧
      (¬stop output → TrialsCached cache trial stop attempts (start + 1))

/-- **A lazily sampled search caches what it searched**, for any search that queries its trial and
then either stops or goes on with the next trial. -/
theorem trialsCached_run {γ : Type} (trial : ℕ → HashInput) (stop : HashOutput → Prop)
    (search : ℕ → ℕ → OracleComp HashSpec γ) (next : ℕ → ℕ → HashOutput → OracleComp HashSpec γ)
    (hstep : ∀ attempts start, search (attempts + 1) start =
      liftM (HashSpec.query (trial start)) >>= next attempts start)
    (hgo : ∀ attempts start output, ¬stop output → next attempts start output = search attempts (start + 1))
    (hstop : ∀ attempts start output, stop output → ∃ value, next attempts start output = pure value) :
    ∀ (attempts start : ℕ) (cache0 : QueryCache HashSpec),
      ∀ result ∈ support ((simulateQ randomOracle (search attempts start)).run cache0),
        TrialsCached result.2 trial stop attempts start
  | 0, _, _, _, _ => trivial
  | attempts + 1, start, cache0, result, hresult => by
      rw [hstep, simulateQ_bind, StateT.run_bind, support_bind] at hresult
      obtain ⟨first, hfirst, hrest⟩ := Set.mem_iUnion₂.1 hresult
      have hcached := randomOracle_query_cached _ cache0 first hfirst
      refine ⟨first.1, ?_, fun hgoing => ?_⟩
      · by_cases hs : stop first.1
        · obtain ⟨value, hv⟩ := hstop attempts start first.1 hs
          rw [hv, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrest
          rw [hrest]
          exact hcached
        · rw [hgo attempts start first.1 hs] at hrest
          exact randomOracle_run_grows _ first.2 result hrest _ _ hcached
      · rw [hgo attempts start first.1 hgoing] at hrest
        exact trialsCached_run trial stop search next hstep hgo hstop attempts (start + 1) first.2 result hrest

theorem searchCached_of_trialsCached (cache : QueryCache HashSpec) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ attempts start, TrialsCached cache (trialInput parameter lay tree leaf message)
        (fun output => TargetSum.decodeDigest (truncateHash output) ≠ none) attempts start →
      SearchCached cache parameter lay tree leaf message attempts start
  | 0, _, _ => trivial
  | attempts + 1, start, ⟨output, hout, hnext⟩ =>
      ⟨output, hout, fun hnone => searchCached_of_trialsCached cache parameter lay tree leaf message attempts
        (start + 1) (hnext fun h => h hnone)⟩

/-- The counter search's step: its trial, then the decoding's verdict. -/
theorem search_step (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (attempts start : ℕ) :
    ReferenceChoice.search parameter lay tree leaf message (attempts + 1) start =
      liftM (HashSpec.query (trialInput parameter lay tree leaf message start)) >>= fun output =>
        match TargetSum.decodeDigest (truncateHash output) with
        | none => ReferenceChoice.search parameter lay tree leaf message attempts (start + 1)
        | some encoding => pure (some (BitVec.ofNat counterBits start, encoding)) := by
  rw [ReferenceChoice.search, encode, tweakableHash, bind_assoc, bind_assoc]
  have hq : (oracleHash (tweakableHashInput parameter (.encoding lay tree leaf)
      (message ++ bytesBE 4 (BitVec.ofNat counterBits start))) : OracleComp HashSpec HashOutput) =
      liftM (HashSpec.query (trialInput parameter lay tree leaf message start)) := rfl
  rw [hq]
  refine congrArg (liftM (HashSpec.query (trialInput parameter lay tree leaf message start)) >>= ·)
    (funext fun output => ?_)
  rw [pure_bind, pure_bind]
  cases TargetSum.decodeDigest (truncateHash output) <;> rfl

/-- **A lazily sampled counter search caches what it searched.** -/
theorem searchCached_run (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (attempts start : ℕ) (cache0 : QueryCache HashSpec) :
    ∀ result ∈ support ((simulateQ randomOracle
      (ReferenceChoice.search parameter lay tree leaf message attempts start)).run cache0),
      SearchCached result.2 parameter lay tree leaf message attempts start :=
  fun result hresult => searchCached_of_trialsCached _ _ _ _ _ _ _ _
    (trialsCached_run (trialInput parameter lay tree leaf message)
      (fun output => TargetSum.decodeDigest (truncateHash output) ≠ none)
      (ReferenceChoice.search parameter lay tree leaf message)
      (fun attempts start output => match TargetSum.decodeDigest (truncateHash output) with
        | none => ReferenceChoice.search parameter lay tree leaf message attempts (start + 1)
        | some encoding => pure (some (BitVec.ofNat counterBits start, encoding)))
      (search_step parameter lay tree leaf message)
      (fun attempts start output hgo => by
        rw [show TargetSum.decodeDigest (truncateHash output) = none from not_not.mp hgo])
      (fun attempts start output hs => by
        obtain ⟨encoding, he⟩ := Option.ne_none_iff_exists'.mp hs
        exact ⟨_, by rw [he]⟩)
      attempts start cache0 result hresult)

/-- In a lazily sampled sequence, every computation ran from a cache the final one extends. -/
theorem sequenceFin_run_parts {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp HashSpec α) (cache0 : QueryCache HashSpec),
      ∀ result ∈ support ((simulateQ randomOracle (sequenceFin computation)).run cache0), ∀ i,
        ∃ cache, ∃ part ∈ support ((simulateQ randomOracle (computation i)).run cache),
          ∀ input output, part.2 input = some output → result.2 input = some output
  | 0, _, _, _, _, i => i.elim0
  | n + 1, computation, cache0, result, hresult, i => by
      rw [sequenceFin, simulateQ_bind, StateT.run_bind, support_bind] at hresult
      obtain ⟨head, hhead, hresult⟩ := Set.mem_iUnion₂.1 hresult
      rw [simulateQ_bind, StateT.run_bind, support_bind] at hresult
      obtain ⟨tail, htail, hresult⟩ := Set.mem_iUnion₂.1 hresult
      rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst hresult
      cases i using Fin.cases with
      | zero => exact ⟨cache0, head, hhead, fun input output h => randomOracle_run_grows _ head.2 tail htail _ _ h⟩
      | succ j => exact sequenceFin_run_parts (fun index : Fin n => computation index.succ) head.2 tail htail j

/-- **The preparation's searches are cached**: from any cache, after every key's counter search on
`message`, each key's search is cached. -/
theorem searchCached_searchAll (parameter : PublicParameter) (message : OtsKey → HashInput)
    (base : QueryCache HashSpec) :
    ∀ result ∈ support ((simulateQ randomOracle (searchAll parameter message)).run base),
      ∀ lay tree leaf, SearchCached result.2 parameter lay tree leaf (message (lay, tree, leaf))
        encodingAttemptLimit 0 := by
  intro result hresult lay tree leaf
  rw [searchAll, simulateQ_bind, StateT.run_bind, support_bind] at hresult
  obtain ⟨found, hfound, hresult⟩ := Set.mem_iUnion₂.1 hresult
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
  subst hresult
  obtain ⟨cache1, part1, hpart1, hext1⟩ := sequenceFin_run_parts _ base found hfound lay
  obtain ⟨cache2, part2, hpart2, hext2⟩ := sequenceFin_run_parts _ cache1 part1 hpart1 tree
  obtain ⟨cache3, part3, hpart3, hext3⟩ := sequenceFin_run_parts _ cache2 part2 hpart2 leaf
  exact searchCached_mono (fun input output h => hext1 _ _ (hext2 _ _ (hext3 _ _ h))) _ _ _ _ _ _ _
    (searchCached_run parameter lay tree leaf _ encodingAttemptLimit 0 cache3 part3 hpart3)

section Game

open SeedModel Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- **Every key's counter search is cached in the preparation.** -/
theorem searchCached_preparation (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    ∀ prepared ∈ support (preparation parameterOutput fixed highs remaining), ∀ lay tree leaf,
      SearchCached prepared.2 (truncateHash parameterOutput) lay tree leaf
        ((sampleData parameterOutput fixed highs remaining).keyMessage lay tree leaf) encodingAttemptLimit 0 :=
  fun prepared hprepared lay tree leaf =>
    searchCached_searchAll _ _ _ prepared hprepared lay tree leaf

end Game

end FORS.Security.GraphView

end
end

/-! ## Game h -/
@[expose] public section

/-! The rest of the game over the honest-reading cost interface (`advProgH`): the adversary's
draws and hash queries are charged as before, a signing call runs the honest signer
`signCostSourceH` (its reads honest, no ticks), and verification is a lifted hash computation,
charged (`finishGameH`, raw queries, not `liftM`). The honest analogue of `advProg`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView

section Program

variable (parameter : PublicParameter) (data : PublicData)

/-- Verification of the forgery over the honest interface, with the log. Its reads are raw (charged):
`liftM` from `HashSpec` would land on the honest summand, so the hash oracle is simulated by raw
queries explicitly. -/
noncomputable def finishGameH (L : QueryLog SigningSpec) (forgery : Forgery) :
    OracleComp CostSpecH HiddenBridge.Outcome := do
  let verified ← simulateQ (fun q => liftM (CostSpecH.query (.inl (.inr (.inl q)))) :
    QueryImpl HashSpec (OracleComp CostSpecH))
    (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature : OracleComp HashSpec Bool)
  return (forgery, L, verified)

/-- The rest of the game from an adversary computation and a log prefix, the signer honest. -/
noncomputable def advProgH (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec) :
    OracleComp CostSpecH HiddenBridge.Outcome :=
  (simulateQ (costInteractionH parameter data) M).run >>= fun r => finishGameH parameter data (L ++ r.2) r.1

/-- The honest-reading game with its outcome: key generation's cost as a tick, then `advProgH`
(the adversary's and the verifier's queries charged, the signer's honest). -/
noncomputable def costGameXH (adversary : Adversary) : OracleComp CostSpecH HiddenBridge.Outcome := do
  HiddenCost.tick (H := HashInput) Prefix.keygenHashCost
  advProgH parameter data (adversary.main ⟨data.root, parameter⟩) []

theorem advProgH_pure (forgery : Forgery) (L : QueryLog SigningSpec) :
    advProgH parameter data (pure forgery) L = finishGameH parameter data L forgery := by
  unfold advProgH
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

theorem advProgH_draw (draw : ℕ) (next : Fin (draw + 1) → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgH parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next) L =
      liftM (CostSpecH.query (.inl (.inl draw))) >>= fun v => advProgH parameter data (next v) L := by
  unfold advProgH
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> (liftM (CostSpecH.query (.inl (.inl draw))) :
      OracleComp CostSpecH _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProgH_hash (bytes : HashInput) (next : HashOutput → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgH parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inr bytes))) >>= next) L =
      liftM (CostSpecH.query (.inl (.inr (.inl bytes)))) >>= fun v => advProgH parameter data (next v) L := by
  unfold advProgH
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> (liftM (CostSpecH.query (.inl (.inr (.inl bytes)))) :
      OracleComp CostSpecH _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProgH_sign (message : Message) (next : Option Signature → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgH parameter data (liftM ((OracleWorld + SigningSpec).query (.inr message)) >>= next) L =
      signCostSourceH parameter data message >>= fun r =>
        advProgH parameter data (next r) (L ++ [⟨message, r⟩]) := by
  unfold advProgH
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
      (fun message => GraphView.signCostSourceH parameter data message) message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

end Program

end FORS.Security.ForsPotential
end

/-! ## Honest coupling -/
@[expose] public section

/-! The honest form of a charged cost program (`toHonest`): its raw hash reads become honest reads,
its ticks disappear, draws and reveals stay. Interpreted, the honest form never stops for budget,
and its result, reveals and final state are distributed as the charged program's at any budget the
charged program cannot exhaust (`interp_toHonest`). So every bound on the charged program's
interpretation that reads only the result and the final state holds for the honest form at any
budget (`tsum_interp_toHonest`, `mem_support_interp_toHonest`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.GraphView

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt

/-- The honest form of a charged cost-interface query. -/
noncomputable def toHonest : QueryImpl CostSpec (OracleComp CostSpecH)
  | .inl (.inl draw) => liftM (CostSpecH.query (.inl (.inl draw)))
  | .inl (.inr (.inl bytes)) => honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) bytes
  | .inl (.inr (.inr coordinate)) => liftM (CostSpecH.query (.inl (.inr (.inr coordinate))))
  | .inr (.inl _) => pure ()
  | .inr (.inr honest) => Empty.elim honest

/-! ### Programs that a budget cannot stop -/

/-- Every path of the program costs at most the budget: it never stops for budget. -/
def CostAtMost {α : Type} (computation : OracleComp CostSpec α) : ℕ → Prop :=
  OracleComp.construct (fun _ _ => True)
    (fun input _ next budget => sourceCost input ≤ budget ∧ ∀ r, next r (budget - sourceCost input))
    computation

theorem costAtMost_query_bind {α : Type} (input : CostSpec.Domain)
    (next : CostSpec.Range input → OracleComp CostSpec α) (budget : ℕ) :
    CostAtMost (liftM (CostSpec.query input) >>= next) budget ↔
      sourceCost input ≤ budget ∧ ∀ r, CostAtMost (next r) (budget - sourceCost input) := Iff.rfl

theorem costAtMost_mono {α : Type} (computation : OracleComp CostSpec α) :
    ∀ {budget budget' : ℕ}, CostAtMost computation budget → budget ≤ budget' →
      CostAtMost computation budget' := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro _ _ _ _; trivial
  | query_bind input next ih =>
      intro budget budget' h hle
      rw [costAtMost_query_bind] at h ⊢
      exact ⟨h.1.trans hle, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hle _)⟩

/-- The answers of every charged query range over a finite type. -/
noncomputable instance rangeFintype : ∀ input : CostSpec.Domain, Fintype (CostSpec.Range input)
  | .inl (.inl draw) => inferInstanceAs (Fintype (Fin (draw + 1)))
  | .inl (.inr (.inl _)) => inferInstanceAs (Fintype HashOutput)
  | .inl (.inr (.inr _)) => inferInstanceAs (Fintype Digest)
  | .inr (.inl _) => inferInstanceAs (Fintype Unit)
  | .inr (.inr honest) => Empty.elim honest

/-- **Every charged program has a budget it cannot exhaust**: its answers range over finite types,
so its paths are finitely many. -/
theorem exists_costAtMost {α : Type} (computation : OracleComp CostSpec α) :
    ∃ budget, CostAtMost computation budget := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨0, trivial⟩
  | query_bind input next ih =>
      choose bound hbound using ih
      refine ⟨sourceCost input + Finset.univ.sup bound, ?_⟩
      rw [costAtMost_query_bind]
      refine ⟨Nat.le_add_right _ _, fun r => costAtMost_mono _ (hbound r) ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact Finset.le_sup (Finset.mem_univ r)

/-! ### The coupling -/

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The result, the reveals and the final state of a run. -/
def runProj {α : Type} (out : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate) :
    (Option α × List Coordinate) × DebtState HashInput HashOutput Coordinate :=
  ((out.1.1, out.1.2.1), out.2)

theorem map_runProj_prefix {α : Type} (rv : List Coordinate) (rc : List (Entry HashInput))
    (tc : List (HashInput × Bool))
    (X : ProbComp (Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate)) :
    runProj <$> ((fun out : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate =>
        ((out.1.1, rv ++ out.1.2.1, rc ++ out.1.2.2.1, tc ++ out.1.2.2.2), out.2)) <$> X) =
      (fun p : (Option α × List Coordinate) × DebtState HashInput HashOutput Coordinate =>
        ((p.1.1, rv ++ p.1.2), p.2)) <$> (runProj <$> X) := by
  simp only [Functor.map_map]
  rfl

theorem interp_toHonest {α : Type} (computation : OracleComp CostSpec α) :
    ∀ budget, CostAtMost computation budget → ∀ honestBudget state,
      runProj <$> interp tg initial model (simulateQ toHonest computation) honestBudget state =
        runProj <$> interp tg initial model computation budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget _ honestBudget state
      rw [simulateQ_pure, interp_pure, interp_pure]
  | query_bind input next ih =>
      intro budget hcost honestBudget state
      rw [costAtMost_query_bind] at hcost
      rw [simulateQ_bind, simulateQ_spec_query, interp_query_bind, ite_eq_left hcost.1, map_bind]
      rcases input with (draw | bytes | coordinate) | (amount | honest)
      · change runProj <$> interp tg initial model (liftM (CostSpecH.query (.inl (.inl draw))) >>= _)
          honestBudget state = _
        rw [interp_query_bind, ite_eq_left (show sourceCost (.inl (.inl draw) : CostSpecH.Domain) ≤ honestBudget
          from Nat.zero_le _), map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix,
          ih r.1 (budget - sourceCost (.inl (.inl draw) : CostSpec.Domain)) (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model (honestRead (D := HashInput) (R := HashOutput)
          (ι := Coordinate) bytes >>= _) honestBudget state = _
        rw [honestRead, interp_query_bind, ite_eq_left (show sourceCost (.inr (.inr bytes) : CostSpecH.Domain) ≤
          honestBudget from Nat.zero_le _), map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix,
          ih r.1 (budget - sourceCost (.inl (.inr (.inl bytes)) : CostSpec.Domain)) (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model
          (liftM (CostSpecH.query (.inl (.inr (.inr coordinate)))) >>= _) honestBudget state = _
        rw [interp_query_bind, ite_eq_left (show sourceCost (.inl (.inr (.inr coordinate)) : CostSpecH.Domain) ≤
          honestBudget from Nat.zero_le _), map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix,
          ih r.1 (budget - sourceCost (.inl (.inr (.inr coordinate)) : CostSpec.Domain)) (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model (pure () >>= _) honestBudget state = _
        rw [pure_bind]
        change _ = (pure ((), state) : ProbComp _) >>= _
        rw [pure_bind, map_runProj_prefix, ih () (budget - amount) (hcost.2 ()) honestBudget state]
        exact (id_map _).symm
      · exact Empty.elim honest

/-- **Bounds transfer to the honest form**: a sum over the honest form's run, of a function of its
result, reveals and final state, is the same sum over the charged program's run at a budget it
cannot exhaust. -/
theorem tsum_interp_toHonest {α : Type} (computation : OracleComp CostSpec α)
    (G : (Option α × List Coordinate) × DebtState HashInput HashOutput Coordinate → ℝ≥0∞) (honestBudget : ℕ)
    (state : DebtState HashInput HashOutput Coordinate) :
    ∃ budget, CostAtMost computation budget ∧
      ∑' out, Pr{let x ← interp tg initial model (simulateQ toHonest computation) honestBudget state}[x = out] *
          G (runProj out) =
        ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * G (runProj out) := by
  obtain ⟨budget, hbudget⟩ := exists_costAtMost computation
  refine ⟨budget, hbudget, ?_⟩
  rw [← OracleComp.tsum_prEvent_map_mul _ runProj G, ← OracleComp.tsum_prEvent_map_mul _ runProj G,
    interp_toHonest tg initial model computation budget hbudget honestBudget state]

theorem mem_support_interp_toHonest {α : Type} (computation : OracleComp CostSpec α) (budget : ℕ)
    (hbudget : CostAtMost computation budget) (honestBudget : ℕ) (state : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (simulateQ toHonest computation) honestBudget state)) :
    ∃ out' ∈ support (interp tg initial model computation budget state), runProj out' = runProj out := by
  have h : runProj out ∈ support (runProj <$> interp tg initial model computation budget state) := by
    rw [← interp_toHonest tg initial model computation budget hbudget honestBudget state, support_map]
    exact ⟨out, hout, rfl⟩
  rw [support_map] at h
  exact h

/-- **An honest run records nothing**: its trace and its touches are empty, so it spends no budget. -/
theorem interp_toHonest_quiet {α : Type} (computation : OracleComp CostSpec α) :
    ∀ honestBudget state, ∀ out ∈ support (interp tg initial model (simulateQ toHonest computation)
      honestBudget state), out.1.2.2.1 = [] ∧ out.1.2.2.2 = [] := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro honestBudget state out hout
      rw [simulateQ_pure, interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨rfl, rfl⟩
  | query_bind input next ih =>
      intro honestBudget state out hout
      rw [simulateQ_bind, simulateQ_spec_query] at hout
      rcases input with (draw | bytes | coordinate) | (amount | honest)
      · change out ∈ support (interp tg initial model (liftM (CostSpecH.query (.inl (.inl draw))) >>= _)
          honestBudget state) at hout
        rw [interp_query_bind, ite_eq_left (show sourceCost (.inl (.inl draw) : CostSpecH.Domain) ≤ honestBudget
          from Nat.zero_le _), support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model (honestRead (D := HashInput) (R := HashOutput)
          (ι := Coordinate) bytes >>= _) honestBudget state) at hout
        rw [honestRead, interp_query_bind, ite_eq_left (show sourceCost (.inr (.inr bytes) : CostSpecH.Domain) ≤
          honestBudget from Nat.zero_le _), support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model
          (liftM (CostSpecH.query (.inl (.inr (.inr coordinate)))) >>= _) honestBudget state) at hout
        rw [interp_query_bind, ite_eq_left (show sourceCost (.inl (.inr (.inr coordinate)) : CostSpecH.Domain) ≤
          honestBudget from Nat.zero_le _), support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model (pure () >>= _) honestBudget state) at hout
        rw [pure_bind] at hout
        exact ih () _ _ out hout
      · exact Empty.elim honest

theorem interpThenH_some {α β : Type} (next : α → OracleComp CostSpecH β) (budget : ℕ)
    (o1 : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate) (v : α) (hv : o1.1.1 = some v) :
    interpThen tg initial model next budget o1 =
      (fun o2 => ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2)) <$>
        interp tg initial model (next v) (budget - traceCost o1.1.2.2.1) o1.2 := by
  unfold interpThen
  rw [hv]

theorem interpThenH_none {α β : Type} (next : α → OracleComp CostSpecH β) (budget : ℕ)
    (o1 : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate) (hv : o1.1.1 = none) :
    interpThen tg initial model next budget o1 = pure ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) := by
  unfold interpThen
  rw [hv]

end FORS.Security.GraphView

/-! ### The honest signer is the honest form of the charged signer -/

namespace FORS.Security.GraphView

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt

theorem toHonest_liftProb {β : Type} (computation : ProbComp β) :
    simulateQ toHonest (liftM computation : OracleComp CostSpec β) =
      (liftM computation : OracleComp CostSpecH β) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, simulateQ_pure]
  | query_bind draw next ih =>
      simp only [liftM_bind, simulateQ_bind]
      have hq : simulateQ toHonest (liftM (liftM (unifSpec.query draw) : ProbComp _) : OracleComp CostSpec _) =
          (liftM (liftM (unifSpec.query draw) : ProbComp _) : OracleComp CostSpecH _) := by
        change simulateQ toHonest (liftM (CostSpec.query (.inl (.inl draw)))) = _
        rw [simulateQ_spec_query]
        rfl
      rw [hq]
      exact bind_congr ih

theorem toHonest_liftHash {β : Type} (computation : OracleComp HashSpec β) :
    simulateQ toHonest (liftM computation : OracleComp CostSpec β) = liftHonest computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, simulateQ_pure, liftHonest]
  | query_bind bytes next ih =>
      simp only [liftM_bind, simulateQ_bind, liftHonest] at ih ⊢
      have hq : simulateQ toHonest (liftM (liftM (HashSpec.query bytes) : OracleComp HashSpec _) :
          OracleComp CostSpec _) = honestHash bytes := by
        change simulateQ toHonest (liftM (CostSpec.query (.inl (.inr (.inl bytes))))) = _
        rw [simulateQ_spec_query]
        rfl
      rw [hq, simulateQ_spec_query]
      exact bind_congr ih

theorem toHonest_tick (amount : ℕ) :
    simulateQ toHonest (HiddenCost.tick amount : OracleComp CostSpec Unit) = pure () := by
  rw [HiddenCost.tick, simulateQ_spec_query]
  rfl

theorem toHonest_reveal (coordinate : Coordinate) :
    simulateQ toHonest (HiddenCost.reveal (H := Empty) (D := HashInput) (R := HashOutput) coordinate) =
      HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput) coordinate := by
  rw [HiddenCost.reveal, simulateQ_spec_query]
  rfl

theorem toHonest_sequenceFin {β : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp CostSpec β),
      simulateQ toHonest (sequenceFin computation) = sequenceFin fun i => simulateQ toHonest (computation i)
  | 0, _ => by simp only [sequenceFin, simulateQ_pure]
  | n + 1, computation => by
      simp only [sequenceFin, simulateQ_bind, simulateQ_pure]
      refine bind_congr fun head => ?_
      rw [toHonest_sequenceFin (n := n) fun index => computation index.succ]

theorem toHonest_sequenceDep :
    ∀ {n : ℕ} {β : Fin n → Type} (computation : (i : Fin n) → OracleComp CostSpec (Option (β i))),
      simulateQ toHonest (sequenceDep computation) = sequenceDep fun i => simulateQ toHonest (computation i)
  | 0, _, _ => by simp only [sequenceDep, simulateQ_pure]
  | n + 1, β, computation => by
      simp only [sequenceDep, simulateQ_bind]
      refine bind_congr fun last => ?_
      cases last with
      | none => simp only [simulateQ_pure]
      | some last =>
          simp only [simulateQ_bind]
          rw [toHonest_sequenceDep (n := n) (β := fun i => β i.castSucc) fun i => computation i.castSucc]
          refine bind_congr fun init => ?_
          cases init <;> simp only [simulateQ_pure]

variable (parameter : PublicParameter) (data : PublicData)

theorem toHonest_layerCostSearch (index : Index) (lay : Layer) :
    simulateQ toHonest (layerCostSearch parameter data index lay) = layerCostSearchH parameter data index lay := by
  rw [layerCostSearch, layerCostSearchH, simulateQ_bind, toHonest_liftHash]
  conv_rhs => rw [← bind_pure (liftHonest (layerSearch parameter data index lay))]
  refine bind_congr fun found => ?_
  cases found with
  | none => simp only [simulateQ_pure]
  | some pair => simp only [simulateQ_bind, toHonest_tick, simulateQ_pure, pure_bind]

theorem toHonest_treeCostSource (index : Index) (κ : FTree) (leaf : FLeaf) :
    simulateQ toHonest (treeCostSource data index κ leaf) = treeCostSourceH data index κ leaf := by
  simp only [treeCostSource, treeCostSourceH, simulateQ_bind, simulateQ_pure, toHonest_sequenceFin,
    toHonest_reveal]

theorem toHonest_finishCostSource (message : Message) (randomness : Randomness) :
    simulateQ toHonest (finishCostSource parameter data message randomness) =
      finishCostSourceH parameter data message randomness := by
  simp only [finishCostSource, finishCostSourceH, simulateQ_bind, toHonest_liftHash, toHonest_tick, pure_bind]
  refine bind_congr fun digest => ?_
  rw [toHonest_sequenceDep]
  simp only [toHonest_layerCostSearch]
  refine bind_congr fun found => ?_
  cases found with
  | none => simp only [simulateQ_pure]
  | some found =>
      simp only [simulateQ_bind, toHonest_sequenceFin, toHonest_reveal, toHonest_treeCostSource, simulateQ_pure]

theorem toHonest_signCostSourceLoop (message : Message) (step : Randomness) :
    ∀ attempts randomness,
      simulateQ toHonest (signCostSourceLoop parameter data message step attempts randomness) =
        signCostSourceLoopH parameter data message step attempts randomness
  | 0, _ => by simp only [signCostSourceLoop, signCostSourceLoopH, simulateQ_pure]
  | attempts + 1, randomness => by
      rw [signCostSourceLoop, signCostSourceLoopH, simulateQ_bind, toHonest_liftHash]
      refine bind_congr fun first => ?_
      split
      · exact toHonest_finishCostSource parameter data message randomness
      · exact toHonest_signCostSourceLoop message step attempts (randomness + step)

/-- **The honest signer is the honest form of the charged signer.** -/
theorem signCostSourceH_eq (message : Message) :
    signCostSourceH parameter data message = simulateQ toHonest (signCostSource parameter data message) := by
  rw [signCostSource, signCostSourceH, simulateQ_bind, toHonest_liftProb]
  refine bind_congr fun start => ?_
  rw [toHonest_signCostSourceLoop]

end FORS.Security.GraphView
end

/-! ## Survival weight -/
@[expose] public section

/-! Weighted saturation payments. A digest query pays the baseline times the current survival
weight instead of the baseline whenever no hit is decided. The saturation step then frees exactly
the budget decrement times the weight, so the payment no longer needs the worst-case lower bound
`1 - 2p/N` of the weight. The survival weight is a supermartingale of the interpreted run: untargeted
reads keep it, fresh answers and guesses only lower it, and exposures keep it in expectation. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable {H : Type} [HonestInputs H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### The survival weight is a supermartingale -/

theorem debts_finiteW (state : DebtState D R ι) (coordinate : ι) :
    (debts tg initial state coordinate).Finite := Set.toFinite _

theorem survival_le_of_extendsW {state state' : DebtState D R ι} (h : Extends state state')
    (hknown : state'.known = state.known) :
    survival tg initial state' ≤ survival tg initial state := by
  unfold survival
  rw [hknown]
  refine Finset.prod_le_prod fun coordinate _ => ?_
  split_ifs
  · refine tsub_le_tsub_left (ENNReal.div_le_div_right ?_ _) _
    exact ENat.toENNReal_le.mpr (Set.encard_le_encard (debts_mono tg initial h coordinate))
  · exact le_rfl

/-- Growing the cache or the guesses, with the same exposed coordinates, can only lower the weight. -/
theorem weight_le_of_extendsW {state state' : DebtState D R ι} (h : Extends state state')
    (hknown : state'.known = state.known) :
    weight tg initial state' ≤ weight tg initial state := by
  unfold weight
  by_cases hr : Realized tg initial state
  · rw [ite_eq_left (realized_of_extends tg initial h hr), ite_eq_left hr]
  · rw [ite_eq_right hr]
    split_ifs
    · exact bot_le
    · exact survival_le_of_extendsW tg initial h hknown

/-- An untargeted answer keeps the weight. -/
theorem weight_store_untargetedW (state : DebtState D R ι) (x : D) (u : R) (hk : tg.kind x = .none) :
    weight tg initial (state.store x u) = weight tg initial state := by
  have hknown : (state.store x u).known = state.known := rfl
  unfold weight survival
  simp only [realized_store_untargeted tg initial state x u hk, debts_store_untargeted tg initial state x u hk,
    hknown]

theorem meanWeight_le_of_supportW {β : Type} (step : ProbComp (β × DebtState D R ι)) (c : ℝ≥0∞)
    (h : ∀ r ∈ support step, weight tg initial r.2 ≤ c) : meanWeight tg initial step ≤ c := by
  unfold meanWeight
  calc ∑' r, Pr{let x ← step}[x = r] * weight tg initial r.2 ≤ ∑' r, Pr{let x ← step}[x = r] * c := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ support step
        · exact mul_le_mul_right (h r hr) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
    _ ≤ c := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

theorem readOutside_weight_leW (bytes : D) (state : DebtState D R ι) :
    ∀ r ∈ support (readOutside bytes state), weight tg initial r.2 ≤ weight tg initial state := by
  intro r hr
  rcases readOutside_support bytes state r hr with h | ⟨hc, h⟩
  · rw [h]
  · rw [h]
    exact weight_le_of_extendsW tg initial (extends_store state bytes r.1 hc) rfl

/-- An ordinary read keeps the weight in the mean or lowers it. -/
theorem meanWeight_ordinary_leW (bytes : D) (state : DebtState D R ι) :
    meanWeight tg initial (ordinaryStep model bytes state.known state) ≤ weight tg initial state := by
    unfold ordinaryStep
    split
    · exact meanWeight_le_of_supportW tg initial _ _ (readOutside_weight_leW tg initial bytes state)
    · split
      · refine meanWeight_le_of_supportW tg initial _ _ fun r hr => ?_
        rcases readOutside_support bytes _ r hr with h | ⟨hc, h⟩
        · rw [h]
          exact weight_le_of_extendsW tg initial (extends_record state _) rfl
        · rw [h]
          exact weight_le_of_extendsW tg initial
            ((extends_record state _).trans (extends_store _ bytes r.1 hc)) rfl
      · split
        · rw [meanWeight_map, meanWeight_sample tg initial _ state (debts_finiteW tg initial state _)]
        · exact meanWeight_le_of_supportW tg initial _ _ (readOutside_weight_leW tg initial bytes state)

/-- **One step.** The mean weight after any comparison step is at most the weight before it. -/
theorem meanWeight_costStep_leW (input : (SourceCostSpec D R ι H).Domain) (state : DebtState D R ι) :
    meanWeight tg initial (costStep model input state) ≤ weight tg initial state := by
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · refine meanWeight_le_of_supportW tg initial _ _ fun r hr => ?_
    change r ∈ support ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact le_rfl
  · rw [costStep_ordinary]
    exact meanWeight_ordinary_leW tg initial model bytes state
  · change meanWeight tg initial (sampleCoordinate coordinate state) ≤ _
    rw [meanWeight_sample tg initial coordinate state (debts_finiteW tg initial state _)]
  · change meanWeight tg initial (pure ((), state) : ProbComp _) ≤ _
    rw [meanWeight, OracleComp.tsum_prEvent_pure_mul]
  · rw [costStep_honest, costStep_ordinary]
    exact meanWeight_ordinary_leW tg initial model _ state

/-- **Supermartingale.** The expected final weight of an interpreted run is at most the initial
weight. -/
theorem interp_weight_leW {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget (state : DebtState D R ι),
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * weight tg initial out.2 ≤
        weight tg initial state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  | query_bind input next ih =>
      intro budget state
      rw [interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul]
        simp only [OracleComp.tsum_prEvent_map_mul]
        calc _ ≤ ∑' r, Pr{let x ← costStep model input state}[x = r] * weight tg initial r.2 :=
              tsum_le_tsum fun r => mul_le_mul_right (ih r.1 _ r.2) _
          _ ≤ _ := meanWeight_costStep_leW tg initial model input state
      · rw [OracleComp.tsum_prEvent_pure_mul]

/-- A pointwise bound on the support turns into the bound times the initial weight. -/
theorem interp_weight_mul_leW {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ)
    (state : DebtState D R ι) (G : Run D ι α × DebtState D R ι → ℝ≥0∞) (K : ℝ≥0∞)
    (hG : ∀ out ∈ support (interp tg initial model computation budget state), G out ≤ K) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * (weight tg initial out.2 * G out) ≤
      weight tg initial state * K := by
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        (weight tg initial out.2 * K) := by
        refine tsum_le_tsum fun out => ?_
        by_cases hout : out ∈ support (interp tg initial model computation budget state)
        · exact mul_le_mul_right (mul_le_mul_right (hG out hout) _) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
    _ = (∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * weight tg initial out.2) * K := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun out => by ring
    _ ≤ _ := mul_le_mul_left (interp_weight_leW tg initial model computation budget state) _

/-! ### Weighted payments -/

/-- A digest query pays the current survival weight. -/
noncomputable def wpays (state : DebtState D R ι) : (SourceCostSpec D R ι H).Domain → ℝ≥0∞
  | .inl (.inr (.inl bytes)) => if tg.digest bytes then weight tg initial state else 0
  | _ => 0

/-- Expected weighted payments of an interpreted run. -/
noncomputable def wflag {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ℕ → DebtState D R ι → ℝ≥0∞ :=
  OracleComp.construct (C := fun _ => ℕ → DebtState D R ι → ℝ≥0∞) (fun _ _ _ => 0)
    (fun input _ next budget state =>
      if sourceCost input ≤ budget then
        ∑' result, Pr{let x ← costStep model input state}[x = result] *
          (wpays tg initial state input + next result.1 (budget - sourceCost input) result.2)
      else 0) computation

theorem wflag_pure {α : Type} (value : α) (budget : ℕ) (state : DebtState D R ι) :
    wflag tg initial model (pure value : OracleComp (SourceCostSpec D R ι H) α) budget state = 0 := rfl

theorem wflag_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) :
    wflag tg initial model (liftM ((SourceCostSpec D R ι H).query input) >>= next) budget state =
      if sourceCost input ≤ budget then
        ∑' result, Pr{let x ← costStep model input state}[x = result] *
          (wpays tg initial state input + wflag tg initial model (next result.1) (budget - sourceCost input) result.2)
      else 0 := rfl

/-- The weighted payments of a sequential run split at the end of the first computation. -/
theorem wflag_bind {α β : Type} (first : OracleComp (SourceCostSpec D R ι H) α)
    (next : α → OracleComp (SourceCostSpec D R ι H) β) :
    ∀ budget (state : DebtState D R ι),
      wflag tg initial model (first >>= next) budget state =
        wflag tg initial model first budget state +
          ∑' o1, Pr{let x ← interp tg initial model first budget state}[x = o1] *
            o1.1.1.elim 0 (fun value => wflag tg initial model (next value) (budget - traceCost o1.1.2.2.1) o1.2) := by
  induction first using OracleComp.inductionOn with
  | pure value =>
      intro budget state
      rw [pure_bind, wflag_pure, interp_pure, OracleComp.tsum_prEvent_pure_mul, zero_add]
      simp only [Option.elim, traceCost, List.map_nil, List.sum_nil, Nat.sub_zero]
  | query_bind input rest ih =>
      intro budget state
      rw [bind_assoc, wflag_query_bind, wflag_query_bind, interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul, ← tsum_add]
        refine tsum_congr fun r => ?_
        rw [OracleComp.tsum_prEvent_map_mul, ih r.1 (budget - sourceCost input) r.2]
        simp only [traceCost_append, recorded_cost, Nat.sub_sub]
        ring
      · rw [OracleComp.tsum_prEvent_pure_mul]
        simp

/-! ### Weighted saturation -/

section SatW

variable (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := R) tg)
include hcompat htrunc

/-- One step of the weighted saturation: a digest query frees the budget decrement times the
current weight, which pays the weighted baseline. -/
theorem step_goodW (total : ℕ) (htotal : (total : ℝ) + 1 < spaceReal) (payment : ℝ≥0∞)
    (hpayment : ∀ probes remaining, probes + remaining + 1 ≤ total →
      payment ≤ budget probes remaining - budget probes (remaining + 1))
    (input : (SourceCostSpec D R ι H).Domain) (state : DebtState D R ι) (probes remaining : ℕ)
    (hinv : Inv tg initial state probes) (hcost : sourceCost input ≤ remaining) (hsum : probes + remaining ≤ total)
    (hgood : ∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestInputs.toInput honest)) :
    ∃ probes', probes' + (remaining - sourceCost input) ≤ total ∧
      (∀ result ∈ support (costStep model input state), Inv tg initial result.2 probes') ∧
      budget probes remaining * weight tg initial state + payment * wpays tg initial state input ≤
        budget probes' (remaining - sourceCost input) * meanWeight tg initial (costStep model input state) := by
  have hreal : (probes + remaining : ℝ) + 1 < spaceReal := by
    have h : ((probes + remaining : ℕ) : ℝ) ≤ total := by exact_mod_cast hsum
    push_cast at h
    linarith
  cases input with
  | inr input =>
      rcases input with amount | honest
      · refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
        · intro result hresult
          change result ∈ support (pure ((), state) : ProbComp _) at hresult
          rw [support_pure, Set.mem_singleton_iff] at hresult
          subst hresult
          exact hinv
        · change _ + payment * 0 ≤ _ * meanWeight tg initial (pure ((), state) : ProbComp _)
          rw [meanWeight, OracleComp.tsum_prEvent_pure_mul, mul_zero, add_zero]
          gcongr
          exact budget_le_of_le probes _ _ (Nat.sub_le _ _) (by linarith)
      · -- an honest read is free: the invariant at the same probe count, the weight in the mean
        have hg := hgood honest rfl
        refine ⟨probes, by simp only [sourceCost_honest]; omega, ?_, ?_⟩
        · exact inv_honest tg initial model honest state probes hinv hg
        · simp only [sourceCost_honest, Nat.sub_zero]
          rw [show wpays tg initial state (.inr (.inr honest)) = 0 from rfl, mul_zero, add_zero,
            meanWeight_honest tg initial model honest state hinv.prepared hg]
  | inl input =>
      cases input with
      | inl draw =>
          refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
          · intro result hresult
            rw [costStep_inl, lazyStep_draw, support_map] at hresult
            obtain ⟨value, _, rfl⟩ := hresult
            exact hinv
          · change _ + payment * 0 ≤ _
            rw [costStep_inl, lazyStep_draw, meanWeight, OracleComp.tsum_prEvent_map_mul]
            dsimp only
            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul,
              mul_zero, add_zero]
            simp only [sourceCost, Nat.sub_zero, le_refl]
      | inr input =>
          cases input with
          | inr coordinate =>
              refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
              · intro result hresult
                rw [costStep_inl, lazyStep_reveal] at hresult
                rw [sampleCoordinate_expose coordinate state result hresult]
                exact hinv.expose tg initial _ _
              · change _ + payment * 0 ≤ _
                rw [costStep_inl, lazyStep_reveal, meanWeight_sample tg initial coordinate state (hinv.finite _),
                  mul_zero, add_zero]
                simp only [sourceCost, Nat.sub_zero, le_refl]
          | inl bytes =>
              have hone : sourceCost (H := H) (D := D) (R := R) (ι := ι) (.inl (.inr (.inl bytes))) = 1 := rfl
              rw [hone] at hcost ⊢
              obtain ⟨rest, rfl⟩ : ∃ rest, remaining = rest + 1 := ⟨remaining - 1, by omega⟩
              simp only [Nat.add_sub_cancel]
              have hpays : wpays (H := H) tg initial state (.inl (.inr (.inl bytes))) =
                  if tg.digest bytes then weight tg initial state else 0 := rfl
              rw [hpays]
              have hbudget : (probes + rest + 1 : ℝ) < spaceReal := by push_cast at hreal; linarith
              by_cases hdigest : tg.digest bytes
              · have hp := hcompat.digestParse bytes hdigest
                have hk := hcompat.digestKind bytes hdigest
                refine ⟨probes, by omega, ?_, ?_⟩
                · intro result hresult
                  rw [costStep_inl, lazyStep_unparsed model bytes state hp] at hresult
                  exact inv_readOutside_none tg initial bytes state probes hinv hk result hresult
                · rw [costStep_inl, lazyStep_unparsed model bytes state hp,
                    meanWeight_readOutside_none tg initial bytes state hk hinv.prepared, ite_eq_left hdigest]
                  calc budget probes (rest + 1) * weight tg initial state + payment * weight tg initial state
                      ≤ budget probes (rest + 1) * weight tg initial state +
                          (budget probes rest - budget probes (rest + 1)) * weight tg initial state :=
                        add_le_add le_rfl (mul_le_mul_left (hpayment probes rest (by omega)) _)
                    _ = budget probes rest * weight tg initial state := by
                        rw [← add_mul, add_tsub_cancel_of_le (budget_succ_le probes rest (by linarith))]
              · rw [ite_eq_right hdigest, mul_zero, add_zero]
                cases hp : model.parse bytes with
                | none =>
                    refine ⟨probes + 1, by omega, ?_, ?_⟩
                    · intro result hresult
                      rw [costStep_inl, lazyStep_unparsed model bytes state hp] at hresult
                      exact inv_readOutside tg initial bytes state probes hinv result hresult
                    · rw [costStep_inl, lazyStep_unparsed model bytes state hp]
                      exact readOutside_step tg initial htrunc bytes state probes rest hinv hbudget
                | some query =>
                    cases hk : state.known (model.incoming query.1) with
                    | none =>
                        refine ⟨probes + 1, by omega, ?_, ?_⟩
                        · intro result hresult
                          rw [costStep_inl, lazyStep_guess model bytes state query hp hk] at hresult
                          exact inv_guess tg initial bytes state _ probes hinv (hcompat.row bytes query hp)
                            result hresult
                        · rw [costStep_inl, lazyStep_guess model bytes state query hp hk]
                          refine probe_inequality probes rest _ _ hbudget ?_
                          have hprobes : (probes : ℝ) < spaceReal := by
                            linarith [(Nat.cast_nonneg rest : (0 : ℝ) ≤ rest)]
                          have hrecord := weight_record tg initial state (model.incoming query.1, query.2) hk
                            (hinv.finite _) probes (hinv.bound _) hprobes
                          have hfinite : ∀ coordinate,
                              (debts tg initial (state.record (model.incoming query.1, query.2)) coordinate).Finite :=
                            fun coordinate => debts_finiteW tg initial _ coordinate
                          have hmean := weight_readOutside_mean tg initial htrunc bytes
                            (state.record (model.incoming query.1, query.2)) hinv.prepared hfinite
                          calc probeFactor probes ^ 2 * weight tg initial state
                              = probeFactor probes * (probeFactor probes * weight tg initial state) := by ring
                            _ ≤ (1 - 1 / space) *
                                weight tg initial (state.record (model.incoming query.1, query.2)) := by
                                gcongr
                                exact probeFactor_le_fresh probes hprobes
                            _ ≤ _ := hmean
                    | some canonical =>
                        by_cases heq : query.2 = canonical
                        · refine ⟨probes, by omega, ?_, ?_⟩
                          · intro result hresult
                            rw [costStep_inl, lazyStep_canonical model bytes state query hp canonical hk heq,
                              support_map] at hresult
                            obtain ⟨sample, hsample, rfl⟩ := hresult
                            rw [sampleCoordinate_expose _ state sample hsample]
                            exact hinv.expose tg initial _ _
                          · rw [costStep_inl, lazyStep_canonical model bytes state query hp canonical hk heq,
                              meanWeight_map, meanWeight_sample tg initial _ state (hinv.finite _)]
                            gcongr
                            exact budget_succ_le probes rest (by linarith)
                        · refine ⟨probes + 1, by omega, ?_, ?_⟩
                          · intro result hresult
                            rw [costStep_inl, lazyStep_other model bytes state query hp canonical hk heq] at hresult
                            exact inv_readOutside tg initial bytes state probes hinv result hresult
                          · rw [costStep_inl, lazyStep_other model bytes state query hp canonical hk heq]
                            exact readOutside_step tg initial htrunc bytes state probes rest hinv hbudget

/-- **Weighted saturation on the interpreter.** The budget-weighted survival weight plus the
weighted baseline payments never exceed the expected final survival weight. Honest reads need
only be harmless from a prepared state (`HonestOkFrom`). -/
theorem saturationW (total : ℕ) (htotal : (total : ℝ) + 1 < spaceReal) (payment : ℝ≥0∞)
    (hpayment : ∀ probes remaining, probes + remaining + 1 ≤ total →
      payment ≤ budget probes remaining - budget probes (remaining + 1))
    {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (hok : HonestOkFrom tg initial model computation) :
    ∀ (remaining : ℕ) (state : DebtState D R ι) (probes : ℕ),
      Inv tg initial state probes → probes + remaining ≤ total →
      budget probes remaining * weight tg initial state +
          payment * wflag tg initial model computation remaining state ≤
        ∑' out, Pr{let x ← interp tg initial model computation remaining state}[x = out] * weight tg initial out.2 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro remaining state probes _ hsum
      rw [wflag_pure, interp_pure, OracleComp.tsum_prEvent_pure_mul, mul_zero, add_zero]
      refine mul_le_of_le_one_left' (budget_le_one probes remaining ?_)
      have h : ((probes + remaining : ℕ) : ℝ) ≤ total := by exact_mod_cast hsum
      push_cast at h
      linarith
  | query_bind input next ih =>
      intro remaining state probes hinv hsum
      obtain ⟨hgood, hnext⟩ := (honestOkFrom_query_bind tg initial model input next).1 hok
      have hnextS : ∀ result ∈ support (costStep model input state), HonestOkFrom tg initial model (next result.1) := by
        rcases input with _ | _ | honest
        · exact fun result _ => hnext result.1 trivial
        · exact fun result _ => hnext result.1 trivial
        · exact (honestOkFrom_step tg initial model honest next state hinv.prepared hok).2
      rw [wflag_query_bind, interp_query_bind]
      split_ifs with hcost
      · obtain ⟨probes', hsum', hsupport, hstep⟩ := step_goodW tg initial model hcompat htrunc total htotal
          payment hpayment input state probes remaining hinv hcost hsum hgood
        rw [OracleComp.tsum_prEvent_bind_mul]
        simp only [OracleComp.tsum_prEvent_map_mul]
        exact combine (costStep model input state) (fun result => weight tg initial result.2)
          (fun result => wflag tg initial model (next result.1) (remaining - sourceCost input) result.2)
          (fun result => ∑' out, Pr{let x ← (interp tg initial model (next result.1)
            (remaining - sourceCost input) result.2)}[x = out] * weight tg initial out.2) _ payment _ _ hstep
          fun result hresult => ih result.1 (hnextS result hresult) _ result.2 probes' (hsupport result hresult) hsum'
      · rw [OracleComp.tsum_prEvent_pure_mul, mul_zero, add_zero]
        refine mul_le_of_le_one_left' (budget_le_one probes remaining ?_)
        have h : ((probes + remaining : ℕ) : ℝ) ≤ total := by exact_mod_cast hsum
        push_cast at h
        linarith

/-- **Weighted saturation from the start**, `HonestOkFrom`. -/
theorem saturationW_start (total : ℕ) (htotal : (total : ℝ) + 1 < spaceReal) (payment : ℝ≥0∞)
    (hpayment : ∀ probes remaining, probes + remaining + 1 ≤ total →
      payment ≤ budget probes remaining - budget probes (remaining + 1))
    {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (hok : HonestOkFrom tg initial model computation)
    (known : Knowledge ι) :
    budget 0 total + payment * wflag tg initial model computation total (DebtState.start initial known) ≤
      ∑' out, Pr{let x ← interp tg initial model computation total (DebtState.start initial known)}[x = out] *
        weight tg initial out.2 := by
  have h := saturationW tg initial model hcompat htrunc total htotal payment hpayment computation hok total
    (DebtState.start initial known) 0 (inv_start tg initial known) (by omega)
  rwa [weight_start, mul_one] at h

end SatW

/-! ### The weighted baseline -/

/-- The weighted baseline payment per digest query for a total budget `q`:
`(2 (N - q) + 1) / N^2`, about `2^-143 (1 - x)` with `x = q / N`. -/
noncomputable def baselineW (total : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * (spaceReal - total) + 1) / spaceReal ^ 2)

/-- The weighted baseline fits in every budget decrement. -/
theorem baselineW_payment (total : ℕ) (htotal : (total : ℝ) ≤ spaceReal) :
    ∀ probes remaining, probes + remaining + 1 ≤ total →
      baselineW total ≤ budget probes remaining - budget probes (remaining + 1) := by
  intro probes remaining hle
  have hreal : (probes : ℝ) + remaining + 1 ≤ total := by exact_mod_cast hle
  have hden : 0 < spaceReal - probes := by linarith
  unfold baselineW
  rw [budget, budget, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((spaceReal - probes - remaining) / (spaceReal - probes)) ^ 2 -
      ((spaceReal - probes - (remaining + 1 : ℕ)) / (spaceReal - probes)) ^ 2 =
      (2 * (spaceReal - probes - remaining) - 1) / (spaceReal - probes) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hnum : 2 * (spaceReal - total) + 1 ≤ 2 * (spaceReal - probes - remaining) - 1 := by linarith
  have hnum0 : 0 ≤ 2 * (spaceReal - total) + 1 := by linarith
  have hsq : (spaceReal - probes) ^ 2 ≤ spaceReal ^ 2 := by
    have : spaceReal - probes ≤ spaceReal := by linarith
    nlinarith
  calc (2 * (spaceReal - total) + 1) / spaceReal ^ 2 ≤ (2 * (spaceReal - total) + 1) / (spaceReal - probes) ^ 2 :=
        div_le_div_of_nonneg_left hnum0 (pow_pos hden 2) hsq
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

end FORS.Security.HiddenDebt
end

/-! ## Adv count game -/
@[expose] public section

/-! The deterministic-randomizer game at the adversary's own count. The cost program
`costGameDet` charges key generation (one tick), the adversary's raw queries and the verifier's,
and reads the signer through honest reads (free): on a fixed answer function it has the joint law of
the game's outcome and the count `keygenHashCost + adversary's own hash calls + verification's hash
calls` of `gameAfterSeedAdv` (`costGameDetH_correct`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.AdvCount

variable [Params]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView Internalize Det Short

set_option backward.isDefEq.respectTransparency false

/-! ### Two writers in either order -/

omit [Params] in
/-- Simulating with a cost writer over a log writer, or a log writer over a cost writer, gives the
same results when every query does. -/
theorem simulateQ_writer_swap {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] {ω : Type} [EmptyCollection ω] [Append ω] [LawfulAppend ω] {β : Type}
    (A : QueryImpl spec (AddWriterT Nat (WriterT ω m))) (B : QueryImpl spec (WriterT ω (AddWriterT Nat m)))
    (h : ∀ t, (A t).run.run = (fun r => ((r.1.1, r.2), r.1.2)) <$> (B t).run.run)
    (M : OracleComp spec β) :
    (simulateQ A M).run.run = (fun r => ((r.1.1, r.2), r.1.2)) <$> (simulateQ B M).run.run := by
  induction M using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure]
      exact (map_pure (f := m) (fun r : (β × ω) × Nat => ((r.1.1, r.2), r.1.2))
        ((value, ∅), (1 : Multiplicative Nat))).symm
  | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, WriterT.run_map, h, ih,
        map_bind, bind_map_left, Functor.map_map]

/-! ### The deterministic signer with honest reads -/

/-- The deterministic signer with honest reads: the randomizer base and step read from the table,
then the honest scan; nothing is charged. -/
noncomputable def signCostDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (message : Message) : OracleComp CostSpecH (Option Signature) :=
  signCostSourceLoopH parameter data message (walkStep (upperHash (rnd message))) digestAttemptLimit
    (truncateHash (rnd message))

noncomputable def costInteractionDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable) :
    QueryImpl AdvSpec (WriterT (QueryLog SigningSpec) (OracleComp CostSpecH)) :=
  QueryImpl.add (ordinaryCostSourceH.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpecH)))
    (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
      (fun message => signCostDet parameter data rnd message))

/-- The rest of the game: the adversary's and the verifier's queries charged, the signer honest. -/
noncomputable def costRestDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpecH Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteractionDet parameter data rnd) (adversary.main pk)).run
  let verified ← liftRawH (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The deterministic game at the adversary's count: key generation's tick, then `costRestDet`. -/
noncomputable def costGameDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpecH Bool := do
  HiddenCost.tick (H := HashInput) keygenHashCost
  costRestDet parameter data rnd adversary

attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  digestAttemptLimit

/-- The honest scan on a fixed answer function is the seeded scan's value, at no cost. -/
theorem fixed_signCostDetLoop (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (message : Message) (step : Randomness) (attempts : Nat) (start : Randomness) :
    simulateQ (fixedCostSource f table) (signCostSourceLoopH parameter data message step attempts start) =
      pure (evalWithAnswerFn f (seededFrom ⟨seed, prf, parameter, data.root⟩ message step attempts start)) := by
  induction attempts generalizing start with
  | zero =>
      simp only [signCostSourceLoopH, seededFrom, Seeded.signDigestLoop, pure_bind, simulateQ_pure,
        evalWithAnswerFn_pure]
  | succ attempts ih =>
      have hX : seededFrom ⟨seed, prf, parameter, data.root⟩ message step (attempts + 1) start =
          (Seeded.signAttempt ⟨seed, prf, parameter, data.root⟩ message start :
              OracleComp HashSpec (Option Index)) >>= fun result =>
                match result with
                | some _ => Seeded.finishSign ⟨seed, prf, parameter, data.root⟩ message start
                | none => seededFrom ⟨seed, prf, parameter, data.root⟩ message step attempts (start + step) := by
        simp only [seededFrom, Seeded.signDigestLoop, bind_assoc]
        refine bind_congr fun result => ?_
        cases result <;> simp
      rw [hX]
      simp only [signCostSourceLoopH, simulateQ_bind, fixedCostSourceH_liftHonest, pure_bind,
        evalWithAnswerFn_bind, eval_signAttempt]
      by_cases hland : Landed parameter (blockIndex (evalWithAnswerFn f
        (messageDigestCall parameter data.root message start firstCall : OracleComp HashSpec HashOutput)))
      · have hland' : Landed parameter (digestIndex (evalWithAnswerFn f
            (messageDigest parameter data.root message start : OracleComp HashSpec MessageDigest))) :=
          landed_full _ _
        simp only [hland, ↓reduceIte, fixed_finishCostSource,
          eval_finishSign_assembled f parameter seed data table hdata htable prf message start hland']
      · simp only [hland, ↓reduceIte, ih]

/-- The honest deterministic signer on a fixed answer function is the deterministic signer's value,
at no cost, when the table holds the answers at the randomizer-derivation inputs. -/
theorem fixed_signCostDetH (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message) (message : Message) :
    simulateQ (fixedCostSource f table) (signCostDet parameter data rnd message) =
      pure (evalWithAnswerFn f (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
        OracleComp HashSpec (Option Signature))) := by
  have hX : (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
      OracleComp HashSpec (Option Signature)) =
      (deriveRandomizer prf parameter message : OracleComp HashSpec (Randomness × Randomness)) >>= fun walk =>
        seededFrom ⟨seed, prf, parameter, data.root⟩ message walk.2 digestAttemptLimit walk.1 := by
    rw [seededSign_eq]
    rfl
  rw [hX, signCostDet, fixed_signCostDetLoop f parameter seed data table hdata htable prf,
    evalWithAnswerFn_bind, eval_deriveRandomizer, hrnd]

/-! ### Honest-signer cost program on a fixed answer function -/

theorem fixedCostSourceH_tick (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) (amount : Nat) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.tick (H := HashInput) (D := HashInput) (R := HashOutput) (ι := Coordinate) amount) =
      AddWriterT.addTell amount := by
  rw [HiddenCost.tick, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, fixedCostAnswer, QueryImpl.withAddCost, QueryImpl.withCost,
    HiddenCost.sourceCost, AddWriterT.addTell]
  simp only [← PMF.monad_pure_eq_pure, map_pure]

/-! ### The experiment at the adversary's own count -/

/-- The adversary's own hash queries. -/
def AdvHash : AdvSpec.Domain → Prop
  | .inl (.inr _) => True
  | _ => False

instance : DecidablePred AdvHash := fun input => by
  rcases input with (draw | bytes) | message <;> unfold AdvHash <;> infer_instance

/-- The verification at the adversary's count: the win and `keygenHashCost + calls + checks`. -/
noncomputable def verifyAdv (pk : PublicKey) (output : (Forgery × Nat) × QueryLog SigningSpec) :
    OracleComp OracleWorld (Bool × Nat) :=
  (fun checked => (decide (SigningTranscript.Valid output.2 ∧
      ¬SigningTranscript.Contains output.2 output.1.1) && checked.1,
    keygenHashCost + output.1.2 + checked.2)) <$>
    countHashQueries (liftM (Concrete.verify pk output.1.1.message output.1.1.signature :
      OracleComp HashSpec Bool))

/-- The deterministic game after `SK.seed` with the count `keygenHashCost + the adversary's own hash
calls + the verification's hash calls` as part of its output; the signer's calls are not counted. -/
noncomputable def gameAfterSeedAdv (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld (Bool × Nat) :=
  (liftM (FORS.Seeded.keygenFromSeed seed) : OracleComp OracleWorld _) >>= fun keys =>
    leftProgD keys.2 (Common.QueryCount.counted AdvHash (adversary.main keys.1)) >>= verifyAdv keys.1

/-- The random-oracle experiment counting key generation, the adversary's own hash calls and the
verification's, but not the signer's: whether the adversary won, and that count. -/
noncomputable def experimentAdv (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ romImpl ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
    gameAfterSeedAdv adversary)).run' ∅

theorem leftProgD_map (sk : FORS.Seeded.SecretKey) {β γ : Type} (g : β → γ) (M : OracleComp AdvSpec β) :
    leftProgD sk (g <$> M) = (fun result => (g result.1, result.2)) <$> leftProgD sk M := by
  rw [leftProgD, leftProgD, simulateQ_map, WriterT.run_map]

theorem fst_verifyAdv (pk : PublicKey) (output : (Forgery × Nat) × QueryLog SigningSpec) :
    Prod.fst <$> verifyAdv pk output = verifyPart pk (output.1.1, output.2) := by
  rw [verifyAdv, Functor.map_map, verifyPart, countHashQueries]
  conv_rhs => rw [← Common.QueryCount.counted_forget (fun input : OracleWorld.Domain => input matches .inr _)
    (liftM (Concrete.verify pk output.1.1.message output.1.1.signature : OracleComp HashSpec Bool) :
      OracleComp OracleWorld Bool)]
  rw [bind_map_left, map_eq_bind_pure_comp]
  rfl

theorem fst_gameAfterSeedAdv (adversary : Adversary) (seed : MasterSeed) :
    Prod.fst <$> gameAfterSeedAdv adversary seed = gameAfterSeedDet adversary seed := by
  rw [gameAfterSeedAdv, gameAfterSeedDet_eq]
  simp only [map_bind]
  refine bind_congr fun keys => ?_
  conv_rhs => rw [← Common.QueryCount.counted_forget AdvHash (adversary.main keys.1), leftProgD_map, bind_map_left]
  exact bind_congr fun output => fst_verifyAdv keys.1 output

theorem fst_experimentAdv (adversary : Adversary) :
    Prod.fst <$> experimentAdv adversary = (simulateQ romImpl (gameCore adversary)).run' ∅ := by
  have h : (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= gameAfterSeedDet adversary =
      Prod.fst <$> ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
        gameAfterSeedAdv adversary) := by
    simp only [map_bind, fst_gameAfterSeedAdv]
  rw [experimentAdv, gameCore_eq_sampling, h, simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

theorem fst_experiment (adversary : Adversary) :
    Prod.fst <$> experiment adversary = (simulateQ romImpl (gameCore adversary)).run' ∅ := by
  rw [experiment, ← simulateQ_countHashQueries]
  conv_rhs => rw [← Common.QueryCount.counted_forget (fun input : OracleWorld.Domain => input matches .inr _) (gameCore adversary)]
  rw [simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rfl

/-! ### The cost program has the law of the adversary-count game -/

theorem interaction_query (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable) (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (t : AdvSpec.Domain) :
    ((((Prefix.fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩)).withAddCost
        (fun t => if AdvHash t then 1 else 0)) t).run.run =
      (fun r => ((r.1.1, r.2), r.1.2)) <$>
        (((fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd)) t).run.run := by
  have hA : ∀ request : OracleWorld.Domain,
      (Prefix.fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩) (.inl request) =
        (liftM (Prefix.fixedHashWorld f request) : WriterT (QueryLog SigningSpec) PMF _) := by
    intro request
    apply WriterT.ext
    change simulateQ (Prefix.fixedHashWorld f) ((liftM (liftM (OracleWorld.query request) :
      OracleComp OracleWorld _) : WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run) = _
    rw [WriterT.run_liftM, simulateQ_map, simulateQ_spec_query, WriterT.run_liftM]
    rfl
  have hB : ∀ request : OracleWorld.Domain,
      (fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd) (.inl request) =
        (liftM (Prefix.fixedWorldCost f request) : WriterT (QueryLog SigningSpec) (AddWriterT Nat PMF) _) := by
    intro request
    change ((fixedCostSource f table).writerTMapBase
      (ordinaryCostSourceH.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpecH)))) request = _
    rw [map_lift_query, fixedCostSourceH_ordinary]
  rcases t with (draw | bytes) | message
  · simp only [QueryImpl.withAddCost_apply, hA, hB]
    simp [Prefix.fixedWorldCost, Prefix.fixedHashWorld, AdvHash, QueryImpl.withAddCost_apply, WriterT.run_liftM,
      AddWriterT.addTell]
  · simp only [QueryImpl.withAddCost_apply, hA, hB]
    simp [Prefix.fixedWorldCost, Prefix.fixedHashWorld, AdvHash, QueryImpl.withAddCost_apply, WriterT.run_liftM,
      AddWriterT.addTell]
  · have hA' : (Prefix.fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩)
        (.inr message) = ((Prefix.fixedHashWorld f).writerTMapBase
          (signingOracle ⟨seed, prf, parameter, data.root⟩)) message := rfl
    have hB' : (fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd) (.inr message) =
        ((fixedCostSource f table).writerTMapBase (QueryImpl.withLogging (spec := SigningSpec)
          (m := OracleComp CostSpecH) (fun message => signCostDet parameter data rnd message))) message := rfl
    simp only [QueryImpl.withAddCost_apply, hA', hB']
    rw [signingOracle, map_logging_query, map_logging_query]
    simp only [fixed_signCostDetH f parameter seed data table hdata htable prf rnd hrnd,
      Prefix.fixedHashWorld_lift_hash]
    simp [AdvHash, WriterT.run_liftM, AddWriterT.addTell]
    simp only [← PMF.monad_pure_eq_pure, map_pure, ← PMF.monad_bind_eq_bind, pure_bind, List.nil_append]

theorem fixedHashWorld_verifyAdv (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (output : (Forgery × Nat) × QueryLog SigningSpec) :
    simulateQ (Prefix.fixedHashWorld f) (verifyAdv pk output) =
      PMF.pure (decide (SigningTranscript.Valid output.2 ∧ ¬SigningTranscript.Contains output.2 output.1.1) &&
          evalWithAnswerFn f (Concrete.verify pk output.1.1.message output.1.1.signature : OracleComp HashSpec Bool),
        keygenHashCost + output.1.2 +
          hashCalls f (Concrete.verify pk output.1.1.message output.1.1.signature : OracleComp HashSpec Bool)) := by
  rw [verifyAdv, simulateQ_map, Assembly.fixedHashWorld_countHashQueries, fixedWorldCost_lift_hash,
    WriterT.run_mk, ← PMF.monad_pure_eq_pure, map_pure]
  rfl

theorem fixedHashWorld_leftProgD_counted (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable) (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (M : OracleComp AdvSpec Forgery) :
    simulateQ (Prefix.fixedHashWorld f) (leftProgD ⟨seed, prf, parameter, data.root⟩ (Common.QueryCount.counted AdvHash M)) =
      (fun r => ((r.1.1, r.2), r.1.2)) <$>
        (simulateQ ((fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd)) M).run.run := by
  rw [leftProgD, QueryImpl.simulateQ_writerTMapBase_run, Common.QueryCount.simulate_withCost]
  exact simulateQ_writer_swap _ _
    (interaction_query f parameter seed data table hdata htable prf rnd hrnd) M

/-- **The adversary-count cost program is the game.** On a fixed answer function, the honest
deterministic cost game has the joint law of `gameAfterSeedAdv`'s outcome and count. -/
theorem costGameDetH_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter)
    (prf : HashOutput) (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable) (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    (simulateQ (fixedCostSource f table) (costGameDet parameter data rnd adversary)).run =
      simulateQ (Prefix.fixedHashWorld f) (gameAfterSeedAdv adversary seed) := by
  have hkeys : simulateQ (Prefix.fixedHashWorld f) (liftM (FORS.Seeded.keygenFromSeed seed) :
      OracleComp OracleWorld (PublicKey × FORS.Seeded.SecretKey)) =
      PMF.pure ((⟨data.root, parameter⟩, ⟨seed, prf, parameter, data.root⟩) :
        PublicKey × FORS.Seeded.SecretKey) := by
    rw [Prefix.fixedHashWorld_lift_hash]
    simp only [Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hparameter, hprf,
      ← hdata.root]
  rw [gameAfterSeedAdv, simulateQ_bind, hkeys, ← PMF.monad_pure_eq_pure, pure_bind, simulateQ_bind,
    fixedHashWorld_leftProgD_counted f parameter seed data table hdata htable prf rnd hrnd]
  simp only [fixedHashWorld_verifyAdv, costGameDet, costRestDet, simulateQ_bind, simulateQ_pure,
    fixedCostSourceH_tick, QueryImpl.simulateQ_writerTMapBase_run, fixedCostSourceH_liftRawH,
    fixedWorldCost_lift_hash, WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell]
  simp only [pure_bind, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  simp only [← PMF.monad_pure_eq_pure, pure_bind, map_pure, WriterT.run_pure]
  congr 2
  generalize hashCalls f (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) x.1.1.message x.1.1.signature :
    OracleComp HashSpec Bool) = h
  generalize x.2 = w
  change keygenHashCost + (Multiplicative.toAdd w + (h + 0)) = keygenHashCost + Multiplicative.toAdd w + h
  omega

/-! ### The win: `experimentAdv`'s outcome is the SUF-CMA game's -/

omit [Params] in
theorem fst_leftRun {α : Type} (oa : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    (fun result => result.1.1) <$> leftRun oa cache = (simulateQ romImpl oa).run' cache := by
  rw [leftRun, countShort]
  conv_rhs => rw [← Common.QueryCount.counted_forget ShortQuery oa]
  rw [simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- The adversary-count experiment wins exactly as often as the SUF-CMA experiment. -/
theorem winAdv_eq (adversary : Adversary) :
    Pr{let result ← experimentAdv adversary}[result.1 = true] = forgeAdvantage adversary := by
  rw [forgeAdvantage, ← prEvent_map (experimentAdv adversary) Prod.fst (fun b => b = true),
    ← prEvent_map (experiment adversary) Prod.fst (fun b => b = true), fst_experimentAdv, fst_experiment]

/-- Internalizing long inputs does not change the advantage. -/
theorem forgeAdvantage_internalize (adversary : Adversary) :
    forgeAdvantage (internalize adversary) = forgeAdvantage adversary := by
  rw [forgeAdvantage, forgeAdvantage, (evalDist_experiment_internalize adversary).prEvent_eq, prEvent_map,
    ← prEvent_map (leftRun (gameCore adversary) ∅) (fun result => result.1.1) (fun b => b = true), fst_leftRun,
    ← prEvent_map (experiment adversary) Prod.fst (fun b => b = true), fst_experiment]

/-! ### The count: at most `keygenHashCost + q + V` on every path -/

omit [Params] in
theorem counted_le_of_isQueryBoundP {ι : Type} {spec : OracleSpec ι} (selected : ι → Prop)
    [DecidablePred selected] {α : Type} (oa : OracleComp spec α) (n : Nat) (h : oa.IsQueryBoundP selected n) :
    ∀ result ∈ support (Common.QueryCount.counted selected oa), result.2 ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure value =>
      intro result hresult
      rw [Common.QueryCount.counted_pure, support_pure, Set.mem_singleton_iff] at hresult
      rw [hresult]
      exact Nat.zero_le _
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      intro result hresult
      rw [Common.QueryCount.counted_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, _, hresult⟩ := hresult
      rw [mem_support_bind_iff] at hresult
      obtain ⟨tail, htail, hresult⟩ := hresult
      rw [support_pure, Set.mem_singleton_iff] at hresult
      have := ih answer _ (h.2 answer) tail htail
      rw [hresult]
      by_cases hsel : selected input
      · simp only [hsel, ↓reduceIte] at this ⊢
        rcases h.1 with hnot | hpos
        · exact absurd hsel hnot
        · omega
      · simp only [hsel, ↓reduceIte] at this ⊢
        omega

omit [Params] in
theorem fst_mem_support_writer_run {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {ω : Type}
    [EmptyCollection ω] [Append ω] [LawfulAppend ω] {β : Type}
    (impl : QueryImpl spec (WriterT ω (OracleComp spec'))) (M : OracleComp spec β) :
    ∀ result ∈ support (simulateQ impl M).run, result.1 ∈ support M := by
  induction M using OracleComp.inductionOn with
  | pure value =>
      intro result hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hresult
      rw [hresult]
      exact mem_support_pure_iff _ _ |>.2 rfl
  | query_bind input next ih =>
      intro result hresult
      rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hresult
      obtain ⟨first, _, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨tail, htail, rfl⟩ := hresult
      exact (mem_support_bind_iff _ _ _).2 ⟨first.1, mem_support_query _ _, ih first.1 tail htail⟩

theorem isQueryBoundP_liftWorld_prob {α : Type} (computation : ProbComp α) :
    (liftWorld (liftM computation : OracleComp OracleWorld α)).IsQueryBoundP AdvHash 0 := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [liftWorld]
  | query_bind input next ih =>
      rw [liftM_bind, liftWorld, simulateQ_bind]
      change IsQueryBoundP (simulateQ liftWorldImpl (liftM (OracleWorld.query (.inl input))) >>= fun answer =>
        liftWorld (liftM (next answer))) AdvHash 0
      rw [simulateQ_spec_query]
      exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) ih

/-- Internalizing keeps the adversary's own hash-call bound. -/
theorem isQueryBoundP_internalize (adversary : Adversary) (q : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvHash q) (pk : PublicKey) :
    ((internalize adversary).main pk).IsQueryBoundP AdvHash q := by
  change ((simulateQ internalImpl (adversary.main pk)).run' ∅).IsQueryBoundP AdvHash q
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step (hq pk) (fun input cache => ?_) ∅
  rcases input with (draw | bytes) | message
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
  · by_cases hshort : IsShort bytes
    · simp only [internalImpl, hshort, ↓reduceIte]
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    · simp only [internalImpl, hshort, ↓reduceIte, StateT.run, privateRead]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact ((isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftWorld_prob _)).mono (Nat.zero_le _)
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)

omit [Params] in
theorem countHashQueries_liftM {α : Type} (computation : OracleComp HashSpec α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
      (liftM (Common.QueryCount.counted (fun _ => True) computation) : OracleComp OracleWorld (α × Nat)) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, countHashQueries, Common.QueryCount.counted_pure]
  | query_bind input next ih =>
      simp only [countHashQueries] at ih
      simp only [liftM_bind, countHashQueries]
      change Common.QueryCount.counted _ (liftM (OracleWorld.query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [Common.QueryCount.counted_query_bind, ih, liftM_bind, liftM_pure, ite_true]
      rfl

/-- **The budget.** If the adversary makes at most `q` hash calls of its own on every path and the
verifier at most `V`, every run of `experimentAdv` counts at most `keygenHashCost + q + V`. -/
theorem experimentAdv_count_le (adversary : Adversary) (q V : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V) :
    ∀ result ∈ support (experimentAdv adversary), result.2 ≤ keygenHashCost + q + V := by
  intro result hresult
  have hgame := support_simulateQ_run'_subset romImpl _ ∅ hresult
  rw [mem_support_bind_iff] at hgame
  obtain ⟨seed, _, hgame⟩ := hgame
  rw [gameAfterSeedAdv, mem_support_bind_iff] at hgame
  obtain ⟨keys, _, hgame⟩ := hgame
  rw [mem_support_bind_iff] at hgame
  obtain ⟨output, houtput, hverify⟩ := hgame
  have hcalls := counted_le_of_isQueryBoundP AdvHash _ q (hq keys.1) _
    (fst_mem_support_writer_run _ _ output houtput)
  rw [verifyAdv, support_map] at hverify
  obtain ⟨checked, hchecked, rfl⟩ := hverify
  rw [countHashQueries_liftM] at hchecked
  have hchecks := counted_le_of_isQueryBoundP (fun _ => True) _ V (hV _ _ _) _
    (mem_support_of_mem_support_liftComp _ _ _ hchecked)
  show keygenHashCost + output.1.2 + checked.2 ≤ _
  omega

/-! ### The internalized game as an average of fixed-function games -/

theorem OnlyAdv.countedAdv {β : Type} (M : OracleComp AdvSpec β) (h : OnlyAdv M) :
    OnlyAdv (Common.QueryCount.counted AdvHash M) := by
  induction M using OracleComp.inductionOn with
  | pure value => rw [Common.QueryCount.counted_pure]; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      rw [Common.QueryCount.counted_query_bind, OnlyAdv, isQueryBoundP_query_bind_iff]
      refine ⟨h.1, fun answer => ?_⟩
      have hnext : OnlyAdv (next answer) := by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      have hbind : OnlyAdv (Common.QueryCount.counted AdvHash (next answer) >>= fun result =>
          (pure (result.1, (if AdvHash input then 1 else 0) + result.2) : OracleComp AdvSpec (β × Nat))) :=
        OnlyAdv.bind (ih answer hnext) (fun _ => by simp [OnlyAdv])
      split <;> simpa [OnlyAdv] using hbind

theorem OnlyW.gameAfterSeedAdv_internalize (adversary : Adversary) (seed : MasterSeed) :
    OnlyW (gameAfterSeedAdv (internalize adversary) seed) := by
  refine OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)) (fun keys => ?_)
  refine OnlyW.bind (OnlyW.gameImplDet keys.2 _
    (OnlyAdv.countedAdv _ (OnlyAdv.map _ (OnlyAdv.internal _ _)))) (fun output => ?_)
  exact OnlyW.map _ (Assembly.OnlyW.counted _ _ (OnlyW.liftHash (Short.Only.verify _ _ _)))

open SeedModel _root_.FORS.Security.Graph Assembly Eager in
noncomputable local instance advLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

open SeedModel _root_.FORS.Security.Graph Assembly Eager in
/-- The internalized adversary-count experiment as an average of fixed-function games. -/
theorem evalDist_experimentAdv_fixed (adversary : Adversary) :
    experimentAdv (internalize adversary) =ᵈ (do
      let material ← sampleMaterial
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache material seed answers) table))
        (gameAfterSeedAdv (internalize adversary) seed) : ProbComp (Bool × Nat)) := by
  rw [experimentAdv]
  refine (evalDist_seeded_prepared _).trans ?_
  refine EvalDistEq.bind_right _ (fun material => EvalDistEq.bind_right _ (fun seed => ?_))
  refine (evalDist_graph_continuation (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) _ (PrunedGraph.active (parameter material))
    (PrunedGraph.initialLabels (parameter material) (GraphCorrectness.materialSurrogates material))
    _ (material_freshStructural (parameter material) seed material)).trans ?_
  refine EvalDistEq.bind_right _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _ (OnlyW.gameAfterSeedAdv_internalize adversary seed) _

end FORS.Security.AdvCount
end

/-! ## Until seed h -/
@[expose] public section

section

/-! The "identical until a marked input" comparison (`UntilSeed`) for the cost interface with
honest reads (`GraphView.CostSpecH`). An honest read reads the answer function but is not recorded
in the trace, so the comparison holds for computations whose honest reads are all unmarked
(`HonestUnmarked`): an unmarked read reads the same answer under both functions. The honest
signer reads message-digest inputs and counter-search trials only (`honestUnmarked_signCostSourceH`),
none of which carries the seed. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Stop

variable [Params]

open Completeness HiddenCost GraphView Concrete

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

/-- `fixedCostP` with honest reads: an honest read reads the fixed function at its raw input. -/
noncomputable def fixedCostPH (f : HashInput → HashOutput) (table : HiddenGraph.Table) :
    QueryImpl CostSpecH ProbComp
  | .inl (.inl draw) => liftM (unifSpec.query draw)
  | .inl (.inr (.inl input)) => pure (f input)
  | .inl (.inr (.inr coordinate)) => pure (table coordinate)
  | .inr (.inl _) => pure ()
  | .inr (.inr honest) => pure (f honest)

noncomputable def costRunH {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp CostSpecH α) : ProbComp (α × List (Entry HashInput)) :=
  simulateQ (fixedCostPH f table) (trace computation)

theorem costRunH_pure {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table) (value : α) :
    costRunH f table (pure value) = pure (value, []) := by
  simp [costRunH, trace_pure]

theorem costRunH_query_bind {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (input : CostSpecH.Domain) (next : CostSpecH.Range input → OracleComp CostSpecH α) :
    costRunH f table (liftM (CostSpecH.query input) >>= next) =
      fixedCostPH f table input >>= fun answer =>
        (fun result => (result.1, recorded input ++ result.2)) <$> costRunH f table (next answer) := by
  rw [costRunH, trace_query_bind, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_map, costRunH]

/-- The writer cost of `fixedCostSource` is the cost of the recorded trace. -/
theorem run_withAddCost_trace {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (impl : QueryImpl CostSpecH m) (computation : OracleComp CostSpecH α) :
    (simulateQ (impl.withAddCost sourceCost) computation).run =
      (fun result => (result.1, Multiplicative.ofAdd (traceCost result.2))) <$>
        simulateQ impl (trace computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [trace_pure, traceCost]
  | query_bind input next ih =>
      rw [trace_query_bind, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
        WriterT.run_bind, QueryImpl.withAddCost_apply]
      simp only [WriterT.run_bind, map_bind, simulateQ_map, ih]
      simp [map_eq_bind_pure_comp, bind_assoc, traceCost_append,
        recorded_cost, ← ofAdd_add]

/-- `fixedCostSource`'s run is the cost run's, its cost the recorded trace's. -/
theorem evalDist_fixedCostSource {α : Type} (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (computation : OracleComp CostSpecH α) :
    ((simulateQ (fixedCostSource f table) computation).run) =ᵈ ((fun result =>
        (result.1, Multiplicative.ofAdd (traceCost result.2))) <$> costRunH f table computation) := by
  rw [fixedCostSource, run_withAddCost_trace, costRunH]
  refine EvalDistEq.map ?_ _
  refine Assembly.evalDist_simulateQ_congr _ _ (fun input => ?_) _
  rcases input with (draw | (bytes | coordinate)) | (_ | honest)
  · exact (Assembly.evalDistEq_unifQuery_pmf draw).symm
  · exact evalDist_liftM_id (f bytes)
  · exact evalDist_liftM_id (table coordinate)
  · exact Assembly.evalDistEq_pure ()
  · exact evalDist_liftM_id (f honest)

theorem hits_append_recorded (marked : HashInput → Prop) (input : CostSpecH.Domain)
    (entries : List (Entry HashInput))
    (hinput : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes) :
    Hits marked (recorded input ++ entries) ↔ Hits marked entries := by
  constructor
  · rintro ⟨bytes, hmem, hmarked⟩
    rw [List.mem_append] at hmem
    rcases hmem with hrec | htail
    · rcases input with (draw | (other | coordinate)) | (amount | honest) <;> simp [recorded] at hrec
      subst other
      exact absurd hmarked (hinput bytes rfl)
    · exact ⟨bytes, htail, hmarked⟩
  · rintro ⟨bytes, hmem, hmarked⟩
    exact ⟨bytes, List.mem_append_right _ hmem, hmarked⟩

/-! ### Honest reads off the marked inputs -/

/-- No honest read of the computation reads a marked input. -/
def HonestUnmarked (marked : HashInput → Prop) {α : Type} (computation : OracleComp CostSpecH α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next => (∀ honest, input = .inr (.inr honest) → ¬marked honest) ∧ ∀ value, next value)
    computation

theorem honestUnmarked_query_bind (marked : HashInput → Prop) {α : Type} (input : CostSpecH.Domain)
    (next : CostSpecH.Range input → OracleComp CostSpecH α) :
    HonestUnmarked marked (liftM (CostSpecH.query input) >>= next) ↔
      (∀ honest, input = .inr (.inr honest) → ¬marked honest) ∧ ∀ value, HonestUnmarked marked (next value) :=
  Iff.rfl

/-- **Identical until a marked input, with honest reads.** Changing the answer function on
marked inputs costs at most the probability that the trace records a marked raw input, when no
honest read is marked. -/
theorem probEvent_costRunH_le {α : Type} (f f₀ : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (hagree : ∀ input, ¬marked input → f input = f₀ input)
    (computation : OracleComp CostSpecH α) (hhonest : HonestUnmarked marked computation)
    (event : α × List (Entry HashInput) → Prop) :
    Pr{let x ← costRunH f table computation}[event x] ≤
      Pr{let x ← costRunH f₀ table computation}[event x] +
        Pr{let result ← costRunH f₀ table computation}[Hits marked result.2] := by
  induction computation using OracleComp.inductionOn generalizing event with
  | pure value => simp [costRunH_pure]
  | query_bind input next ih =>
      obtain ⟨hhere, hrest⟩ := (honestUnmarked_query_bind marked input next).1 hhonest
      by_cases hmarked : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes
      · obtain ⟨bytes, rfl, hbytes⟩ := hmarked
        have hone : Pr{let result ← costRunH f₀ table (liftM (CostSpecH.query (.inl (.inr (.inl bytes)))) >>= next)}[Hits marked result.2] = 1 := by
          refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
          rw [costRunH_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨answer, _, hmap⟩ := hresult
          rw [support_map] at hmap
          obtain ⟨tail, _, rfl⟩ := hmap
          exact ⟨bytes, by simp [recorded], hbytes⟩
        rw [hone]
        exact (prEvent_le_one _).trans (le_add_self)
      · have hsame : fixedCostPH f table input = fixedCostPH f₀ table input := by
          rcases input with (draw | (bytes | coordinate)) | (amount | honest)
          · rfl
          · simp only [fixedCostPH]
            rw [hagree bytes (fun h => hmarked ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
          · simp only [fixedCostPH]
            rw [hagree honest (hhere honest rfl)]
        have hnot : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => hmarked ⟨bytes, heq, h⟩
        rw [costRunH_query_bind, costRunH_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        rw [← tsum_add]
        refine tsum_le_tsum (fun answer => ?_)
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        have h := ih answer (hrest answer) (event ∘ fun result : α × List (Entry HashInput) =>
          (result.1, recorded input ++ result.2))
        simp only [hits_append_recorded marked input _ hnot]
        simpa only [Function.comp_def] using h

/-! ### Capping the original budget, with honest reads -/

theorem capH_pure {α : Type} (value : α) (budget : Nat) :
    cap (pure value : OracleComp CostSpecH α) budget = pure (some value) := rfl

theorem capH_query_bind {α : Type} (input : CostSpecH.Domain)
    (next : CostSpecH.Range input → OracleComp CostSpecH α) (budget : Nat) :
    cap (liftM (CostSpecH.query input) >>= next) budget =
      if sourceCost input ≤ budget then
        liftM (CostSpecH.query input) >>= fun value => cap (next value) (budget - sourceCost input)
      else pure none := rfl

/-- Runs within the budget are runs of the capped program, with honest reads. -/
theorem probEvent_costRunH_le_cap {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp CostSpecH α) (budget : Nat) (event : α → Prop) :
    Pr{let result ← costRunH f table computation}[event result.1 ∧ traceCost result.2 ≤ budget] ≤
      Pr{let result ← costRunH f table (cap computation budget)}[∃ value, result.1 = some value ∧ event value] := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value =>
      rw [capH_pure, costRunH_pure, costRunH_pure]
      simp [traceCost]
  | query_bind input next ih =>
      rw [capH_query_bind]
      split
      · rename_i hcost
        rw [costRunH_query_bind, costRunH_query_bind]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine tsum_le_tsum (fun answer => mul_le_mul' le_rfl ?_)
        refine le_trans (prEvent_mono_of_support _ _ _ ?_) (ih answer (budget - sourceCost input))
        intro result _ hresult
        refine ⟨hresult.1, ?_⟩
        have h : traceCost (recorded input ++ result.2) ≤ budget := hresult.2
        rw [traceCost_append, recorded_cost] at h
        omega
      · rename_i hcost
        rw [costRunH_query_bind]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine le_trans (le_of_eq ?_) bot_le
        refine tsum_eq_zero_iff.2 (fun answer => ?_)
        rw [mul_eq_zero]
        right
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun result _ hresult => ?_
        have h : traceCost (recorded input ++ result.2) ≤ budget := hresult.2
        rw [traceCost_append, recorded_cost] at h
        omega

/-! ### The honest signer reads no marked input -/

theorem honestUnmarked_pure (marked : HashInput → Prop) {α : Type} (value : α) :
    HonestUnmarked marked (pure value : OracleComp CostSpecH α) := trivial

theorem honestUnmarked_bind (marked : HashInput → Prop) {α β : Type} {first : OracleComp CostSpecH α}
    {next : α → OracleComp CostSpecH β} (hfirst : HonestUnmarked marked first)
    (hnext : ∀ value, HonestUnmarked marked (next value)) :
    HonestUnmarked marked (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc]
      obtain ⟨hin, hrest⟩ := (honestUnmarked_query_bind marked input rest).1 hfirst
      exact (honestUnmarked_query_bind marked input _).2 ⟨hin, fun value => ih value (hrest value)⟩

theorem honestUnmarked_query_of_ne (marked : HashInput → Prop) (input : CostSpecH.Domain)
    (hinput : ∀ honest, input ≠ .inr (.inr honest)) :
    HonestUnmarked marked (liftM (CostSpecH.query input) : OracleComp CostSpecH _) := by
  rw [← bind_pure (liftM (CostSpecH.query input))]
  exact (honestUnmarked_query_bind marked input _).2
    ⟨fun honest h => absurd h (hinput honest), fun _ => trivial⟩

theorem honestUnmarked_reveal (marked : HashInput → Prop) (coordinate : HiddenGraph.Coordinate) :
    HonestUnmarked marked (reveal (H := HashInput) (D := HashInput) (R := HashOutput) coordinate) :=
  honestUnmarked_query_of_ne marked _ fun _ h => by cases h

theorem honestUnmarked_sequenceFin (marked : HashInput → Prop) {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp CostSpecH α),
      (∀ i, HonestUnmarked marked (computation i)) → HonestUnmarked marked (Concrete.sequenceFin computation)
  | 0, _, _ => honestUnmarked_pure marked _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact honestUnmarked_bind marked (h 0) fun _ =>
        honestUnmarked_bind marked (honestUnmarked_sequenceFin marked (fun i : Fin n => computation i.succ)
          fun i => h i.succ) fun _ => honestUnmarked_pure marked _

theorem honestUnmarked_sequenceDep (marked : HashInput → Prop) :
    ∀ {n : ℕ} {α : Fin n → Type} (computation : (i : Fin n) → OracleComp CostSpecH (Option (α i))),
      (∀ i, HonestUnmarked marked (computation i)) → HonestUnmarked marked (sequenceDep computation)
  | 0, _, _, _ => honestUnmarked_pure marked _
  | n + 1, α, computation, h => by
      rw [sequenceDep]
      refine honestUnmarked_bind marked (h (Fin.last n)) fun last => ?_
      cases last with
      | none => exact honestUnmarked_pure marked _
      | some last =>
          refine honestUnmarked_bind marked
            (honestUnmarked_sequenceDep marked (α := fun i => α i.castSucc) (fun i => computation i.castSucc)
              fun i => h i.castSucc) fun init => ?_
          cases init with
          | none => exact honestUnmarked_pure marked _
          | some init => exact honestUnmarked_pure marked _

theorem honestUnmarked_liftCoins (marked : HashInput → Prop) {α : Type} (computation : ProbComp α) :
    HonestUnmarked marked (liftM computation : OracleComp CostSpecH α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestUnmarked_pure marked value
  | query_bind draw rest ih =>
      rw [liftM_bind]
      exact (honestUnmarked_query_bind marked (.inl (.inl draw)) _).2 ⟨fun _ h => (by cases h), ih⟩

/-- A hash computation all of whose queries are unmarked, run through honest reads, reads no
marked input. -/
theorem honestUnmarked_liftHonest (marked : HashInput → Prop) {α : Type} (computation : OracleComp HashSpec α)
    (h : computation.IsQueryBoundP marked 0) : HonestUnmarked marked (liftHonest computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestUnmarked_pure marked value
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hin : ¬marked input := by
        rcases h.1 with hnot | hzero
        · exact hnot
        · omega
      have hnext : ∀ value, (next value).IsQueryBoundP marked 0 := fun value => by
        have := h.2 value
        split at this <;> simpa using this
      have hlift : liftHonest (liftM (HashSpec.query input) >>= next) =
          HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := HiddenGraph.Coordinate) input >>=
            fun value => liftHonest (next value) := by
        simp only [liftHonest, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
          OracleQuery.input_query, id_map, honestHash]
      rw [hlift]
      exact (honestUnmarked_query_bind marked (.inr (.inr input)) _).2
        ⟨fun honest h => by cases h; exact hin, fun value => ih value (hnext value)⟩

/-- A message-digest call queries one message-digest input. -/
theorem noMarked_messageDigestCall (marked : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, ¬marked (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness)
    (call : DigestCall) :
    (messageDigestCall parameter root message randomness call : OracleComp HashSpec HashOutput).IsQueryBoundP
      marked 0 := by
  have hq : (oracleHash (messageDigestInput parameter root message randomness call) :
      OracleComp HashSpec HashOutput) = liftM (HashSpec.query (messageDigestInput parameter root message randomness call)) :=
    rfl
  rw [messageDigestCall, hq, ← bind_pure (liftM (HashSpec.query _)), isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (hmsg _ _ _ _ _), fun _ => trivial⟩

theorem noMarked_sequenceFin (marked : HashInput → Prop) {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp HashSpec α),
      (∀ i, (computation i).IsQueryBoundP marked 0) → (Concrete.sequenceFin computation).IsQueryBoundP marked 0
  | 0, _, _ => trivial
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact isQueryBoundP_bind_zero _ _ (h 0) fun _ =>
        isQueryBoundP_bind_zero _ _ (noMarked_sequenceFin marked (fun i : Fin n => computation i.succ)
          fun i => h i.succ) fun _ => trivial

theorem noMarked_messageDigest (marked : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, ¬marked (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest).IsQueryBoundP marked 0 := by
  rw [messageDigest]
  exact isQueryBoundP_bind_zero _ _ (noMarked_sequenceFin marked _ fun call =>
    noMarked_messageDigestCall marked hmsg parameter root message randomness call) fun _ => trivial

theorem noMarked_search (marked : HashInput → Prop) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (htrial : ∀ start, ¬marked (trialInput parameter lay tree leaf message start)) :
    ∀ attempts start, (ReferenceChoice.search parameter lay tree leaf message attempts start).IsQueryBoundP marked 0
  | 0, _ => by
      rw [ReferenceChoice.search]
      trivial
  | attempts + 1, start => by
      rw [search_step, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (htrial start), fun output => ?_⟩
      rw [ite_eq_right (htrial start)]
      cases TargetSum.decodeDigest (truncateHash output) with
      | none => exact noMarked_search marked parameter lay tree leaf message htrial attempts (start + 1)
      | some _ => trivial

/-- The honest signer's finish reads no marked input when message-digest inputs and counter-search
trials are unmarked. -/
theorem honestUnmarked_finishCostSourceH (marked : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, ¬marked (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (data : PublicData)
    (htrial : ∀ lay tree leaf start, ¬marked (trialInput parameter lay tree leaf (data.keyMessage lay tree leaf) start))
    (message : Message) (randomness : Randomness) :
    HonestUnmarked marked (finishCostSourceH parameter data message randomness) := by
  rw [finishCostSourceH]
  refine honestUnmarked_bind marked (honestUnmarked_liftHonest marked _
    (noMarked_messageDigest marked hmsg parameter data.root message randomness)) fun digest => ?_
  refine honestUnmarked_bind marked (honestUnmarked_sequenceDep marked _ fun lay =>
    honestUnmarked_liftHonest marked _ (noMarked_search marked parameter lay _ _ _
      (htrial lay _ _) _ _)) fun found => ?_
  cases found with
  | none => exact honestUnmarked_pure marked _
  | some found =>
      refine honestUnmarked_bind marked (honestUnmarked_sequenceFin marked _ fun lay =>
        honestUnmarked_sequenceFin marked _ fun chain => honestUnmarked_reveal marked _) fun values => ?_
      refine honestUnmarked_bind marked (honestUnmarked_sequenceFin marked _ fun κ => ?_)
        fun _ => honestUnmarked_pure marked _
      rw [treeCostSourceH]
      exact honestUnmarked_bind marked (honestUnmarked_sequenceFin marked _ fun _ =>
        honestUnmarked_reveal marked _) fun _ => honestUnmarked_pure marked _

/-- The honest scan from any start reads no marked input when message-digest inputs and
counter-search trials are unmarked. -/
theorem honestUnmarked_signCostSourceLoopH_of_unmarked (marked : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, ¬marked (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (data : PublicData)
    (htrial : ∀ lay tree leaf start, ¬marked (trialInput parameter lay tree leaf (data.keyMessage lay tree leaf) start))
    (message : Message) (step : Randomness) :
    ∀ attempts randomness,
      HonestUnmarked marked (signCostSourceLoopH parameter data message step attempts randomness) := by
  intro attempts
  induction attempts with
  | zero => intro randomness; rw [signCostSourceLoopH]; exact honestUnmarked_pure marked _
  | succ attempts ih =>
      intro randomness
      rw [signCostSourceLoopH]
      refine honestUnmarked_bind marked (honestUnmarked_liftHonest marked _
        (noMarked_messageDigestCall marked hmsg parameter data.root message randomness firstCall))
        fun first => ?_
      split
      · exact honestUnmarked_finishCostSourceH marked hmsg parameter data htrial message randomness
      · exact ih (randomness + step)

/-- **The honest signer reads no marked input** when message-digest inputs and counter-search
trials are unmarked. -/
theorem honestUnmarked_signCostSourceH (marked : HashInput → Prop)
    (hmsg : ∀ parameter root message randomness call, ¬marked (messageDigestInput parameter root message randomness call))
    (parameter : PublicParameter) (data : PublicData)
    (htrial : ∀ lay tree leaf start, ¬marked (trialInput parameter lay tree leaf (data.keyMessage lay tree leaf) start))
    (message : Message) :
    HonestUnmarked marked (signCostSourceH parameter data message) := by
  rw [signCostSourceH]
  exact honestUnmarked_bind marked (honestUnmarked_liftCoins marked _) fun start =>
    honestUnmarked_signCostSourceLoopH_of_unmarked marked hmsg parameter data htrial message _ _ start

/-! ### The marked inputs and the signer's: lengths -/

theorem keyMessage_length (data : PublicData) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    (data.keyMessage lay tree leaf).length = 18 := by
  unfold PublicData.keyMessage
  split <;> exact valueBytes_length _

/-- A counter-search trial of a key's message: 62 bytes. -/
theorem trialInput_keyMessage_length (parameter : PublicParameter) (data : PublicData) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (start : ℕ) :
    (trialInput parameter lay tree leaf (data.keyMessage lay tree leaf) start).length = 62 := by
  rw [trialInput, tweakableHashInput_length, List.length_append, keyMessage_length, bytesBE_length]

/-- An input naming the seed: 72 bytes (`PK.seed || ADRS || SK.seed`) or 65
(`leanSPHINCS || ADRS_keys(d) || SK.seed`). -/
theorem seedHit_length {input : HashInput} {seed : MasterSeed} (h : SeedGuess.SeedHit input seed) :
    input.length = 72 ∨ input.length = 65 := by
  rcases h with ⟨parameter, domain, rfl⟩ | ⟨domain, rfl⟩
  · left
    exact keygenHashInput_length _ _ _
  · right
    exact keySeedInput_length _ _

/-- **The honest signer reads no input of a marked length**: a marker that holds only at 65, 72 or
128 bytes (the seed's inputs, `SeedGuess.SeedHit`, and the randomizer's, `randomizerHashInput`)
marks no honest read of the signer. -/
theorem honestUnmarked_signCostSourceH_of_length (marked : HashInput → Prop)
    (hlength : ∀ input, marked input → input.length = 65 ∨ input.length = 72 ∨ input.length = 128)
    (parameter : PublicParameter) (data : PublicData) (message : Message) :
    HonestUnmarked marked (signCostSourceH parameter data message) :=
  honestUnmarked_signCostSourceH marked
    (fun parameter root message randomness call h => by
      have := hlength _ h
      rw [messageDigestInput_length] at this
      omega)
    parameter data
    (fun lay tree leaf start h => by
      have := hlength _ h
      rw [trialInput_keyMessage_length] at this
      omega)
    message

end FORS.Security.Stop

end
end

/-! ## Win value adv -/
@[expose] public section

/-! `DetValue` for the cost interface with honest reads (`CostSpecH`): the budgeted win value
`valH` of a program on a fixed answer function, the adversary's interaction with the honest
deterministic signer (`advDet`) and with the honest fresh-randomizer signer (`advRand`), and
`win_avg_le`: with uniform base randomizers the deterministic game wins at most as often as the
fresh-randomizer game of the memoizing adversary. The signer reads honestly and is never charged,
so averaging a base randomizer is an equality (no derivation tick). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.AdvCount

variable [Params]

open HiddenCost GraphView Stop DetValue

attribute [local instance] Classical.propDecidable

variable (g : HashInput → HashOutput) (c : HiddenGraph.Table)

/-- The probability that the budget-capped run returns a value satisfying `E`. -/
noncomputable def valH {α : Type} (E : α → Prop) (P : OracleComp CostSpecH α) (b : ℕ) : ℝ≥0∞ :=
  Pr{let r ← costRunH g c (cap P b)}[∃ v, r.1 = some v ∧ E v]

theorem valH_pure {α : Type} (E : α → Prop) (v : α) (b : ℕ) :
    valH g c E (pure v) b = if E v then 1 else 0 := by
  rw [valH, capH_pure, costRunH_pure, prEvent_pure]
  by_cases h : E v
  · simp [h]
  · simp [h]

theorem valH_query_bind {α : Type} (E : α → Prop) (i : CostSpecH.Domain)
    (k : CostSpecH.Range i → OracleComp CostSpecH α) (b : ℕ) :
    valH g c E (liftM (CostSpecH.query i) >>= k) b =
      if sourceCost i ≤ b then
        ∑' a, Pr{let x ← fixedCostPH g c i}[x = a] * valH g c E (k a) (b - sourceCost i)
      else 0 := by
  rw [valH, capH_query_bind]
  split
  · rw [costRunH_query_bind, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun a => ?_
    rw [prEvent_map]
    rfl
  · rw [costRunH_pure, prEvent_pure]
    simp

theorem valH_mono {α : Type} (E : α → Prop) (P : OracleComp CostSpecH α) :
    ∀ b b', b ≤ b' → valH g c E P b ≤ valH g c E P b' := by
  induction P using OracleComp.inductionOn with
  | pure v => intro b b' _; rw [valH_pure, valH_pure]
  | query_bind i k ih =>
      intro b b' hb
      rw [valH_query_bind, valH_query_bind]
      split
      · rename_i hcost
        rw [ite_eq_left (hcost.trans hb)]
        exact tsum_le_tsum fun a => mul_le_mul' le_rfl (ih a _ _ (by omega))
      · exact bot_le

/-- Averaging a family of continuations after a common program. -/
theorem valH_bind_le_avg {ρ α β : Type} (E : β → Prop) (w : ρ → ℝ≥0∞)
    (P : OracleComp CostSpecH α) (k : ρ → α → OracleComp CostSpecH β) (k' : α → OracleComp CostSpecH β)
    (h : ∀ x ∈ support (simulateQ (fixedCostPH g c) P), ∀ b',
      ∑' R, w R * valH g c E (k R x) b' ≤ valH g c E (k' x) b') :
    ∀ b, ∑' R, w R * valH g c E (P >>= k R) b ≤ valH g c E (P >>= k') b := by
  induction P using OracleComp.inductionOn with
  | pure x =>
      intro b
      simp only [pure_bind]
      exact h x (by simp) b
  | query_bind i p ih =>
      intro b
      simp only [bind_assoc]
      rw [valH_query_bind]
      simp_rw [valH_query_bind]
      split
      · rename_i hcost
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_le_tsum fun a => ?_
        simp_rw [mul_left_comm (w _), ENNReal.tsum_mul_left]
        by_cases ha : a ∈ support (fixedCostPH g c i)
        · refine mul_le_mul' le_rfl (ih a (fun x hx b' => h x ?_ b') _)
          rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
          exact ⟨a, ha, hx⟩
        · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
          simp
      · simp

/-- A continuation comparison on the support of a common program. -/
theorem valH_bind_mono {α β : Type} (E : β → Prop)
    (P : OracleComp CostSpecH α) (k k' : α → OracleComp CostSpecH β)
    (h : ∀ x ∈ support (simulateQ (fixedCostPH g c) P), ∀ b', valH g c E (k x) b' ≤ valH g c E (k' x) b')
    (b : ℕ) : valH g c E (P >>= k) b ≤ valH g c E (P >>= k') b := by
  have := valH_bind_le_avg g c E (fun _ : Unit => (1 : ℝ≥0∞)) P (fun _ => k) k'
    (fun x hx b' => by simpa using h x hx b') b
  simpa using this

/-- A program all of whose outputs lead to a value at most `V0` for every smaller budget. -/
theorem valH_bind_le_of {α β : Type} (E : β → Prop)
    (P : OracleComp CostSpecH α) (k : α → OracleComp CostSpecH β) (V0 : ℝ≥0∞) :
    ∀ b, (∀ x ∈ support (simulateQ (fixedCostPH g c) P), ∀ b' ≤ b, valH g c E (k x) b' ≤ V0) →
      valH g c E (P >>= k) b ≤ V0 := by
  induction P using OracleComp.inductionOn with
  | pure x =>
      intro b h
      simpa using h x (by simp) b le_rfl
  | query_bind i p ih =>
      intro b h
      rw [bind_assoc, valH_query_bind]
      split
      · calc
          _ ≤ ∑' a, Pr{let x ← fixedCostPH g c i}[x = a] * V0 := by
            refine tsum_le_tsum fun a => ?_
            by_cases ha : a ∈ support (fixedCostPH g c i)
            · refine mul_le_mul' le_rfl (ih a _ fun x hx b' hb' => h x ?_ b' (by omega))
              rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
              exact ⟨a, ha, hx⟩
            · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
              simp
          _ ≤ V0 := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)
      · exact bot_le

/-- Lifted private randomness is averaged with its own law. -/
theorem valH_liftProb_bind {γ α : Type} (E : α → Prop) (p : ProbComp γ)
    (k : γ → OracleComp CostSpecH α) (b : ℕ) :
    valH g c E ((liftM p : OracleComp CostSpecH γ) >>= k) b = ∑' x, Pr{let y ← p}[y = x] * valH g c E (k x) b := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftM_pure, pure_bind, OracleComp.tsum_prEvent_pure_mul]
  | query_bind draw next ih =>
      rw [liftM_bind, bind_assoc]
      change valH g c E (liftM (CostSpecH.query (.inl (.inl draw))) >>= fun a =>
        (liftM (next a) : OracleComp CostSpecH γ) >>= k) b = _
      rw [valH_query_bind]
      show (if (0 : ℕ) ≤ b then ∑' a : Fin (draw + 1),
          Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = a] *
            valH g c E ((liftM (next a) : OracleComp CostSpecH γ) >>= k) (b - 0) else 0) = _
      rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun a => ?_
      rw [ih a]

/-! ### One message: a derived randomizer base read once is a fresh uniform start -/

/-- Averaging the planted base `R0` of one message, its step fixed: the honest deterministic
signer (the scan from the base, nothing charged) wins as often as the scan from a uniform start. -/
theorem row_le {α : Type} (E : α → Prop) (parameter : PublicParameter) (data : PublicData)
    (message : Message) (k : Option Signature → OracleComp CostSpecH α) (n b : ℕ) :
    ∑' r, Pr{let z ← ($ᵗ Randomness : ProbComp Randomness)}[z = r] *
        valH g c E (signCostSourceLoopH parameter data message (data.step message) n r >>= k) b =
      valH g c E (((liftM ($ᵗ Randomness : ProbComp Randomness) : OracleComp CostSpecH Randomness) >>=
        fun start => signCostSourceLoopH parameter data message (data.step message) n start) >>= k) b := by
  rw [bind_assoc, valH_liftProb_bind]

/-! ### The adversary's interaction as a cost program -/

open Internalize ForsPotential

noncomputable def finishBool (parameter : PublicParameter) (data : PublicData) (L : QueryLog SigningSpec)
    (forgery : Forgery) : OracleComp CostSpecH Bool := do
  let verified ← liftRawH (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message
    forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid L ∧ ¬SigningTranscript.Contains L forgery) && verified

/-- The rest of the deterministic game from an adversary computation and a log prefix. -/
noncomputable def advDet (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (M : OracleComp AdvSpec Forgery) (L : QueryLog SigningSpec) : OracleComp CostSpecH Bool :=
  (simulateQ (costInteractionDet parameter data rnd) M).run >>= fun r =>
    finishBool parameter data (L ++ r.2) r.1

/-- The rest of the fresh-randomizer game from an adversary computation and a log prefix. -/
noncomputable def advRand (parameter : PublicParameter) (data : PublicData)
    (M : OracleComp AdvSpec Forgery) (L : QueryLog SigningSpec) : OracleComp CostSpecH Bool :=
  (simulateQ (costInteractionH parameter data) M).run >>= fun r =>
    finishBool parameter data (L ++ r.2) r.1

theorem costRestDetH_eq (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (adversary : Adversary) :
    costRestDet parameter data rnd adversary =
      advDet parameter data rnd (adversary.main ⟨data.root, parameter⟩) [] := by
  unfold costRestDet advDet finishBool
  refine bind_congr fun r => ?_
  rcases r with ⟨forgery, log⟩
  simp only [List.nil_append]

theorem costRestH_eq (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    costRest parameter data adversary = advRand parameter data (adversary.main ⟨data.root, parameter⟩) [] := by
  unfold costRest advRand finishBool
  refine bind_congr fun r => ?_
  rcases r with ⟨forgery, log⟩
  simp only [List.nil_append]

theorem advDetH_pure (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (forgery : Forgery) (L : QueryLog SigningSpec) :
    advDet parameter data rnd (pure forgery) L = finishBool parameter data L forgery := by
  unfold advDet
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

theorem advRandH_pure (parameter : PublicParameter) (data : PublicData)
    (forgery : Forgery) (L : QueryLog SigningSpec) :
    advRand parameter data (pure forgery) L = finishBool parameter data L forgery := by
  unfold advRand
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

theorem advDetH_world (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (t : OracleWorld.Domain) (next : OracleWorld.Range t → OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) :
    advDet parameter data rnd (liftM (AdvSpec.query (.inl t)) >>= next) L =
      ordinaryCostSourceH t >>= fun v => advDet parameter data rnd (next v) L := by
  unfold advDet
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> ordinaryCostSourceH t) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advRandH_world (parameter : PublicParameter) (data : PublicData)
    (t : OracleWorld.Domain) (next : OracleWorld.Range t → OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) :
    advRand parameter data (liftM (AdvSpec.query (.inl t)) >>= next) L =
      ordinaryCostSourceH t >>= fun v => advRand parameter data (next v) L := by
  unfold advRand
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> ordinaryCostSourceH t) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advDetH_sign (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (message : Message) (next : Option Signature → OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) :
    advDet parameter data rnd (liftM (AdvSpec.query (.inr message)) >>= next) L =
      signCostDet parameter data rnd message >>= fun r =>
        advDet parameter data rnd (next r) (L ++ [⟨message, r⟩]) := by
  unfold advDet
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
      (fun message => signCostDet parameter data rnd message) message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

theorem advRandH_sign (parameter : PublicParameter) (data : PublicData)
    (message : Message) (next : Option Signature → OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) :
    advRand parameter data (liftM (AdvSpec.query (.inr message)) >>= next) L =
      signCostSourceH parameter data message >>= fun r =>
        advRand parameter data (next r) (L ++ [⟨message, r⟩]) := by
  unfold advRand
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
      (fun message => signCostSourceH parameter data message) message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

/-- A program that never signs a message of `S` reads no randomizer base of `S`. -/
theorem advDetH_update (parameter : PublicParameter) (data : PublicData) :
    ∀ (M : OracleComp AdvSpec Forgery) (S : List Message) (L : QueryLog SigningSpec) (rnd : Det.RTable)
      (m : Message) (row : HashOutput), NoRepeat M S → m ∈ S →
      advDet parameter data (Function.update rnd m row) M L = advDet parameter data rnd M L := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery => intro S L rnd m row _ _; rw [advDetH_pure, advDetH_pure]
  | query_bind t next ih =>
      intro S L rnd m row hnr hm
      rcases t with t | m'
      · rw [advDetH_world, advDetH_world]
        exact bind_congr fun v => ih v S L rnd m row (hnr v) hm
      · obtain ⟨hnot, hrest⟩ := hnr
        have hne : m' ≠ m := fun heq => hnot (heq ▸ hm)
        rw [advDetH_sign, advDetH_sign]
        have hsign : signCostDet parameter data (Function.update rnd m row) m' =
            signCostDet parameter data rnd m' := by
          unfold signCostDet
          rw [Function.update_of_ne hne]
        rw [hsign]
        exact bind_congr fun r => ih r (S ++ [m']) _ rnd m row (hrest r) (List.mem_append_left _ hm)

attribute [local irreducible] digestAttemptLimit

/-- **Averaging the derived base randomizers.** For a program that never repeats a request, the
deterministic game whose base randomizers are uniform and whose step halves are those of `data`
wins (within budget) at most as often as the fresh-randomizer game. The step halves are ones that a
randomizer output holds (`hsteps`). -/
theorem avg_advDet (E : Bool → Prop) (parameter : PublicParameter) (data : PublicData)
    (hsteps : ∀ m, Det.clipHigh (data.steps m) = data.steps m) :
    ∀ (M : OracleComp AdvSpec Forgery) (S : List Message) (L : QueryLog SigningSpec), NoRepeat M S → ∀ b,
      ∑' lows, Pr{let z ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[z = lows] *
          valH g c E (advDet parameter data (Det.joinTable lows data.steps) M L) b ≤
        valH g c E (advRand parameter data M L) b := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro S L _ b
      simp only [advDetH_pure, advRandH_pure]
      exact tsum_prob_mul_le _ _
  | query_bind t next ih =>
      intro S L hnr b
      rcases t with t | m
      · simp only [advDetH_world, advRandH_world]
        exact valH_bind_le_avg g c E _ _ _ _ (fun v _ b' => ih v S L (hnr v) b') b
      · obtain ⟨_, hrest⟩ := hnr
        simp only [advDetH_sign, advRandH_sign]
        rw [tsum_uniform_update m]
        have hloc : ∀ (low : Randomness) (lows : Det.LTable),
            (signCostDet parameter data (Det.joinTable (Function.update lows m low) data.steps) m >>= fun r =>
              advDet parameter data (Det.joinTable (Function.update lows m low) data.steps) (next r)
                (L ++ [⟨m, r⟩])) =
            (signCostSourceLoopH parameter data m (data.step m) digestAttemptLimit low >>= fun r =>
              advDet parameter data (Det.joinTable lows data.steps) (next r) (L ++ [⟨m, r⟩])) := by
          intro low lows
          rw [Det.joinTable_update]
          unfold signCostDet
          rw [Function.update_self, Det.truncateHash_joinHalves, Det.upperHash_joinHalves, hsteps m]
          exact bind_congr fun r => advDetH_update parameter data (next r) (S ++ [m]) _ _ m _ (hrest r)
            (List.mem_append_right _ (List.mem_singleton_self m))
        simp_rw [hloc]
        calc
          _ ≤ ∑' low, Pr{let z ← ($ᵗ Randomness : ProbComp Randomness)}[z = low] *
                valH g c E (signCostSourceLoopH parameter data m (data.step m) digestAttemptLimit low >>= fun r =>
                  advRand parameter data (next r) (L ++ [⟨m, r⟩])) b := by
            refine tsum_le_tsum fun low => mul_le_mul' le_rfl ?_
            exact valH_bind_le_avg g c E _ _ _ _ (fun r _ b' => ih r (S ++ [m]) _ (hrest r) b') b
          _ ≤ _ := by
            rw [signCostSourceH]
            exact (row_le g c E parameter data m _ digestAttemptLimit b).le

/-! ### The deterministic signer is deterministic on a fixed answer function -/

attribute [local irreducible] ReferenceChoice.search encodingAttemptLimit

theorem fixedCostPH_liftHonest {γ : Type} (oa : OracleComp HashSpec γ) :
    simulateQ (fixedCostPH g c) (liftHonest oa) = pure (evalWithAnswerFn g oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [liftHonest]
  | query_bind x next ih =>
      simp only [liftHonest] at ih
      simp only [liftHonest, simulateQ_bind, simulateQ_spec_query, honestHash, HiddenCost.honestRead, ih]
      change (pure (g x) : ProbComp HashOutput) >>= _ = _
      rw [pure_bind, evalWithAnswerFn_bind]
      rfl

theorem fixedCostPH_sequenceFin_pure {α : Type} {n : ℕ} (computation : Fin n → OracleComp CostSpecH α)
    (h : ∀ i, ∃ x, simulateQ (fixedCostPH g c) (computation i) = pure x) :
    ∃ x, simulateQ (fixedCostPH g c) (Concrete.sequenceFin computation) = pure x := by
  induction n with
  | zero => exact ⟨_, by simp only [Concrete.sequenceFin, simulateQ_pure]; rfl⟩
  | succ n ih =>
      obtain ⟨x0, h0⟩ := h 0
      obtain ⟨xs, hs⟩ := ih (fun index => computation index.succ) (fun i => h i.succ)
      refine ⟨Fin.cases x0 xs, ?_⟩
      simp only [Concrete.sequenceFin, simulateQ_bind, h0, pure_bind, hs, simulateQ_pure]

theorem fixedCostPH_reveal (which : HiddenGraph.Coordinate) :
    simulateQ (fixedCostPH g c) (HiddenCost.reveal (H := HashInput) (D := HashInput) (R := HashOutput) which) = pure (c which) := by
  rw [HiddenCost.reveal, simulateQ_spec_query]
  rfl

theorem fixedCostPH_fors_det (data : PublicData) (index : Index) (leaves : FTree → FLeaf) :
    ∃ x, simulateQ (fixedCostPH g c) (Concrete.sequenceFin fun κ => treeCostSourceH data index κ (leaves κ)) =
      pure x := by
  apply fixedCostPH_sequenceFin_pure
  intro κ
  obtain ⟨x, hx⟩ := fixedCostPH_sequenceFin_pure g c _ (fun k : Fin 2 => ⟨_, fixedCostPH_reveal g c
    (.fors index κ (leaves κ) k)⟩)
  exact ⟨_, by rw [treeCostSourceH, simulateQ_bind, hx, pure_bind, simulateQ_pure]⟩

theorem fixedCostPH_bind_det {α β : Type} (oa : OracleComp CostSpecH α) (next : α → OracleComp CostSpecH β)
    (h : ∃ x, simulateQ (fixedCostPH g c) oa = pure x)
    (hnext : ∀ y, ∃ z, simulateQ (fixedCostPH g c) (next y) = pure z) :
    ∃ w, simulateQ (fixedCostPH g c) (oa >>= next) = pure w := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, hz⟩ := hnext x
  exact ⟨z, by rw [simulateQ_bind, hx, pure_bind, hz]⟩

theorem fixedCostPH_sequenceDep_det : ∀ {n : Nat} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp CostSpecH (Option (α i))),
    (∀ i, ∃ x, simulateQ (fixedCostPH g c) (computation i) = pure x) →
    ∃ x, simulateQ (fixedCostPH g c) (Concrete.sequenceDep computation) = pure x
  | 0, _, _, _ => ⟨_, by simp only [Concrete.sequenceDep, simulateQ_pure]; rfl⟩
  | n + 1, α, computation, h => by
      obtain ⟨x0, h0⟩ := h (Fin.last _)
      simp only [Concrete.sequenceDep, simulateQ_bind, h0, pure_bind]
      rcases x0 with _ | head
      · exact ⟨_, simulateQ_pure _ _⟩
      · obtain ⟨xs, hs⟩ := fixedCostPH_sequenceDep_det (α := fun i => α i.castSucc)
          (fun i => computation i.castSucc) (fun i => h i.castSucc)
        simp only [simulateQ_bind, hs, pure_bind]
        rcases xs with _ | tail <;> exact ⟨_, simulateQ_pure _ _⟩

theorem layerCostSearchH_det (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) :
    ∃ x, simulateQ (fixedCostPH g c) (layerCostSearchH parameter data index lay) = pure x :=
  ⟨_, fixedCostPH_liftHonest g c _⟩

theorem finishCostSourceH_det (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) :
    ∃ x, simulateQ (fixedCostPH g c) (finishCostSourceH parameter data message randomness) = pure x := by
  simp only [finishCostSourceH, simulateQ_bind, fixedCostPH_liftHonest, pure_bind]
  obtain ⟨xs, hs⟩ := fixedCostPH_sequenceDep_det g c _
    (fun lay => layerCostSearchH_det g c parameter data _ lay)
  rw [hs, pure_bind]
  rcases xs with _ | found
  · exact ⟨_, simulateQ_pure _ _⟩
  · refine fixedCostPH_bind_det g c _ _ (fixedCostPH_sequenceFin_pure g c _ (fun lay =>
      fixedCostPH_sequenceFin_pure g c _ (fun chain => ⟨_, fixedCostPH_reveal g c _⟩))) (fun _ => ?_)
    refine fixedCostPH_bind_det g c _ _ (fixedCostPH_fors_det g c data _ _) (fun _ => ?_)
    exact ⟨_, simulateQ_pure _ _⟩

theorem signCostDetLoopH_det (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) : ∀ (n : ℕ) (start : Randomness),
    ∃ x, simulateQ (fixedCostPH g c) (signCostSourceLoopH parameter data message step n start) = pure x := by
  intro n
  induction n with
  | zero => intro start; exact ⟨none, rfl⟩
  | succ n ih =>
      intro start
      simp only [signCostSourceLoopH, simulateQ_bind, pure_bind, fixedCostPH_liftHonest]
      split
      · exact finishCostSourceH_det g c parameter data message _
      · exact ih (start + step)

theorem signCostDetH_det (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (message : Message) :
    ∃ x, simulateQ (fixedCostPH g c) (signCostDet parameter data rnd message) = pure x := by
  obtain ⟨x, hx⟩ := signCostDetLoopH_det g c parameter data message
    (walkStep (upperHash (rnd message))) digestAttemptLimit (truncateHash (rnd message))
  exact ⟨x, by rw [signCostDet, hx]⟩

/-! ### Memoizing at the cost level -/

/-- The memo record holds the deterministic signatures, each also in the memo log; both logs
have the same entries and the memo log is no longer. -/
def MemoInv (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable) (record : Memo.Record)
    (L L' : QueryLog SigningSpec) : Prop :=
  (∀ m σ, record m = some σ →
    simulateQ (fixedCostPH g c) (signCostDet parameter data rnd m) = pure σ ∧
      (⟨m, σ⟩ : (_ : Message) × Option Signature) ∈ L') ∧
  (∀ e, e ∈ L ↔ e ∈ L') ∧ L'.length ≤ L.length

theorem finishBoolH_le (parameter : PublicParameter) (data : PublicData) (L L' : QueryLog SigningSpec)
    (forgery : Forgery) (hmem : ∀ e, e ∈ L ↔ e ∈ L') (hlen : L'.length ≤ L.length) (b : ℕ) :
    valH g c (· = true) (finishBool parameter data L forgery) b ≤
      valH g c (· = true) (finishBool parameter data L' forgery) b := by
  unfold finishBool
  refine valH_bind_mono g c _ _ _ _ (fun v _ b' => ?_) b
  rw [valH_pure, valH_pure]
  by_cases h : (decide (SigningTranscript.Valid L ∧ ¬SigningTranscript.Contains L forgery) && v) = true
  · have h' : (decide (SigningTranscript.Valid L' ∧ ¬SigningTranscript.Contains L' forgery) && v) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨hvalid, hcontains⟩, hv⟩ := h
      refine ⟨⟨le_trans hlen hvalid, fun ⟨entry, hentry, heq⟩ => hcontains ⟨entry, (hmem entry).2 hentry, heq⟩⟩, hv⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    exact bot_le

open Memo in
theorem memo_le (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable) :
    ∀ (M : OracleComp AdvSpec Forgery) (record : Record) (L L' : QueryLog SigningSpec),
      MemoInv g c parameter data rnd record L L' → ∀ b,
        valH g c (· = true) (advDet parameter data rnd M L) b ≤
          valH g c (· = true) (advDet parameter data rnd (Prod.fst <$> (simulateQ memoImpl M).run record) L') b := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro record L L' hinv b
      simp only [simulateQ_pure, StateT.run_pure, map_pure, advDetH_pure]
      exact finishBoolH_le g c parameter data L L' forgery hinv.2.1 hinv.2.2 b
  | query_bind t next ih =>
      intro record L L' hinv b
      rw [memo_run_query_bind]
      rcases t with t | m
      · rw [memoImpl_world, bind_map_left, map_bind, advDetH_world, advDetH_world]
        exact valH_bind_mono g c _ _ _ _ (fun v _ b' => ih v record L L' hinv b') b
      · cases hm : record m with
        | some σ =>
            rw [memoImpl_sign_some m record σ hm, pure_bind, advDetH_sign]
            obtain ⟨hdet, hmemσ⟩ := hinv.1 m σ hm
            refine valH_bind_le_of g c _ _ _ _ b fun x hx b' hb' => ?_
            rw [hdet, support_pure, Set.mem_singleton_iff] at hx
            subst hx
            refine le_trans (valH_mono g c _ _ _ _ hb') (ih x record _ L' ⟨hinv.1, fun e => ?_, ?_⟩ b)
            · rw [List.mem_append, List.mem_singleton, hinv.2.1 e]
              constructor
              · rintro (h | rfl)
                · exact h
                · exact hmemσ
              · exact Or.inl
            · rw [List.length_append]
              exact le_trans hinv.2.2 (Nat.le_add_right _ _)
        | none =>
            rw [memoImpl_sign_none m record hm, bind_map_left, map_bind, advDetH_sign, advDetH_sign]
            obtain ⟨x0, hdet⟩ := signCostDetH_det g c parameter data rnd m
            refine valH_bind_mono g c _ _ _ _ (fun x hx b' => ?_) b
            rw [hdet, support_pure, Set.mem_singleton_iff] at hx
            subst hx
            refine ih x _ _ _ ⟨fun m' σ hm' => ?_, fun e => ?_, ?_⟩ b'
            · change Function.update record m (some x) m' = some σ at hm'
              by_cases heq : m' = m
              · subst heq
                rw [Function.update_self] at hm'
                cases hm'
                exact ⟨hdet, List.mem_append_right _ (List.mem_singleton_self _)⟩
              · rw [Function.update_of_ne heq] at hm'
                obtain ⟨h1, h2⟩ := hinv.1 m' σ hm'
                exact ⟨h1, List.mem_append_left _ h2⟩
            · rw [List.mem_append, List.mem_append, hinv.2.1 e]
            · rw [List.length_append, List.length_append]
              exact Nat.add_le_add_right hinv.2.2 _

/-! ### Game level -/

theorem memo_game_le (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable)
    (adversary : Adversary) (b : ℕ) :
    valH g c (· = true) (costGameDet parameter data rnd adversary) b ≤
      valH g c (· = true) (costGameDet parameter data rnd (Memo.memoAdv adversary)) b := by
  unfold costGameDet
  refine valH_bind_mono g c _ _ _ _ (fun _ _ b' => ?_) b
  rw [costRestDetH_eq, costRestDetH_eq]
  change _ ≤ valH g c (· = true) (advDet parameter data rnd
    ((simulateQ Memo.memoImpl (adversary.main ⟨data.root, parameter⟩)).run' Memo.emptyRecord) []) b'
  rw [StateT.run'_eq]
  exact memo_le g c parameter data rnd _ Memo.emptyRecord [] []
    ⟨fun m σ h => by simp [Memo.emptyRecord] at h, fun e => Iff.rfl, le_rfl⟩ b'

theorem avg_game (parameter : PublicParameter) (data : PublicData)
    (hsteps : ∀ m, Det.clipHigh (data.steps m) = data.steps m) (adversary : Adversary)
    (hnr : adversary.NoRepeat) (b : ℕ) :
    ∑' lows, Pr{let z ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[z = lows] *
        valH g c (· = true) (costGameDet parameter data (Det.joinTable lows data.steps) adversary) b ≤
      valH g c (· = true) (costGame parameter data adversary) b := by
  unfold costGameDet costGame
  refine valH_bind_le_avg g c _ _ _ _ _ (fun _ _ b' => ?_) b
  simp only [costRestDetH_eq, costRestH_eq]
  exact avg_advDet g c _ parameter data hsteps _ [] [] (hnr _) b'

/-- **Deterministic randomizers, memoized and averaged.** With uniform base randomizers and the step
halves of `data`, the deterministic game of any adversary wins (within budget) at most as often as
the fresh-randomizer game of its memoizing version. -/
theorem win_avg_le (parameter : PublicParameter) (data : PublicData)
    (hsteps : ∀ m, Det.clipHigh (data.steps m) = data.steps m) (adversary : Adversary)
    (hnr : (Memo.memoAdv adversary).NoRepeat) (b : ℕ) :
    Pr{let x ← (do
        let lows ← ($ᵗ Det.LTable : ProbComp Det.LTable)
        costRunH g c (cap (costGameDet parameter data (Det.joinTable lows data.steps) adversary) b))}[Reduce.Win x] ≤
      Pr{let x ← costRunH g c (cap (costGame parameter data (Memo.memoAdv adversary)) b)}[Reduce.Win x] := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' lows, Pr{let z ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[z = lows] *
          valH g c (· = true) (costGameDet parameter data (Det.joinTable lows data.steps)
            (Memo.memoAdv adversary)) b :=
      tsum_le_tsum fun lows => mul_le_mul' le_rfl
        (memo_game_le g c parameter data _ adversary b)
    _ ≤ _ := avg_game g c parameter data hsteps _ hnr b

end FORS.Security.AdvCount
end

/-! ## Seed elimination adv -/
@[expose] public section

/-! **Seed elimination at the adversary's own count**, the signer honest: the internalized adversary-count experiment (`experimentAdv`) wins within a
count `q` at most as often as the seed-free capped run of `costGame` (the signer's reads honest,
the verification charged) for the internalized memoizing adversary, plus `2 q / 2^256` for naming
`SK.seed` or `SK.prf` (`budgetedWinAdv_le_seedFreeH`). The signer reads neither (its honest reads
have other lengths, `Stop.honestUnmarked_signCostSourceH_of_length`), so the "identical until a
marked input" step needs no budget for them. With the adversary's own hash calls bounded by `q` and
the verification's by `V`, `forgeAdvantage_le_seedFree` bounds the advantage at the count
`keygenHashCost + q + V`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.AdvCount

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel _root_.FORS.Security.Graph Assembly Stop
  HiddenCost GraphView Reduce DetValue Det

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

noncomputable local instance advSeedLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-! ### The seed-free game with honest reads -/

/-- Every realized capped trace respects the budget, with honest reads. -/
theorem costRunH_cap_cost_le {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp CostSpecH α) (budget : Nat)
    (result : Option α × List (Entry HashInput))
    (hresult : result ∈ support (costRunH f table (cap computation budget))) :
    traceCost result.2 ≤ budget := by
  induction computation using OracleComp.inductionOn generalizing budget result with
  | pure value =>
      rw [capH_pure, costRunH_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst hresult
      simp [traceCost]
  | query_bind input next ih =>
      rw [capH_query_bind] at hresult
      split at hresult
      · rename_i hcost
        rw [costRunH_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, _, hmap⟩ := hresult
        rw [support_map] at hmap
        obtain ⟨tail, htail, rfl⟩ := hmap
        have h := ih answer (budget - sourceCost input) tail htail
        simp only [traceCost_append, recorded_cost]
        omega
      · rw [costRunH_pure, support_pure, Set.mem_singleton_iff] at hresult
        subst hresult
        simp [traceCost]

/-- One seed-free capped run of the honest-reading game, with the walk steps `steps`. -/
noncomputable def seedFreeRun (adversary : Adversary) (q : Nat) (steps : Message → Randomness)
    (material : Material) (answers : CanonicalGraphLabels) (table : Eager.Table) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRunH (graphFn material answers table) (graphCoordinates material answers)
    (cap (costGame (parameter material) (publicData (labelsOf material answers) steps) adversary) q)

/-- The seed-free honest-reading experiment for a fixed table of walk steps. -/
noncomputable def seedFreeExperiment (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    ProbComp (Option Bool × List (Entry HashInput)) := do
  let material ← sampleMaterial
  let answers ← $ᵗ CanonicalGraphLabels
  let table ← $ᵗ Eager.Table
  seedFreeRun adversary q steps material answers table

/-! ### The deterministic program reads no marked input honestly -/

theorem honestUnmarked_liftRawH (marked : HashInput → Prop) {α : Type} (computation : OracleComp HashSpec α) :
    HonestUnmarked marked (liftRawH computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rw [liftRawH_pure]; exact honestUnmarked_pure marked value
  | query_bind input next ih =>
      rw [liftRawH_query_bind]
      exact (honestUnmarked_query_bind marked _ _).2 ⟨fun _ h => (by cases h), ih⟩

theorem honestUnmarked_map (marked : HashInput → Prop) {α β : Type} (g : α → β)
    {computation : OracleComp CostSpecH α} (h : HonestUnmarked marked computation) :
    HonestUnmarked marked (g <$> computation) := by
  rw [map_eq_bind_pure_comp]
  exact honestUnmarked_bind marked h fun _ => honestUnmarked_pure marked _

/-- The marked inputs: a seed's (65 or 72 bytes) or a randomizer derivation's (128 bytes). -/
theorem marked_length (seed : MasterSeed) (prf : HashOutput) (input : HashInput)
    (h : Marked seed prf input) : input.length = 65 ∨ input.length = 72 ∨ input.length = 128 := by
  rcases h with hseed | ⟨parameter, message, rfl⟩
  · rcases seedHit_length hseed with h | h <;> omega
  · rw [randomizerHashInput_length]
    omega

/-- The honest scan from any start reads no input of a marked length. -/
theorem honestUnmarked_signCostSourceLoopH_of_length (marked : HashInput → Prop)
    (hlength : ∀ input, marked input → input.length = 65 ∨ input.length = 72 ∨ input.length = 128)
    (parameter : PublicParameter) (data : PublicData) (message : Message) (step : Randomness) :
    ∀ attempts randomness,
      HonestUnmarked marked (signCostSourceLoopH parameter data message step attempts randomness) := by
  have hmsg : ∀ parameter root message randomness call,
      ¬marked (messageDigestInput parameter root message randomness call) := fun _ _ _ _ _ h => by
    have := hlength _ h
    rw [messageDigestInput_length] at this
    omega
  have htrial : ∀ lay tree leaf start,
      ¬marked (trialInput parameter lay tree leaf (data.keyMessage lay tree leaf) start) := fun _ _ _ _ h => by
    have := hlength _ h
    rw [trialInput_keyMessage_length] at this
    omega
  exact honestUnmarked_signCostSourceLoopH_of_unmarked marked hmsg parameter data htrial message step

theorem honestUnmarked_interactionDetH (marked : HashInput → Prop)
    (hlength : ∀ input, marked input → input.length = 65 ∨ input.length = 72 ∨ input.length = 128)
    (parameter : PublicParameter) (data : PublicData) (rnd : RTable) {β : Type} (M : OracleComp AdvSpec β) :
    HonestUnmarked marked (simulateQ (costInteractionDet parameter data rnd) M).run := by
  induction M using OracleComp.inductionOn with
  | pure value => simpa using honestUnmarked_pure marked _
  | query_bind input next ih =>
      rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
      refine honestUnmarked_bind marked ?_ fun result => honestUnmarked_map marked _ (ih result.1)
      rcases input with (draw | bytes) | message
      · change HonestUnmarked marked ((fun value => (value, (∅ : QueryLog SigningSpec))) <$>
          ordinaryCostSourceH (.inl draw))
        exact honestUnmarked_map marked _ (honestUnmarked_query_of_ne marked _ fun _ h => by cases h)
      · change HonestUnmarked marked ((fun value => (value, (∅ : QueryLog SigningSpec))) <$>
          ordinaryCostSourceH (.inr bytes))
        exact honestUnmarked_map marked _ (honestUnmarked_query_of_ne marked _ fun _ h => by cases h)
      · change HonestUnmarked marked (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpecH)
          (fun message => signCostDet parameter data rnd message) message).run
        rw [QueryImpl.run_withLogging_apply]
        exact honestUnmarked_bind marked (honestUnmarked_signCostSourceLoopH_of_length marked hlength _ _ _ _ _ _)
          fun _ => honestUnmarked_pure marked _

/-- The honest deterministic game reads no input of a marked length honestly. -/
theorem honestUnmarked_costGameDetH (marked : HashInput → Prop)
    (hlength : ∀ input, marked input → input.length = 65 ∨ input.length = 72 ∨ input.length = 128)
    (parameter : PublicParameter) (data : PublicData) (rnd : RTable) (adversary : Adversary) :
    HonestUnmarked marked (costGameDet parameter data rnd adversary) := by
  rw [costGameDet]
  refine honestUnmarked_bind marked (honestUnmarked_query_of_ne marked _ fun _ h => by cases h) fun _ => ?_
  rw [costRestDet]
  refine honestUnmarked_bind marked (honestUnmarked_interactionDetH marked hlength parameter data rnd _)
    fun result => ?_
  rcases result with ⟨forgery, log⟩
  exact honestUnmarked_bind marked (honestUnmarked_liftRawH marked _) fun _ => honestUnmarked_pure marked _

theorem honestUnmarked_cap (marked : HashInput → Prop) {α : Type} (computation : OracleComp CostSpecH α)
    (h : HonestUnmarked marked computation) (budget : Nat) : HonestUnmarked marked (cap computation budget) := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => rw [capH_pure]; exact honestUnmarked_pure marked _
  | query_bind input next ih =>
      obtain ⟨hin, hnext⟩ := (honestUnmarked_query_bind marked input next).1 h
      rw [capH_query_bind]
      split
      · exact (honestUnmarked_query_bind marked input _).2 ⟨hin, fun value => ih value (hnext value) _⟩
      · exact honestUnmarked_pure marked _

/-! ### One sample -/

/-- Every sample of the internalized adversary-count game equals its honest graph-view cost game. -/
theorem sample_costGameDet (adversary : Adversary) (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    simulateQ (fixedRom (extend (preparedCache material seed answers)
          (plant (prf material) (SeedModel.parameter material) table rnd)))
        (gameAfterSeedAdv adversary seed) =ᵈ
      ((simulateQ (fixedCostSource
          (sampleFn material seed answers (plant (prf material) (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed answers (plant (prf material) (SeedModel.parameter material) table rnd)))
        (costGameDet (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run) := by
  set table' := plant (prf material) (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed answers) table') =
      sampleFn material seed answers table' from rfl]
  refine (evalDist_fixedRom_eq_fixedHashWorld _ _).trans ?_
  rw [costGameDetH_correct (sampleFn material seed answers table') (SeedModel.parameter material) seed
      (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed answers table')
        (sample_boundary material seed answers table') _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed answers table'))
      (sample_parameter material seed answers table') (prf material)
      (eval_prf_prepared _ seed material (sample_agreement material seed answers table')) rnd
      (fun message => sampleFn_randomizer material seed answers table rnd message)]

/-- The seed-free capped deterministic run of one sample. -/
noncomputable def detRun (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRunH (graphFn material answers table) (graphCoordinates material answers)
    (cap (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd))
      rnd adversary) q)

/-- One sample: the capped win in the deterministic game is at most the seed-free capped win
plus naming the seed. -/
theorem per_sampleDet (adversary : Adversary) (q : Nat) (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    Pr{let result ← (simulateQ (fixedRom (extend (preparedCache material seed answers)
          (plant (prf material) (SeedModel.parameter material) table rnd)))
          (gameAfterSeedAdv adversary seed))}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let x ← detRun adversary q material answers table rnd}[Win x] +
        Pr{let result ← detRun adversary q material answers table rnd}[
          Hits (Marked seed (prf material)) result.2] := by
  set table' := plant (prf material) (SeedModel.parameter material) table rnd
  have hrun := (sample_costGameDet adversary material seed answers table rnd).trans
    (evalDist_fixedCostSource _ _ _)
  rw [(hrun).prEvent_eq, prEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRunH_le_cap (sampleFn material seed answers table')
    (sampleCoordinates material seed answers table')
    (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd)) rnd
      adversary)
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq]
    exact probEvent_costRunH_le (sampleFn material seed answers table') (graphFn material answers table)
      (graphCoordinates material answers) (Marked seed (prf material))
      (sampleFn_plant_agree material seed answers table rnd)
      (cap (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd)) rnd
        adversary) q)
      (honestUnmarked_cap _ _ (honestUnmarked_costGameDetH _ (marked_length seed (prf material)) _ _ _ _) q) Win

/-! ### The whole game -/

attribute [local irreducible] experiment sampleMasterSeed

/-- **Summing the samples.** If the seed-free capped win of the internalized memoizing adversary is
at most `B` for every table of walk steps, a family of sample games each winning at most as often as
the seed-free capped run plus naming the seed or `SK.prf` in it wins at most `B` plus
`2 q / 2^256` over a uniform sample. -/
theorem seedFree_of_samples {γ : Type} (adversary : Adversary) (q : Nat) (B : ℝ≥0∞)
    (hB : ∀ steps,
      Pr{let z ← seedFreeExperiment (internalize (Memo.memoAdv adversary)) q steps}[Win z] ≤ B)
    (G : Material → MasterSeed → CanonicalGraphLabels → Eager.Table → RTable → ProbComp γ) (E : γ → Prop)
    (hG : ∀ material seed answers table rnd, Pr{let r ← G material seed answers table rnd}[E r] ≤
      Pr{let x ← detRun (internalize adversary) q material answers table rnd}[Win x] +
        Pr{let result ← detRun (internalize adversary) q material answers table rnd}[
          Hits (Marked seed (prf material)) result.2]) :
    Pr{let r ← (do
        let material ← sampleMaterial
        let seed ← sampleMasterSeed
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← $ᵗ Eager.Table
        let rnd ← $ᵗ RTable
        G material seed answers table rnd)}[E r] ≤ B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  calc
    _ ≤ Pr{let x ← (do
          let material ← sampleMaterial
          let _seed ← sampleMasterSeed
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          detRun (internalize adversary) q material answers table rnd)}[Win x] +
        Pr{let pair ← (do
          let material ← sampleMaterial
          let seed ← sampleMasterSeed
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          (fun result => ((seed, prf material), result)) <$>
            detRun (internalize adversary) q material answers table rnd :
            ProbComp ((MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput))))}[
              Hits (Marked pair.1.1 pair.1.2) pair.2.2] := by
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun material => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun seed => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun answers => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun table => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rnd => ?_
      rw [prEvent_map]
      exact hG material seed answers table rnd
    _ ≤ B + (q / (2 : ℝ≥0∞) ^ 256 + q / (2 : ℝ≥0∞) ^ 256) := by
      refine add_le_add ?_ ?_
      · have hsteps : ∀ steps : LTable, Pr{let z ← (do
            let material ← sampleMaterial
            let _seed ← sampleMasterSeed
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let lows ← ($ᵗ LTable : ProbComp LTable)
            detRun (internalize adversary) q material answers table (joinTable lows steps))}[Win z] ≤ B := by
          intro steps
          have hjoin : ∀ lows, joinTable lows steps = joinTable lows (fun m => clipHigh (steps m)) :=
            fun lows => (joinTable_clipHigh lows steps).symm
          simp only [hjoin]
          refine le_trans ?_ (hB (fun m => clipHigh (steps m)))
          unfold seedFreeExperiment
          refine probEvent_bind_mono _ _ _ _ fun material => ?_
          refine probEvent_bind_le_of _ _ _ _ fun _ => ?_
          refine probEvent_bind_mono _ _ _ _ fun answers => ?_
          refine probEvent_bind_mono _ _ _ _ fun table => ?_
          unfold detRun seedFreeRun
          simp only [highsOf_joinTable, clipHigh_clipHigh]
          rw [Memo.internalize_memoAdv]
          exact win_avg_le (graphFn material answers table) (graphCoordinates material answers)
            (SeedModel.parameter material)
            (publicData (labelsOf material answers) (fun m => clipHigh (steps m)))
            (fun m => clipHigh_clipHigh _) (internalize adversary)
            (noRepeat_internalize_memoAdv adversary) q
        have hsplit : Pr{let z ← (do
            let material ← sampleMaterial
            let _seed ← sampleMasterSeed
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let rnd ← $ᵗ RTable
            detRun (internalize adversary) q material answers table rnd)}[Win z] =
          Pr{let z ← (do
            let steps ← ($ᵗ LTable : ProbComp LTable)
            let material ← sampleMaterial
            let _seed ← sampleMasterSeed
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let lows ← ($ᵗ LTable : ProbComp LTable)
            detRun (internalize adversary) q material answers table (joinTable lows steps))}[Win z] := by
          refine EvalDistEq.prEvent_eq ?_ _
          refine EvalDistEq.trans ?_
            (OracleComp.EvalDistEq.bind_bind_swap sampleMaterial ($ᵗ LTable : ProbComp LTable) _)
          refine EvalDistEq.bind_right _ fun material => ?_
          refine EvalDistEq.trans ?_
            (OracleComp.EvalDistEq.bind_bind_swap sampleMasterSeed ($ᵗ LTable : ProbComp LTable) _)
          refine EvalDistEq.bind_right _ fun _ => ?_
          refine EvalDistEq.trans ?_
            (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ CanonicalGraphLabels) ($ᵗ LTable : ProbComp LTable) _)
          refine EvalDistEq.bind_right _ fun answers => ?_
          refine EvalDistEq.trans ?_
            (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Eager.Table) ($ᵗ LTable : ProbComp LTable) _)
          refine EvalDistEq.bind_right _ fun table => ?_
          exact evalDist_rtable_split _
        rw [hsplit]
        exact probEvent_bind_le_of _ _ _ _ fun steps => hsteps steps
      · refine le_trans (prEvent_mono_of_support _ _ (fun pair :
            (MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput)) =>
            Hits (fun input => SeedGuess.SeedHit input pair.1.1) pair.2.2 ∨
              Hits (fun input => RandHit input pair.1.2) pair.2.2) fun pair _ hpair => ?_)
          ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
        · obtain ⟨input, hmem, hinput | hinput⟩ := hpair
          · exact Or.inl ⟨input, hmem, hinput⟩
          · exact Or.inr ⟨input, hmem, hinput⟩
        · -- `SK.seed`: drawn independently of the seed-free run
          refine probEvent_bind_le_of _ _ _ _ fun material => ?_
          rw [(OracleComp.EvalDistEq.bind_bind_swap sampleMasterSeed
            ($ᵗ CanonicalGraphLabels) _).prEvent_eq]
          refine probEvent_bind_le_of _ _ _ _ fun answers => ?_
          rw [(OracleComp.EvalDistEq.bind_bind_swap sampleMasterSeed
            ($ᵗ Eager.Table) _).prEvent_eq]
          refine probEvent_bind_le_of _ _ _ _ fun table => ?_
          rw [(OracleComp.EvalDistEq.bind_bind_swap sampleMasterSeed
            ($ᵗ RTable) _).prEvent_eq]
          refine probEvent_bind_le_of _ _ _ _ fun rnd => ?_
          refine le_trans (marked_hit_le sampleMasterSeed (fun seed input => SeedGuess.SeedHit input seed)
            (1 / (2 : ℝ≥0∞) ^ 256) SeedGuess.seedHit_probability_le
            (detRun (internalize adversary) q material answers table rnd) (fun result => result.2) q
            (fun result hresult => costRunH_cap_cost_le _ _ _ q result hresult)
            (fun seed result => ((seed, prf material), result)) _ (fun _ _ h => h)) (le_of_eq ?_)
          rw [mul_one_div]
        · -- `SK.prf`: drawn last in the material, and never read by the seed-free run
          simp only [sampleMaterial, bind_assoc, pure_bind]
          refine probEvent_bind_le_of _ _ _ _ fun parameterOutput => ?_
          refine probEvent_bind_le_of _ _ _ _ fun outputs => ?_
          have hprog : ∀ key : HashOutput, (do
              let seed ← sampleMasterSeed
              let answers ← $ᵗ CanonicalGraphLabels
              let table ← $ᵗ Eager.Table
              let rnd ← $ᵗ RTable
              (fun result => ((seed, prf ((parameterOutput, key), outputs)), result)) <$>
                detRun (internalize adversary) q ((parameterOutput, key), outputs) answers table rnd :
                ProbComp ((MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput)))) =
              (fun pair => ((pair.1, key), pair.2)) <$> (do
                let seed ← sampleMasterSeed
                let answers ← $ᵗ CanonicalGraphLabels
                let table ← $ᵗ Eager.Table
                let rnd ← $ᵗ RTable
                (fun result => (seed, result)) <$>
                  detRun (internalize adversary) q ((parameterOutput, 0), outputs) answers table rnd) := by
            intro key
            simp only [map_bind, Functor.map_map]
            rfl
          simp only [hprog]
          have hcost : ∀ pair ∈ support (do
                let seed ← sampleMasterSeed
                let answers ← $ᵗ CanonicalGraphLabels
                let table ← $ᵗ Eager.Table
                let rnd ← $ᵗ RTable
                (fun result => (seed, result)) <$>
                  detRun (internalize adversary) q ((parameterOutput, 0), outputs) answers table rnd :
                ProbComp (MasterSeed × (Option Bool × List (Entry HashInput)))),
              traceCost pair.2.2 ≤ q := by
            intro pair hpair
            simp only [mem_support_bind_iff, support_map, Set.mem_image] at hpair
            obtain ⟨_, _, _, _, _, _, _, _, result, hresult, rfl⟩ := hpair
            exact costRunH_cap_cost_le _ _ _ q result hresult
          exact le_trans (marked_hit_le (S := HashOutput)
            (Ω := MasterSeed × (Option Bool × List (Entry HashInput)))
            ($ᵗ HashOutput) (fun key input => RandHit input key)
            (1 / (2 : ℝ≥0∞) ^ 256) randHit_probability_le _ (fun pair => pair.2.2) q hcost
            (fun key pair => ((pair.1, key), pair.2)) _ (fun _ _ h => h)) (le_of_eq (mul_one_div _ _))
    _ = B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by rw [two_mul]

/-- **Seed elimination from a uniform `SK.seed`.** If the seed-free capped win of the internalized
memoizing adversary in the fresh-randomizer graph-view game is at most `B` for every table of walk
steps, the capped win of the internalized game is at most `B` plus `2 q / 2^256` for naming
`SK.seed` or `SK.prf`. The step halves are fixed and the base randomizers averaged. -/
theorem budgetedWinAdv_le_seedFreeH (adversary : Adversary) (q : Nat) (B : ℝ≥0∞)
    (hB : ∀ steps,
      Pr{let z ← seedFreeExperiment (internalize (Memo.memoAdv adversary)) q steps}[Win z] ≤ B) :
    Pr{let result ← experimentAdv (internalize adversary)}[result.1 = true ∧ result.2 ≤ q] ≤
      B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  calc
    _ = Pr{let result ← (do
          let material ← sampleMaterial
          let seed ← sampleMasterSeed
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          simulateQ (fixedRom (extend (preparedCache material seed answers) table))
            (gameAfterSeedAdv (internalize adversary) seed))}[
              result.1 = true ∧ result.2 ≤ q] :=
      (evalDist_experimentAdv_fixed adversary).prEvent_eq _
    _ = Pr{let result ← (do
          let material ← sampleMaterial
          let seed ← sampleMasterSeed
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          simulateQ (fixedRom (extend (preparedCache material seed answers)
              (plant (prf material) (SeedModel.parameter material) table rnd)))
            (gameAfterSeedAdv (internalize adversary) seed))}[
              result.1 = true ∧ result.2 ≤ q] := by
      refine EvalDistEq.prEvent_eq ?_ _
      refine EvalDistEq.bind_right _ fun material => EvalDistEq.bind_right _ fun seed =>
        EvalDistEq.bind_right _ fun answers => ?_
      exact evalDist_table_split (prf material) (SeedModel.parameter material) _
    _ ≤ _ := seedFree_of_samples adversary q B hB
      (fun material seed answers table rnd => simulateQ (fixedRom (extend (preparedCache material seed answers)
        (plant (prf material) (SeedModel.parameter material) table rnd))) (gameAfterSeedAdv (internalize adversary) seed))
      (fun result => result.1 = true ∧ result.2 ≤ q)
      fun material seed answers table rnd => per_sampleDet (internalize adversary) q material seed answers table rnd

/-- **The adversary-count bound.** If the adversary makes at most `q` hash calls of its own on
every path and the verification at most `V`, and the seed-free capped win of the internalized
memoizing adversary in the honest-reading game at the count `keygenHashCost + q + V` is at most `B`
for every table of walk steps, then the SUF-CMA advantage is at most `B` plus
`2 (keygenHashCost + q + V) / 2^256`. -/
theorem forgeAdvantage_le_seedFree (adversary : Adversary) (q V : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V)
    (B : ℝ≥0∞)
    (hB : ∀ steps, Pr{let z ← (seedFreeExperiment (internalize (Memo.memoAdv adversary))
      (Prefix.keygenHashCost + q + V) steps)}[Win z] ≤ B) :
    forgeAdvantage adversary ≤ B + 2 * ((Prefix.keygenHashCost + q + V : Nat) / (2 : ℝ≥0∞) ^ 256) := by
  rw [← forgeAdvantage_internalize, ← winAdv_eq]
  calc
    _ = Pr{let result ← experimentAdv (internalize adversary)}[result.1 = true ∧
          result.2 ≤ Prefix.keygenHashCost + q + V] :=
      prEvent_congr_of_support _ _ _ fun result hresult =>
        ⟨fun h => ⟨h, experimentAdv_count_le _ q V (isQueryBoundP_internalize adversary q hq) hV result
          hresult⟩, And.left⟩
    _ ≤ _ := budgetedWinAdv_le_seedFreeH adversary _ B hB

end FORS.Security.AdvCount
end

/-! ## After signing -/
@[expose] public section

/-! What a completed signing call leaves behind in the lazy run: at most one selected pair, wholly
cached, every other randomizer of the message unchanged or rejected, FORS coordinates revealed
only at the leaves the selected digest opens (`ForsOk`), and, on failure, no reveals and a failing
index. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Params] [Fintype ι] [SampleableType R] in
/-- A family of known values is known. -/
theorem allSome_of_eq {n : Nat} {α : Type} (values : Fin n → Option α) (u : Fin n → α)
    (h : ∀ index, values index = some (u index)) :
    Completeness.allSome (α := fun _ => α) values = some u := by
  unfold Completeness.allSome
  rw [dite_eq_left fun index => by rw [h index]; rfl]
  refine congrArg some (funext fun index => Option.some_injective _ ?_)
  rw [Option.some_get, h index]

omit [Fintype ι] in
/-- **A family of unparsed entries, read in order, in the support.** The reads disclose nothing and
touch no other input, so a completed outcome of the whole computation is an outcome of its rest at
one tuple of answers, from a state that holds them. -/
theorem all_read_support {β : Type} : ∀ {n : Nat} (x : Fin n → D), Function.Injective x →
    (∀ index, model.parse (x index) = none) → ∀ (state : DebtState D R ι)
      (rest : (Fin n → R) → OracleComp (SourceCostSpec D R ι) β) (budget : ℕ)
      (out : Run D ι β × DebtState D R ι),
    out ∈ support (interp tg initial model (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) budget state) → out.1.1 ≠ none →
    ∃ (u : Fin n → R) (b : ℕ) (s' : DebtState D R ι) (o : Run D ι β × DebtState D R ι),
      Extends state s' ∧
      (∀ index, s'.cache (x index) = some (u index)) ∧
      (∀ index, state.cache (x index) = none ∨ state.cache (x index) = some (u index)) ∧
      (∀ y, (∀ index, y ≠ x index) → s'.cache y = state.cache y) ∧
      o ∈ support (interp tg initial model (rest u) b s') ∧
      out.1.1 = o.1.1 ∧ out.1.2.1 = o.1.2.1 ∧ out.2 = o.2
  | 0, _, _, _, state, rest, budget, out, hout, _ => by
      rw [Concrete.sequenceFin, pure_bind] at hout
      exact ⟨Fin.elim0, budget, state, out, Extends.refl state, fun index => index.elim0,
        fun index => index.elim0, fun _ _ => rfl, hout, rfl, rfl, rfl⟩
  | n + 1, x, hx, hp, state, rest, budget, out, hout, hsome => by
      have hstep : (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) =
          liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            (Concrete.sequenceFin fun index : Fin n =>
              (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index.succ))))) :
                OracleComp (SourceCostSpec D R ι) R)) >>= fun values =>
              rest (Fin.cases head values) := by
        rw [Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      have hzero : ∀ index : Fin n, x index.succ ≠ x 0 := fun index heq =>
        Fin.succ_ne_zero index (hx heq)
      rw [hstep, interp_ordinary] at hout
      split_ifs at hout with hbudget
      · rw [ordinaryStep, hp 0] at hout
        simp only at hout
        rw [support_bind] at hout
        obtain ⟨res, hres, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o1, ho1, rfl⟩ := hout
        simp only at hsome
        have hhead : res.2.cache (x 0) = some res.1 ∧
            (state.cache (x 0) = none ∨ state.cache (x 0) = some res.1) ∧
            (∀ y, y ≠ x 0 → res.2.cache y = state.cache y) ∧ Extends state res.2 := by
          cases hc0 : state.cache (x 0) with
          | some v =>
              rw [readOutside_cached _ state v hc0, support_pure, Set.mem_singleton_iff] at hres
              rw [hres]
              exact ⟨hc0, Or.inr rfl, fun _ _ => rfl, Extends.refl state⟩
          | none =>
              rw [readOutside_fresh _ state hc0, support_map] at hres
              obtain ⟨v, _, rfl⟩ := hres
              exact ⟨by simp [DebtState.store], Or.inl rfl, fun y hy => store_cache_ne state _ y hy v,
                extends_store state _ v hc0⟩
        obtain ⟨hhead0, hheads, hheado, hheade⟩ := hhead
        obtain ⟨ut, b, s', o, hext, hs', hstate', hother', ho, hr1, hr2, hr3⟩ :=
          all_read_support (fun index : Fin n => x index.succ)
            (fun a b heq => Fin.succ_injective n (hx heq)) (fun index => hp index.succ) res.2
            (fun values => rest (Fin.cases res.1 values)) (budget - 1) o1 ho1 hsome
        refine ⟨Fin.cases res.1 ut, b, s', o, hheade.trans hext, fun index => ?_, fun index => ?_,
          fun y hy => (hother' y fun index => hy index.succ).trans (hheado y (hy 0)), ho, hr1, hr2, hr3⟩
        · induction index using Fin.cases with
          | zero => rw [hother' (x 0) fun index => (hzero index).symm, hhead0]; rfl
          | succ index => exact hs' index
        · induction index using Fin.cases with
          | zero => exact hheads
          | succ index => rw [← hheado _ (hzero index)]; exact hstate' index
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hsome
        exact absurd rfl hsome

end FORS.Security.HiddenDebt

namespace FORS.Security.GraphView

variable [Params]

open Concrete Completeness Prefix HiddenGraph HiddenCost HiddenDebt ForsSigner

attribute [local instance] Classical.propDecidable

/-- A reveal is a FORS position the digest opens, or not a FORS position at all. -/
def ForsOk (digest : MessageDigest) (x : Coordinate) : Prop :=
  ∀ i κ l q, x = .fors i κ l q → i = digestIndex digest ∧ l = digestLeaves digest κ

theorem revealsIn_treeCostSource (digest : MessageDigest) (data : PublicData) (κ : FTree) :
    RevealsIn (D := HashInput) (R := HashOutput) (ForsOk digest)
      (treeCostSource data (digestIndex digest) κ (digestLeaves digest κ)) := by
  unfold treeCostSource
  refine revealsIn_bind _ (revealsIn_sequenceFin _ _ fun k => revealsIn_reveal _ _ ?_)
    fun _ => revealsIn_pure _ _
  intro i κ' l q h
  cases h
  exact ⟨rfl, rfl⟩

theorem revealsIn_sequenceDep (P : Coordinate → Prop) : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))},
    (∀ i, RevealsIn (D := HashInput) (R := HashOutput) P (computation i)) →
    RevealsIn (D := HashInput) (R := HashOutput) P (sequenceDep computation)
  | 0, _, _, _ => revealsIn_pure _ _
  | _ + 1, α, computation, h => by
      unfold sequenceDep
      refine revealsIn_bind _ (h (Fin.last _)) fun head => ?_
      rcases head with _ | head
      · exact revealsIn_pure _ _
      · refine revealsIn_bind _ (revealsIn_sequenceDep P (α := fun i => α i.castSucc) fun i => h i.castSucc)
          fun tail => ?_
        rcases tail with _ | tail <;> exact revealsIn_pure _ _

/-- A layer's counter search reveals nothing. -/
theorem revealsIn_layerCostSearch (P : Coordinate → Prop) (parameter : PublicParameter)
    (data : PublicData) (index : Index) (lay : Layer) :
    RevealsIn (D := HashInput) (R := HashOutput) P (layerCostSearch parameter data index lay) := by
  unfold layerCostSearch
  refine revealsIn_bind _ (revealsIn_liftHash _ _) fun found => ?_
  rcases found with _ | pair
  · exact revealsIn_pure _ _
  · exact revealsIn_bind _ (revealsIn_tick _ _) fun _ => revealsIn_pure _ _

theorem revealsIn_finishRest (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) (digest : MessageDigest) :
    RevealsIn (D := HashInput) (R := HashOutput) (ForsOk digest)
      (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine revealsIn_bind _ (revealsIn_tick _ _) fun _ => ?_
  refine revealsIn_bind _ (revealsIn_sequenceDep _ fun lay => revealsIn_layerCostSearch _ _ _ _ lay)
    fun found => ?_
  rcases found with _ | found
  · exact revealsIn_pure _ _
  · refine revealsIn_bind _ (revealsIn_sequenceFin _ _ fun lay => revealsIn_sequenceFin _ _ fun chain =>
      revealsIn_reveal _ _ ?_) fun _ => ?_
    · intro i κ l q h
      cases h
    refine revealsIn_bind _ (revealsIn_sequenceFin _ _ fun κ => revealsIn_treeCostSource digest data κ)
      fun _ => ?_
    exact revealsIn_pure _ _

theorem revealsIn_false_tick (amount : ℕ) :
    RevealsIn (D := HashInput) (R := HashOutput) (ι := Coordinate) (H := Empty) (fun _ => False) (tick amount) :=
  revealsIn_tick _ _

section Finish

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

theorem no_reveals_of_false {α : Type} (computation : OracleComp CostSpec α)
    (h : RevealsIn (D := HashInput) (R := HashOutput) (fun _ => False) computation) (budget : ℕ)
    (state : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate α × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model computation budget state)) : out.1.2.1 = [] := by
  rcases hr : out.1.2.1 with _ | ⟨c, rest⟩
  · rfl
  · exact absurd (interp_reveals tg initial model computation h budget state out hout c (by rw [hr]; simp)) id

/-- A failed final assembly reveals nothing. -/
theorem finishRest_none (randomness : Randomness) (digest : MessageDigest) (budget : ℕ)
    (state : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishRest parameter data message randomness digest) budget state))
    (hnone : out.1.1 = some none) : out.1.2.1 = [] := by
  unfold finishRest at hout
  obtain ⟨o1, ho1, h1⟩ := interp_bind_mem tg initial model _ _ budget state out hout
  have hr1 := no_reveals_of_false tg initial model _ (revealsIn_false_tick _) _ _ o1 ho1
  rcases h1 with ⟨_, hn, _⟩ | ⟨_, _, o2, ho2, hres2, hrev2, _⟩
  · rw [hnone] at hn; cases hn
  rw [hrev2, hr1, List.nil_append]
  obtain ⟨o3, ho3, h3⟩ := interp_bind_mem tg initial model _ _ _ _ o2 ho2
  have hr3 := no_reveals_of_false tg initial model _
    (revealsIn_sequenceDep _ fun lay => revealsIn_layerCostSearch _ _ _ _ lay) _ _ o3 ho3
  rcases h3 with ⟨_, hn, _⟩ | ⟨found, hfound, o4, ho4, hres4, hrev4, _⟩
  · rw [hres2, hn] at hnone; cases hnone
  rw [hrev4, hr3, List.nil_append]
  rcases found with _ | found
  · change o4 ∈ support (interp tg initial model (pure none) _ _) at ho4
    rw [interp_pure, support_pure, Set.mem_singleton_iff] at ho4
    rw [ho4]
  · exfalso
    have hmem := interp_result_mem tg initial model _ _ _ o4 ho4 none (by rw [← hres4, ← hres2, hnone])
    revert hmem
    dsimp only
    intro hmem
    refine post_bind (fun v => v ≠ none) _ (fun _ => post_bind _ _ fun _ => ?_) none hmem rfl
    intro v hv
    rw [support_pure, Set.mem_singleton_iff] at hv
    rw [hv]
    exact fun h => by cases h

/-- **Final assembly, support.** Its digest call reads the blocks of its own pair (the cached ones
as they stand, the rest freshly), and it then signs the digest of that pair. -/
theorem finish_post (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ ρ digest budget (s1 : DebtState HashInput HashOutput Coordinate), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (ρ : Randomness) (budget : ℕ) (s1 : DebtState HashInput HashOutput Coordinate)
    (hprep : Prepared initial s1)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) budget s1))
    (r : Option Signature) (hr : out.1.1 = some r) :
    ∃ u : DigestCall → HashOutput,
      (∀ call, s1.cache (pblk parameter data message ρ call) = none ∨
        s1.cache (pblk parameter data message ρ call) = some (u call)) ∧
      pcache parameter data message out.2 ρ = some u ∧
      (∀ x, IsMsgInput x → (∀ call, x ≠ pblk parameter data message ρ call) →
        out.2.cache x = s1.cache x) ∧
      (∀ c ∈ out.1.2.1, ForsOk (truncateMessageDigest u) c) ∧
      (∀ sig, r = some sig → sig.randomness = ρ) ∧
      (r = none → out.1.2.1 = [] ∧ (Lifetime.localDigestView (truncateMessageDigest u)).1 ∈ Fail) := by
  have hsig : ∀ sig, r = some sig → sig.randomness = ρ := by
    intro sig hsig
    have hmem := interp_result_mem tg initial model _ budget s1 out hout r hr
    exact finish_randomness parameter data message ρ r hmem sig hsig
  have hcache := finish_keeps_msg tg initial model parameter data message ρ budget s1 out hout
  rw [finishCostSource_eq] at hout
  obtain ⟨u, b, s2, o, hext, hs2, hstate, _, ho, hres, hrev, hst⟩ :=
    all_read_support tg initial model _ (pblk_injective parameter data message ρ) (hparse ρ) s1 _
      budget out hout (by rw [hr]; simp)
  have hprep2 : Prepared initial s2 := fun input output hin => hext.1 input output (hprep input output hin)
  have hpc : pcache parameter data message out.2 ρ = some u := by
    unfold pcache
    refine allSome_of_eq _ u fun call => ?_
    rw [hst]
    exact (interp_extends tg initial model _ b s2 o ho).1 _ _ (hs2 call)
  refine ⟨u, hstate, hpc, hcache, fun c hcmem => ?_, hsig, fun hnone => ?_⟩
  · rw [hrev] at hcmem
    exact interp_reveals tg initial model _ (revealsIn_finishRest parameter data message ρ _) b s2 o ho c hcmem
  · have hro : o.1.1 = some none := by rw [← hres, hr, hnone]
    exact ⟨by rw [hrev]; exact finishRest_none tg initial model parameter data message ρ _ b s2 o ho hro,
      hfail ρ _ b s2 hprep2 o ho hro⟩

end Finish

section Loop

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- One randomizer of the message: its block unchanged or a new rejected one. -/
def RelatedAt (s s' : DebtState HashInput HashOutput Coordinate) (ρ : Randomness) : Prop :=
  s'.cache (blk parameter data message ρ) = s.cache (blk parameter data message ρ) ∨
    (s.cache (blk parameter data message ρ) = none ∧ ∃ u,
      s'.cache (blk parameter data message ρ) = some u ∧ ¬Landed parameter (blockIndex u))

theorem RelatedAt.refl (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness) :
    RelatedAt parameter data message s s ρ := Or.inl rfl

theorem RelatedAt.trans {s s' s'' : DebtState HashInput HashOutput Coordinate} {ρ : Randomness}
    (h : RelatedAt parameter data message s s' ρ) (h' : RelatedAt parameter data message s' s'' ρ) :
    RelatedAt parameter data message s s'' ρ := by
  rcases h' with h2 | ⟨h2n, u, hu, hnl⟩
  · rcases h with h1 | h1
    · exact Or.inl (h2.trans h1)
    · unfold RelatedAt; rw [h2]; exact Or.inr h1
  · rcases h with h1 | ⟨_, _, hu1, _⟩
    · exact Or.inr ⟨h1 ▸ h2n, u, hu, hnl⟩
    · rw [hu1] at h2n; cases h2n

/-- The selected pair of a completed signing call: the whole pair is cached, and its index
block lands. -/
def Selected (s s' : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (u : DigestCall → HashOutput) : Prop :=
  pcache parameter data message s' ρ = some u ∧ Landed parameter (blockIndex (u firstCall)) ∧
  (s.cache (blk parameter data message ρ) = none ∨
    s.cache (blk parameter data message ρ) = some (u firstCall)) ∧
  ∀ ρ', ρ' ≠ ρ → RelatedAt parameter data message s s' ρ'

/-- What a completed signing call leaves behind. -/
def SignPost (Fail : Finset (Fin (2 ^ subtreeHeight))) (s s' : DebtState HashInput HashOutput Coordinate)
    (reveals : List Coordinate) (r : Option Signature) : Prop :=
  (r = none ∧ reveals = [] ∧ ∀ ρ, RelatedAt parameter data message s s' ρ) ∨
  ∃ ρ u, Selected parameter data message s s' ρ u ∧
    (∀ c ∈ reveals, ForsOk (truncateMessageDigest u) c) ∧
    (∀ sig, r = some sig → sig.randomness = ρ) ∧
    (r = none → reveals = [] ∧ (s.cache (blk parameter data message ρ) = none →
      (Lifetime.localDigestView (truncateMessageDigest u)).1 ∈ Fail))

end Loop

end FORS.Security.GraphView
end

/-! ## Scan -/
@[expose] public section

/-! The scan signer `R = R0 + i δ` in the interpreted lazy run: from a start, the weight of the signed
pair is at most the walk value of `LoopWalk` over the digest cache of the message (cached landed
pairs are hits, cached rejected ones are misses, the others are fresh and land with probability
`landing`). Averaged over the uniform start this is the selection law of the scan signer. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.GraphView

variable [Params]

open FORS.Base
open Concrete HiddenCost HiddenDebt HiddenGraph ForsSigner Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

/-- The successor of a randomizer in a walk whose step is `walkStep half`. -/
def nextRand (half : Randomness) : Equiv.Perm Randomness := Equiv.addRight (walkStep half)

theorem nextRand_apply (half ρ : Randomness) : nextRand half ρ = ρ + walkStep half := rfl

theorem nextRand_pow (half : Randomness) (j : ℕ) (ρ : Randomness) :
    (nextRand half ^ j) ρ = ρ + (j : Randomness) * walkStep half := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, nextRand_apply, Nat.cast_succ]
      ring

/-- The scan does not return to a randomizer within `2^144` steps. -/
theorem nextRand_pow_ne (half ρ : Randomness) (j : ℕ) (h0 : 0 < j) (hj : j < 2 ^ 144) :
    (nextRand half ^ j) ρ ≠ ρ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := walk_iterate_ne half ρ i hj
  rwa [walk_iterate, show ρ + walkStep half + (i : Randomness) * walkStep half =
    ρ + ((i + 1 : ℕ) : Randomness) * walkStep half by rw [Nat.cast_succ]; ring, ← nextRand_pow] at h

theorem signCostSourceLoop_succ (parameter : PublicParameter) (data : PublicData) (message : Message)
    (attempts : ℕ) (randomness : Randomness) :
    signCostSourceLoop parameter data message (data.step message) (attempts + 1) randomness =
      liftM (CostSpec.query (.inl (.inr (.inl
        (Security.digestInput parameter data.root message randomness firstCall))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message randomness
          else signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) randomness) := by
  rw [signCostSourceLoop]
  rfl

section Pairs

variable (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- Blocks of distinct randomizers differ, whatever their calls. -/
theorem pblk_ne_of_ne {ρ ρ' : Randomness} (h : ρ ≠ ρ') (call call' : DigestCall) :
    pblk parameter data message ρ call ≠ pblk parameter data message ρ' call' := fun heq =>
  h (Security.messageDigestInput_injective heq).2.2.2.1

/-- **The pair invariant of a state**: a pair whose index block is uncached is wholly uncached, and
a pair whose index block lands is wholly cached. The trial of the scan reads the index block alone,
so it preserves both: it only ever adds a rejected one. -/
def PairInv (state : DebtState HashInput HashOutput Coordinate) : Prop :=
  ∀ ρ, (state.cache (blk parameter data message ρ) = none →
      ∀ call, state.cache (pblk parameter data message ρ call) = none) ∧
    (∀ u0, state.cache (blk parameter data message ρ) = some u0 → Landed parameter (blockIndex u0) →
      ∀ call, (state.cache (pblk parameter data message ρ call)).isSome)

/-- Storing a rejected index block keeps the pair invariant: its pair is no longer fresh, and it
does not land. -/
theorem pairInv_store (state : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message state) (ρ : Randomness) (u0 : HashOutput)
    (hu : ¬Landed parameter (blockIndex u0)) :
    PairInv parameter data message (state.store (blk parameter data message ρ) u0) := by
  intro ρ'
  by_cases hρ : ρ' = ρ
  · have hfirst : (state.store (blk parameter data message ρ) u0).cache
        (blk parameter data message ρ') = some u0 := by
      rw [hρ]; simp [DebtState.store]
    refine ⟨fun h => absurd (hfirst.symm.trans h) (by simp), fun v h0 hl => ?_⟩
    rw [hfirst] at h0
    cases h0
    exact absurd hl hu
  · have hsame : ∀ call, (state.store (blk parameter data message ρ) u0).cache
        (pblk parameter data message ρ' call) = state.cache (pblk parameter data message ρ' call) :=
      fun call => store_cache_ne state _ _ (pblk_ne_of_ne parameter data message hρ call firstCall) u0
    exact ⟨fun h call => (hsame call).trans ((hinv ρ').1 ((hsame firstCall).symm.trans h) call),
      fun v h0 hl call => (hsame call) ▸ (hinv ρ').2 v ((hsame firstCall).symm.trans h0) hl call⟩

/-- A wholly cached pair has a block tuple. -/
theorem pcache_of_isSome (state : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (h : ∀ call, (state.cache (pblk parameter data message ρ call)).isSome) :
    ∃ u, pcache parameter data message state ρ = some u ∧
      ∀ call, state.cache (pblk parameter data message ρ call) = some (u call) := by
  refine ⟨fun call => (state.cache (pblk parameter data message ρ call)).get (h call), ?_,
    fun call => (Option.some_get (h call)).symm⟩
  unfold pcache
  exact allSome_of_eq _ _ fun call => (Option.some_get (h call)).symm

/-- Storing a rejected pair keeps the relation to the reference. -/
theorem related_storeAll (reference state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state) (ρ : Randomness)
    (hs : state.cache (blk parameter data message ρ) = none) (u : DigestCall → HashOutput)
    (hu : ¬Landed parameter (blockIndex (u firstCall))) :
    Related parameter data message reference (storeAll (pblk parameter data message ρ) u state) := by
  have href : reference.cache (blk parameter data message ρ) = none := by
    rcases hrel ρ with h | ⟨h, _⟩
    · rw [← h]; exact hs
    · exact h
  intro ρ'
  by_cases hρ : ρ' = ρ
  · subst hρ
    exact Or.inr ⟨href, u firstCall,
      storeAll_cache_self _ (pblk_injective parameter data message _) u state firstCall, hu⟩
  · have h : (storeAll (pblk parameter data message ρ) u state).cache (blk parameter data message ρ') =
        state.cache (blk parameter data message ρ') :=
      storeAll_cache_other _ _ _ _ fun call =>
        pblk_ne_of_ne parameter data message (Ne.symm hρ) call firstCall
    rw [h]
    exact hrel ρ'

/-- Storing a rejected pair keeps the pair invariant. -/
theorem pairInv_storeAll (state : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message state) (ρ : Randomness)
    (u : DigestCall → HashOutput) (hu : ¬Landed parameter (blockIndex (u firstCall))) :
    PairInv parameter data message (storeAll (pblk parameter data message ρ) u state) := by
  intro ρ'
  by_cases hρ : ρ' = ρ
  · subst hρ
    have hfirst : (storeAll (pblk parameter data message ρ') u state).cache
        (blk parameter data message ρ') = some (u firstCall) :=
      storeAll_cache_self _ (pblk_injective parameter data message _) u state firstCall
    refine ⟨fun h => absurd (hfirst.symm.trans h) (by simp), fun u0 h0 hl => ?_⟩
    rw [hfirst] at h0
    cases h0
    exact absurd hl hu
  · have hsame : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
        (pblk parameter data message ρ' call) = state.cache (pblk parameter data message ρ' call) :=
      fun call => storeAll_cache_other _ _ _ _ fun call' =>
        pblk_ne_of_ne parameter data message (Ne.symm hρ) call' call
    exact ⟨fun h call => (hsame call).trans ((hinv ρ').1 ((hsame firstCall).symm.trans h) call),
      fun u0 h0 hl call => (hsame call) ▸ (hinv ρ').2 u0 ((hsame firstCall).symm.trans h0) hl call⟩

/-- Storing one pair leaves the others related to the reference. -/
theorem relatedOff_storeAll (reference state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state) (ρ : Randomness)
    (u : DigestCall → HashOutput) :
    RelatedOff parameter data message reference
      (storeAll (pblk parameter data message ρ) u state) ρ := by
  intro ρ' hρ'
  have h : (storeAll (pblk parameter data message ρ) u state).cache (blk parameter data message ρ') =
      state.cache (blk parameter data message ρ') :=
    storeAll_cache_other _ _ _ _ fun call =>
      pblk_ne_of_ne parameter data message (Ne.symm hρ') call firstCall
  rw [h]
  exact hrel ρ'

end Pairs

section Scan

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- The status of the randomizers of the message in a state. -/
noncomputable def stOf (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness) : St :=
  (s.cache (blk parameter data message ρ)).elim .fresh fun u0 =>
    if Landed parameter (blockIndex u0) then .hit else .miss

/-- **One trial of the scan**, with any continuation, for any value `F` of the result, the reveals
and the state that a fresh untargeted store can only raise, scaled by a weight `ω` of the state that
storing the trial's pair leaves alone (`trial_boundF` takes `ω = 1`; the weighted scan, the survival
weight). The trial reads the index block alone, so a fresh pair is only drawn whole by the final
assembly that follows it (`interp_presample_new`). -/
theorem trial_boundScaled
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (F : Option (Option Signature) → List Coordinate → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hFabort : ∀ s', F none [] s' = 0)
    (hFstore : ∀ r R (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      tg.kind y = .none → s'.cache y = none → F r R s' ≤ F r R (s'.store y v))
    (ω : DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[x = out] *
          F out.1.1 out.1.2.1 out.2 ≤ ω s' * pairWeight parameter data message reference gf gp ρ u)
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hω : ∀ u, ω (storeAll (pblk parameter data message ρ) u state) = ω state)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let x ← interp tg initial model cont b s'}[x = out] * F out.1.1 out.1.2.1 out.2 ≤
          ω s' * bound)
    (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[x = out] * F out.1.1 out.1.2.1 out.2 ≤
      ω state * (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed parameter (blockIndex u0) then poolValue parameter data message reference gp ρ
          else bound) := by
  rw [interp_ordinary]
  split_ifs with h1
  · rw [ordinaryStep, hparse ρ firstCall]
    simp only
    rw [OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    cases hc : state.cache (blk parameter data message ρ) with
    | some u0 =>
        rw [readOutside_cached _ state u0 hc, OracleComp.tsum_prEvent_pure_mul]
        simp only [Option.elim]
        by_cases hl : Landed parameter (blockIndex u0)
        · rw [ite_eq_left hl, ite_eq_left hl]
          obtain ⟨u, hu, hucall⟩ :=
            pcache_of_isSome parameter data message state ρ ((hinv ρ).2 u0 hc hl)
          have hu0 : u firstCall = u0 := Option.some_inj.1 ((hucall firstCall).symm.trans hc)
          have href : reference.cache (blk parameter data message ρ) = some u0 := by
            rw [← hpair firstCall]; exact hc
          have hpcsame : pcache parameter data message reference ρ =
              pcache parameter data message state ρ := by
            unfold pcache
            exact congrArg _ (funext fun call => (hpair call).symm)
          have hpv : poolValue parameter data message reference gp ρ = gp ρ (viewOf u) := by
            unfold poolValue
            rw [hpcsame.trans hu]
            simp only [Option.elim, hu0]
            rw [ite_eq_left hl]
          have hpw : pairWeight parameter data message reference gf gp ρ u = gp ρ (viewOf u) := by
            unfold pairWeight
            rw [ite_eq_right (by rw [href]; simp)]
          rw [hpv, ← hpw]
          exact hfinish state u _ (fun ρ' _ => hrel ρ') hucall (by rw [hu0]; exact hl)
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih state hrel hinv (fun _ _ => rfl) _
    | none =>
        have hfresh : ∀ call, state.cache (pblk parameter data message ρ call) = none := (hinv ρ).1 hc
        have href : reference.cache (blk parameter data message ρ) = none := by
          rw [← hpair firstCall]; exact hc
        rw [readOutside_fresh _ state hc, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim]
        refine le_trans (interp_presample_new tg initial model (pblk parameter data message ρ)
          (pblk_injective parameter data message ρ) (hkind ρ) firstCall
          (fun first => if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
            else cont) (budget - 1) state hfresh (fun out => F out.1.1 out.1.2.1 out.2)
          (fun out i v hy => hFstore _ _ _ _ v (hkind ρ i) hy)) ?_
        have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
            (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have hrhs : ω state *
            (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
              (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
            ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ *
              ∑ u : DigestCall → HashOutput, ω state *
                (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound) := by
          rw [tsum_uniform_eq, hcard, mul_left_comm, Finset.mul_sum]
        rw [hrhs]
        refine mul_le_mul_right (Finset.sum_le_sum fun u _ => ?_) _
        rw [← hω u]
        by_cases hl : Landed parameter (blockIndex (u firstCall))
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hall : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
              (pblk parameter data message ρ call) = some (u call) :=
            fun call => storeAll_cache_self _ (pblk_injective parameter data message ρ) u state call
          have hpw : pairWeight parameter data message reference gf gp ρ u = gf (viewOf u) := by
            unfold pairWeight
            rw [ite_eq_left href, ite_eq_left hl]
          rw [← hpw]
          exact hfinish _ u _ (relatedOff_storeAll parameter data message reference state hrel ρ u) hall hl
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih _ (related_storeAll parameter data message reference state hrel ρ hc u hl)
            (pairInv_storeAll parameter data message state hinv ρ u hl)
            (fun x hx => storeAll_cache_other _ _ _ _ fun call => Ne.symm (hx call)) _
  · rw [OracleComp.tsum_prEvent_pure_mul, hFabort]
    exact zero_le

/-- **One trial of the scan**, with any continuation, for any value `F` of the result, the reveals
and the state that a fresh untargeted store can only raise (`trial_boundScaled` at `ω = 1`). -/
theorem trial_boundF
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (F : Option (Option Signature) → List Coordinate → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hFabort : ∀ s', F none [] s' = 0)
    (hFstore : ∀ r R (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      tg.kind y = .none → s'.cache y = none → F r R s' ≤ F r R (s'.store y v))
    (hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[x = out] *
          F out.1.1 out.1.2.1 out.2 ≤ pairWeight parameter data message reference gf gp ρ u)
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let x ← interp tg initial model cont b s'}[x = out] * F out.1.1 out.1.2.1 out.2 ≤ bound)
    (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[x = out] * F out.1.1 out.1.2.1 out.2 ≤
      (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed parameter (blockIndex u0) then poolValue parameter data message reference gp ρ
          else bound) := by
  simpa only [one_mul] using trial_boundScaled tg initial model parameter data message hparse hkind reference ρ
    gf gp F hFabort hFstore (fun _ => 1) (by simpa only [one_mul] using hfinish) bound state (fun _ => rfl)
    hrel hinv hpair cont (by simpa only [one_mul] using hih) budget

/-- **One trial of the scan**, with any continuation, for a value of the result and the state
(`trial_boundF`). -/
theorem trial_boundS
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (W : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hWabort : ∀ s', W none s' = 0)
    (hWstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → W r s' ≤ W r (s'.store y v))
    (hWfin : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        W out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0))
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let x ← interp tg initial model cont b s'}[x = out] * W out.1.1 out.2 ≤ bound)
    (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[x = out] *
        W out.1.1 out.2 ≤
      (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed parameter (blockIndex u0) then poolValue parameter data message reference gp ρ
          else bound) := by
  have hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[x = out] *
          W out.1.1 out.2 ≤ pairWeight parameter data message reference gf gp ρ u := by
    intro s' u b hrel' hs' _
    refine le_trans (tsum_le_tsum fun out => ?_) (finish_boundAll tg initial model parameter data message ρ
      (hparse ρ) s' u hs' _ b)
    by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')
    · exact mul_le_mul_right (hWfin s' u b hrel' hs' out hout) _
    · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
  exact trial_boundF tg initial model parameter data message hparse hkind reference ρ gf gp
    (fun r _ s' => W r s') (fun s' => hWabort s') (fun r _ s' y v _ hy => hWstore r s' y v hy) hfinish bound state
    hrel hinv hpair cont hih budget

/-- **A trial's bound is a step of the walk**: on a state that agrees with the reference on the
trial's index block, the bound that `trial_boundF` gives a trial, its continuation within the walk
from the next randomizer, is the walk from this one. -/
theorem trial_walk_le (reference state : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (attempts : ℕ)
    (h0 : state.cache (blk parameter data message ρ) = reference.cache (blk parameter data message ρ)) :
    (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else
            walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
              (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
              (nextRand (data.steps message) ρ)))
        (fun u0 => if Landed parameter (blockIndex u0) then poolValue parameter data message reference gp ρ
          else walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand (data.steps message) ρ)) ≤
      walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
        (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 (attempts + 1) ρ := by
  rw [h0]
  cases hc : reference.cache (blk parameter data message ρ) with
  | none =>
      have hst : stOf parameter data message reference ρ = .fresh := by simp [stOf, hc]
      rw [walk_succ_fresh _ _ _ _ hst]
      simp only [Option.elim]
      set bound := walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
        (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
        (nextRand (data.steps message) ρ)
      have hsplit : (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
          (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
            (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0)) +
          bound * ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
            (if Landed parameter (blockIndex (u firstCall)) then 0 else 1) := by
        rw [← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun u => ?_
        split_ifs
        · simp [-SampleableType.prEvent_uniformSample]
        · simp [-SampleableType.prEvent_uniformSample, mul_comm]
      rw [hsplit, unlanded_mass parameter, fresh_view_mean parameter gf, mul_comm bound]
  | some u0 =>
      simp only [Option.elim]
      by_cases hl : Landed parameter (blockIndex u0)
      · have hst : stOf parameter data message reference ρ = .hit := by simp [stOf, hc, hl]
        rw [walk_succ_hit _ _ _ _ hst, ite_eq_left hl]
      · have hst : stOf parameter data message reference ρ = .miss := by simp [stOf, hc, hl]
        rw [walk_succ_miss _ _ _ _ hst, ite_eq_right hl]

/-- **The scan from a start.** The weight of the signed pair is at most the walk value over the
reference cache: a cached landed pair pays its pool value, a fresh pair that lands pays the fresh
average. The state may differ from the reference by rejected blocks behind the start. -/
theorem scan_boundW
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (W : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hWabort : ∀ s', W none s' = 0)
    (hWstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → W r s' ≤ W r (s'.store y v))
    (hWnone : ∀ s' : DebtState HashInput HashOutput Coordinate, Related parameter data message reference s' →
      W (some none) s' = 0)
    (hWfin : ∀ (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate)
      (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        W out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0)) :
    ∀ attempts, attempts ≤ 2 ^ 144 → ∀ budget state ρ, Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call) =
        reference.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget state}[x = out] *
          W out.1.1 out.2 ≤
        walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ hrel _ _
      change ∑' out, Pr{let x ← interp tg initial model (pure none) budget state}[x = out] * W out.1.1 out.2 ≤ _
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      change W (some none) state ≤ _
      rw [hWnone state hrel]
      exact bot_le
  | succ attempts ih =>
      intro hA budget state ρ hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
          (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) ρ)) b s'}[x = out] *
            W out.1.1 out.2 ≤
          walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand (data.steps message) ρ) := by
        intro s' hrel' hinv' hsame b
        refine ih (Nat.le_of_succ_le hA) b s' (nextRand (data.steps message) ρ) hrel' hinv' fun i hi call => ?_
        have hpow : (nextRand (data.steps message) ^ i) (nextRand (data.steps message) ρ) = (nextRand (data.steps message) ^ (i + 1)) ρ := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow, hsame _ fun call' => pblk_ne_of_ne parameter data message
          (nextRand_pow_ne (data.steps message) ρ (i + 1) (Nat.succ_pos i) (by omega)) call call']
        exact hahead (i + 1) (Nat.succ_lt_succ hi) call
      refine le_trans (trial_boundS tg initial model parameter data message hparse hkind reference ρ gf gp W hWabort
        hWstore (hWfin ρ) _ state hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget) ?_
      exact trial_walk_le parameter data message reference state ρ gf gp attempts
        (hahead 0 (Nat.succ_pos attempts) firstCall)

end Scan

section Post

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- **The scan, support.** -/
theorem scan_post (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ ρ digest budget (s1 : DebtState HashInput HashOutput Coordinate), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail) :
    ∀ attempts budget (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness), Prepared initial s →
      ∀ out ∈ support (interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget s),
        ∀ r, out.1.1 = some r → SignPost parameter data message Fail s out.2 out.1.2.1 r := by
  intro attempts
  induction attempts with
  | zero =>
      intro budget s ρ _ out hout r hr
      change out ∈ support (interp tg initial model (pure none) budget s) at hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      cases hr
      exact Or.inl ⟨rfl, rfl, fun ρ => RelatedAt.refl parameter data message s ρ⟩
  | succ attempts ih =>
      intro budget s ρ hprep out hout r hr
      rw [signCostSourceLoop_succ, interp_ordinary] at hout
      split_ifs at hout with h1
      · rw [ordinaryStep, hparse ρ firstCall] at hout
        simp only at hout
        rw [support_bind] at hout
        obtain ⟨res, hres, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        simp only at hr ⊢
        have hstep : res.2.cache (blk parameter data message ρ) = some res.1 ∧
            (s.cache (blk parameter data message ρ) = none ∨
              s.cache (blk parameter data message ρ) = some res.1) ∧
            (∀ x, x ≠ blk parameter data message ρ → res.2.cache x = s.cache x) ∧
            Prepared initial res.2 := by
          cases hc0 : s.cache (blk parameter data message ρ) with
          | some u =>
              rw [readOutside_cached _ s u hc0, support_pure, Set.mem_singleton_iff] at hres
              rw [hres]
              exact ⟨hc0, Or.inr rfl, fun _ _ => rfl, hprep⟩
          | none =>
              rw [readOutside_fresh _ s hc0, support_map] at hres
              obtain ⟨u, _, rfl⟩ := hres
              exact ⟨by simp [DebtState.store], Or.inl rfl, fun x hx => store_cache_ne s _ x hx u,
                prepared_store initial s hprep _ u hc0⟩
        obtain ⟨hb0, hb0s, hrest, hprep1⟩ := hstep
        by_cases hl : Landed parameter (blockIndex res.1)
        · rw [ite_eq_left hl] at ho
          obtain ⟨u, hu0s, hpc, hfother, hfrev, hfsig, hffail⟩ :=
            finish_post tg initial model parameter data message hparse Fail hfail ρ _ res.2 hprep1 o ho r hr
          have hufirst : u firstCall = res.1 := by
            rcases hu0s firstCall with h | h
            · exact absurd (hb0.symm.trans h) (by simp)
            · exact Option.some_inj.1 (h.symm.trans hb0)
          refine Or.inr ⟨ρ, u, ⟨hpc, by rw [hufirst]; exact hl, by rw [hufirst]; exact hb0s,
            fun ρ' hρ' => ?_⟩, hfrev, hfsig, fun hn => ?_⟩
          · exact Or.inl ((hfother _ (msgInput_digestInput parameter data.root message ρ' firstCall)
              (fun call => pblk_ne_of_ne parameter data message hρ' firstCall call)).trans
              (hrest _ (blk_ne_of_ne parameter data message hρ')))
          · obtain ⟨hrv, hfl⟩ := hffail hn
            exact ⟨hrv, fun _ => hfl⟩
        · rw [ite_eq_right hl] at ho
          have hrel1 : ∀ ρ', RelatedAt parameter data message s res.2 ρ' := by
            intro ρ'
            by_cases hρ : ρ' = ρ
            · subst hρ
              rcases hb0s with hn | hs
              · exact Or.inr ⟨hn, res.1, hb0, hl⟩
              · exact Or.inl (hb0.trans hs.symm)
            · exact Or.inl (hrest _ (blk_ne_of_ne parameter data message hρ))
          rcases ih _ res.2 (nextRand (data.steps message) ρ) hprep1 o ho r hr with ⟨hrn, hrv, hrel⟩ | ⟨ρs, u, hsel, hrev, hsig, hfl⟩
          · exact Or.inl ⟨hrn, hrv, fun ρ' => (hrel1 ρ').trans parameter data message (hrel ρ')⟩
          · obtain ⟨hs0, hland, hs0r, hothers⟩ := hsel
            have hr1 := hrel1 ρs
            refine Or.inr ⟨ρs, u, ⟨hs0, hland, ?_, fun ρ' hρ' =>
              (hrel1 ρ').trans parameter data message (hothers ρ' hρ')⟩, hrev, hsig, fun hn => ?_⟩
            · rcases hr1 with he | ⟨hn', _⟩
              · rw [← he]; exact hs0r
              · exact Or.inl hn'
            · obtain ⟨hrv, hfl'⟩ := hfl hn
              refine ⟨hrv, fun hnone => hfl' ?_⟩
              rcases hr1 with he | ⟨_, u, hu, hnl⟩
              · rw [he]; exact hnone
              · rcases hs0r with h | h
                · exact h
                · rw [hu] at h
                  cases h
                  exact absurd hland hnl
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hr
        cases hr

/-- **The scan signer, support.** -/
theorem source_post (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ ρ digest budget (s1 : DebtState HashInput HashOutput Coordinate), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget : ℕ) (s : DebtState HashInput HashOutput Coordinate) (hprep : Prepared initial s) :
    ∀ out ∈ support (interp tg initial model (signCostSource parameter data message) budget s),
      ∀ r, out.1.1 = some r → SignPost parameter data message Fail s out.2 out.1.2.1 r := by
  intro out hout r hr
  -- on `signCostSource` itself: rewriting its unfolding makes the kernel unfold the uniform sample
  have heq : interp tg initial model (signCostSource parameter data message) budget s = _ :=
    interp_liftProb_bind tg initial model _ _ budget s
  rw [heq, support_bind] at hout
  obtain ⟨ρ, _, hout⟩ := Set.mem_iUnion₂.1 hout
  exact scan_post tg initial model parameter data message hparse Fail hfail _ budget s ρ hprep out hout r hr

/-- A completed final assembly holds every block of the pair it signed: its digest call reads
them all, and the run only grows the cache. -/
theorem finish_pcache (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (ρ : Randomness) (budget : ℕ) (s' : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) budget s'))
    (hsome : out.1.1 ≠ none) (call : DigestCall) :
    (out.2.cache (pblk parameter data message ρ call)).isSome := by
  rw [finishCostSource_eq] at hout
  obtain ⟨u, b, s2, o, _, hs2, _, _, ho, _, _, hst⟩ :=
    all_read_support tg initial model _ (pblk_injective parameter data message ρ) (hparse ρ) s'
      _ budget out hout hsome
  rw [hst, (interp_extends tg initial model _ b s2 o ho).1 _ _ (hs2 call)]
  rfl

/-- **The scan keeps the pair invariant** of a call that completes. An aborted call can leave a
landed pair half read, so the second half of the invariant needs the result. -/
theorem scan_pairInv (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none) :
    ∀ attempts budget (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness),
      PairInv parameter data message s →
      ∀ out ∈ support (interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget s),
        ∀ r, out.1.1 = some r → PairInv parameter data message out.2 := by
  intro attempts
  induction attempts with
  | zero =>
      intro budget s ρ hinv out hout _ _
      change out ∈ support (interp tg initial model (pure none) budget s) at hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hinv
  | succ attempts ih =>
      intro budget s ρ hinv out hout r hr
      rw [signCostSourceLoop_succ, interp_ordinary] at hout
      split_ifs at hout with h1
      · rw [ordinaryStep, hparse ρ firstCall] at hout
        simp only at hout
        rw [support_bind] at hout
        obtain ⟨res, hres, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        simp only at hr
        show PairInv parameter data message o.2
        have hstep : res.2.cache (blk parameter data message ρ) = some res.1 ∧
            (∀ x, x ≠ blk parameter data message ρ → res.2.cache x = s.cache x) ∧
            (res.2 = s ∨ res.2 = s.store (blk parameter data message ρ) res.1) := by
          cases hc0 : s.cache (blk parameter data message ρ) with
          | some v =>
              rw [readOutside_cached _ s v hc0, support_pure, Set.mem_singleton_iff] at hres
              rw [hres]
              exact ⟨hc0, fun _ _ => rfl, Or.inl rfl⟩
          | none =>
              rw [readOutside_fresh _ s hc0, support_map] at hres
              obtain ⟨v, _, rfl⟩ := hres
              exact ⟨by simp [DebtState.store], fun x hx => store_cache_ne s _ x hx v, Or.inr rfl⟩
        obtain ⟨hb0, hrest, hres2⟩ := hstep
        by_cases hl : Landed parameter (blockIndex res.1)
        · rw [ite_eq_left hl] at ho
          have hkeep := finish_keeps_msg tg initial model parameter data message ρ (budget - 1) res.2 o ho
          have hall := finish_pcache tg initial model parameter data message hparse ρ (budget - 1) res.2 o ho
            (by rw [hr]; simp)
          intro ρ'
          by_cases hρ : ρ' = ρ
          · refine ⟨fun h call => ?_, fun _ _ _ call => by rw [hρ]; exact hall call⟩
            exfalso
            have hs := hall firstCall
            rw [hρ] at h
            rw [show o.2.cache (pblk parameter data message ρ firstCall) = none from h] at hs
            simp at hs
          · have hcall : ∀ call, o.2.cache (pblk parameter data message ρ' call) =
                s.cache (pblk parameter data message ρ' call) := fun call =>
              (hkeep _ (msgInput_digestInput parameter data.root message ρ' call)
                fun c' => pblk_ne_of_ne parameter data message hρ call c').trans
                (hrest _ (pblk_ne_of_ne parameter data message hρ call firstCall))
            refine ⟨fun h call => (hcall call).trans ((hinv ρ').1 ((hcall firstCall).symm.trans h) call),
              fun v h0 hland call => ?_⟩
            rw [hcall call]
            exact (hinv ρ').2 v ((hcall firstCall).symm.trans h0) hland call
        · rw [ite_eq_right hl] at ho
          have hinv1 : PairInv parameter data message res.2 := by
            rcases hres2 with h | h
            · rw [h]; exact hinv
            · rw [h]; exact pairInv_store parameter data message s hinv ρ res.1 hl
          exact ih _ res.2 _ hinv1 o ho r hr
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout] at hr
        cases hr

/-- **The scan signer keeps the pair invariant** of a call that completes. -/
theorem source_pairInv (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (budget : ℕ) (s : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message s) :
    ∀ out ∈ support (interp tg initial model (signCostSource parameter data message) budget s),
      ∀ r, out.1.1 = some r → PairInv parameter data message out.2 := by
  intro out hout r hr
  -- on `signCostSource` itself: rewriting its unfolding makes the kernel unfold the uniform sample
  have heq : interp tg initial model (signCostSource parameter data message) budget s = _ :=
    interp_liftProb_bind tg initial model _ _ budget s
  rw [heq, support_bind] at hout
  obtain ⟨ρ, _, hout⟩ := Set.mem_iUnion₂.1 hout
  exact scan_pairInv tg initial model parameter data message hparse _ budget s ρ hinv out hout r hr

/-- The scan only queries message inputs of the signed message. -/
theorem avoids_scan :
    ∀ attempts ρ, Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate)
      (fun x => IsMsgInput x ∧ ∀ ρ call, x ≠ pblk parameter data message ρ call)
      (signCostSourceLoop parameter data message (data.step message) attempts ρ) := by
  intro attempts
  induction attempts with
  | zero => intro _; exact avoids_pure _ _
  | succ attempts ih =>
      intro ρ
      rw [signCostSourceLoop_succ]
      refine (avoids_query_bind _ _ _).2 ⟨fun bytes hb hx => ?_, fun first => ?_⟩
      · cases hb
        exact hx.2 ρ firstCall rfl
      · split_ifs
        · rw [finishCostSource_eq]
          exact avoids_bind _ (avoids_sequenceFin _ _ fun call =>
            avoids_read _ _ fun hx => hx.2 ρ call rfl)
            fun _ => avoids_mono (fun x hx => hx.1) (avoids_finishRest parameter data message ρ _)
        · exact ih _

theorem avoids_source :
    Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate)
      (fun x => IsMsgInput x ∧ ∀ ρ call, x ≠ pblk parameter data message ρ call)
      (signCostSource parameter data message) :=
  avoids_bind _ (avoids_liftProb _ _) fun ρ => avoids_scan parameter data message _ ρ

end Post

end FORS.Security.GraphView
end
