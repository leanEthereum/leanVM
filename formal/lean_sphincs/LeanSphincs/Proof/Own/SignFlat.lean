module

public import LeanSphincs.Proof.LazyRun.PreparedRun
public import LeanSphincs.Proof.ScanSigner.Scan

@[expose] public section

section

/-! Computations that do not raise a potential of the state in expectation (`Flat`): closure under `pure`,
`bind`, single steps and sequences, and replayed hash computations, which leave the state unchanged. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Fintype ι] in
/-- An invariant kept by every step holds in every state a run ends in, aborted or not. -/
theorem interp_inv (Inv : DebtState D R ι → Prop)
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget state, Inv state → ∀ out ∈ support (interp tg initial model computation budget state),
      Inv out.2 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state hs out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hs
  | query_bind input next ih =>
      intro budget state hs out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        exact ih result.1 _ result.2 (hinv input state hs result hresult) inner hinner
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        exact hs

/-- The computation does not raise `Φ` in expectation, from any interpreter budget and any state of `Inv`,
whether it ends or is aborted. -/
def Flat (Inv : DebtState D R ι → Prop) (Φ : DebtState D R ι → ℝ≥0∞) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι) α) : Prop :=
  ∀ budget state, Inv state →
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * Φ out.2 ≤ Φ state

variable (Inv : DebtState D R ι → Prop) (Φ : DebtState D R ι → ℝ≥0∞)

omit [Fintype ι] in
theorem flat_of_support {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α)
    (h : ∀ budget state, Inv state → ∀ out ∈ support (interp tg initial model computation budget state),
      Φ out.2 ≤ Φ state) : Flat tg initial model Inv Φ computation := by
  intro budget state hs
  calc ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * Φ out.2
      ≤ ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * Φ state := by
        refine tsum_le_tsum fun out => ?_
        by_cases ho : out ∈ support (interp tg initial model computation budget state)
        · exact mul_le_mul_right (h budget state hs out ho) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho, zero_mul, zero_mul]
    _ ≤ Φ state := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

omit [Fintype ι] in
/-- A computation that leaves the state unchanged is flat. -/
theorem flat_of_state_eq {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α)
    (h : ∀ budget state, Inv state → ∀ out ∈ support (interp tg initial model computation budget state),
      out.2 = state) : Flat tg initial model Inv Φ computation :=
  flat_of_support tg initial model Inv Φ computation fun budget state hs out ho => by
    rw [h budget state hs out ho]

omit [Fintype ι] in
theorem flat_pure {α : Type} (value : α) :
    Flat tg initial model Inv Φ (pure value : OracleComp (SourceCostSpec D R ι) α) := by
  intro budget state _
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]

variable {Inv Φ}

omit [Fintype ι] in
theorem flat_bind
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    {α β : Type} {first : OracleComp (SourceCostSpec D R ι) α}
    {next : α → OracleComp (SourceCostSpec D R ι) β} (hfirst : Flat tg initial model Inv Φ first)
    (hnext : ∀ value, Flat tg initial model Inv Φ (next value)) :
    Flat tg initial model Inv Φ (first >>= next) := by
  intro budget state hs
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  refine le_trans (tsum_le_tsum fun o => ?_) (hfirst budget state hs)
  by_cases ho : o ∈ support (interp tg initial model first budget state)
  · refine mul_le_mul_right ?_ _
    have hso := interp_inv tg initial model Inv hinv first budget state hs o ho
    obtain ⟨⟨result, reveals, entries, touches⟩, state'⟩ := o
    cases result with
    | none =>
        simp only [interpThen]
        rw [OracleComp.tsum_prEvent_pure_mul]
    | some value =>
        simp only [interpThen]
        rw [OracleComp.tsum_prEvent_map_mul]
        exact hnext value _ state' hso
  · rw [(prEvent_eq_zero_of_not_mem_support _) ho, zero_mul, zero_mul]

omit [Fintype ι] in
/-- One query whose step does not raise `Φ` in expectation. -/
theorem flat_query (input : (SourceCostSpec D R ι).Domain)
    (h : ∀ state, Inv state →
      ∑' r, Pr{let x ← costStep model input state}[x = r] * Φ r.2 ≤ Φ state) :
    Flat tg initial model Inv Φ (liftM ((SourceCostSpec D R ι).query input)) := by
  intro budget state hs
  rw [← bind_pure (liftM ((SourceCostSpec D R ι).query input)), interp_query_bind]
  split_ifs with hcost
  · rw [OracleComp.tsum_prEvent_bind_mul]
    refine le_trans (tsum_le_tsum fun r => ?_) (h state hs)
    refine mul_le_mul_right ?_ _
    rw [OracleComp.tsum_prEvent_map_mul, interp_pure, OracleComp.tsum_prEvent_pure_mul]
  · rw [OracleComp.tsum_prEvent_pure_mul]

variable (Inv Φ)

omit [Fintype ι] in
theorem flat_tick (amount : ℕ) :
    Flat tg initial model Inv Φ (tick (D := D) (R := R) (ι := ι) amount) := by
  unfold tick
  refine flat_query tg initial model (.inr amount) fun state _ => ?_
  change ∑' r, Pr{let x ← (pure ((), state) : ProbComp _)}[x = r] * Φ r.2 ≤ _
  rw [OracleComp.tsum_prEvent_pure_mul]

omit [Fintype ι] in
theorem flat_drawQuery (draw : ℕ) :
    Flat tg initial model Inv Φ (liftM ((SourceCostSpec D R ι).query (.inl (.inl draw)))) := by
  refine flat_query tg initial model (.inl (.inl draw)) fun state _ => ?_
  rw [costStep_inl, lazyStep_draw, OracleComp.tsum_prEvent_map_mul]
  dsimp only
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

variable {Inv Φ}

omit [Fintype ι] in
/-- Lifted private randomness. -/
theorem flat_liftProb
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    {α : Type} (sample : ProbComp α) :
    Flat tg initial model Inv Φ (liftM sample : OracleComp (SourceCostSpec D R ι) α) := by
  induction sample using OracleComp.inductionOn with
  | pure value =>
      rw [liftM_pure]
      exact flat_pure tg initial model Inv Φ value
  | query_bind query rest ih =>
      rw [liftM_bind]
      exact flat_bind tg initial model hinv (flat_drawQuery tg initial model Inv Φ query) ih

omit [Fintype ι] in
theorem flat_reveal (coordinate : ι)
    (h : ∀ state, Inv state →
      ∑' r, Pr{let x ← sampleCoordinate coordinate state}[x = r] * Φ r.2 ≤ Φ state) :
    Flat tg initial model Inv Φ (reveal (D := D) (R := R) coordinate) := by
  unfold reveal
  refine flat_query tg initial model (.inl (.inr (.inr coordinate))) fun state hs => ?_
  rw [costStep_inl, lazyStep_reveal]
  exact h state hs

omit [Fintype ι] in
/-- One ordinary hash query whose step does not raise `Φ` in expectation. -/
theorem flat_ordinary (bytes : D)
    (h : ∀ state, Inv state →
      ∑' r, Pr{let x ← ordinaryStep model bytes state.known state}[x = r] * Φ r.2 ≤ Φ state) :
    Flat tg initial model Inv Φ (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl bytes))))) := by
  refine flat_query tg initial model (.inl (.inr (.inl bytes))) fun state hs => ?_
  rw [costStep_ordinary]
  exact h state hs

omit [Fintype ι] in
theorem flat_sequenceFin
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    {α : Type} : ∀ {n : ℕ} (computation : Fin n → OracleComp (SourceCostSpec D R ι) α),
      (∀ i, Flat tg initial model Inv Φ (computation i)) →
        Flat tg initial model Inv Φ (Concrete.sequenceFin computation)
  | 0, _, _ => flat_pure tg initial model Inv Φ _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact flat_bind tg initial model hinv (h 0) fun _ =>
        flat_bind tg initial model hinv
          (flat_sequenceFin hinv (fun i : Fin n => computation i.succ) fun i => h i.succ)
          fun _ => flat_pure tg initial model Inv Φ _

omit [Fintype ι] in
theorem flat_sequenceDep
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2) :
    ∀ {n : ℕ} {α : Fin n → Type} (computation : (i : Fin n) → OracleComp (SourceCostSpec D R ι) (Option (α i))),
      (∀ i, Flat tg initial model Inv Φ (computation i)) →
        Flat tg initial model Inv Φ (Concrete.sequenceDep computation)
  | 0, _, _, _ => flat_pure tg initial model Inv Φ _
  | _ + 1, α, computation, h => by
      unfold Concrete.sequenceDep
      refine flat_bind tg initial model hinv (h 0) fun head => ?_
      rcases head with _ | head
      · exact flat_pure tg initial model Inv Φ _
      · refine flat_bind tg initial model hinv
          (flat_sequenceDep hinv (α := fun i => α i.succ) (fun i => computation i.succ) fun i => h i.succ)
          fun tail => ?_
        rcases tail with _ | tail <;> exact flat_pure tg initial model Inv Φ _

omit [Fintype ι] in
/-- A replayed hash computation leaves the state unchanged: every query of the recorded run is unparsed and
cached in the state, whether the replay ends or is aborted. -/
theorem interp_liftHash_replay_unchanged [DecidableEq D] {α : Type} (c : OracleComp (D →ₒ R) α)
    (hrow : c.IsQueryBoundP (fun x => ¬model.Plain x) 0) :
    ∀ (cache0 : QueryCache (D →ₒ R)), ∀ r ∈ support ((simulateQ (randomOracle (spec := D →ₒ R)) c).run cache0),
      ∀ budget (s : DebtState D R ι), (∀ x v, r.2 x = some v → s.cache x = some v) →
        ∀ out ∈ support (interp tg initial model (liftM c : OracleComp (SourceCostSpec D R ι) α) budget s),
          out.2 = s := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro cache0 r _ budget s _ out hout
      rw [liftM_pure, interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
  | query_bind t next ih =>
      intro cache0 r hr budget s hcache out hout
      rw [isQueryBoundP_query_bind_iff] at hrow
      have hparse : model.Plain t := by
        rcases hrow.1 with h | h
        · exact Classical.not_not.mp h
        · exact absurd h (lt_irrefl 0)
      have hnext : ∀ u, (next u).IsQueryBoundP (fun x => ¬model.Plain x) 0 := by
        intro u
        have := hrow.2 u
        split_ifs at this
        exact this
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind] at hr
      obtain ⟨a, ha, hr⟩ := Set.mem_iUnion₂.1 hr
      change a ∈ support ((randomOracle (spec := D →ₒ R) t).run cache0) at ha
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
      · rw [ordinaryStep_plain _ _ _ _ (hparse)] at hout
        rw [readOutside_cached t s a.1 hst, pure_bind, support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih a.1 (hnext a.1) a.2 r hr (budget - 1) s hcache o ho
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]

end leanSphincs.Security.HiddenDebt

end

section

/-! A signing call does not raise a potential that the message-digest queries and the reveals do not raise:
the signer's other queries replay the prepared encoding searches, which leave the state unchanged. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Signer

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData)
  {Inv : State → Prop} {Φ : State → ℝ≥0∞}
  (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
  (hdigest : ∀ x, IsMsgInput x → ∀ state, Inv state →
    ∑' r, Pr{let y ← ordinaryStep model x state.known state}[y = r] * Φ r.2 ≤ Φ state)
  (hreveal : ∀ c state, Inv state →
    ∑' r, Pr{let y ← sampleCoordinate c state}[y = r] * Φ r.2 ≤ Φ state)
  (hsearch : ∀ index lay, Flat tg initial model Inv Φ
    (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))

include hinv hsearch in
theorem flat_layerCostSearch (index : Index) (lay : Layer) :
    Flat tg initial model Inv Φ (layerCostSearch parameter data index lay) := by
  unfold layerCostSearch
  refine flat_bind tg initial model hinv (flat_tick tg initial model Inv Φ _) fun _ => ?_
  refine flat_bind tg initial model hinv (hsearch index lay) fun found => ?_
  rcases found with _ | pair
  · exact flat_pure tg initial model Inv Φ _
  · exact flat_bind tg initial model hinv (flat_tick tg initial model Inv Φ _) fun _ =>
      flat_pure tg initial model Inv Φ _

include hinv hreveal in
theorem flat_treeCostSource (index : Index) (κ : FTree) (leaf : FLeaf) :
    Flat tg initial model Inv Φ (treeCostSource data index κ leaf) := by
  unfold treeCostSource
  exact flat_bind tg initial model hinv
    (flat_sequenceFin tg initial model hinv _ fun _ => flat_reveal tg initial model _ (hreveal _))
    fun _ => flat_pure tg initial model Inv Φ _

include hinv hreveal hsearch in
theorem flat_finishRest (message : Message) (randomness : Randomness) (digest : MessageDigest) :
    Flat tg initial model Inv Φ (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine flat_bind tg initial model hinv (flat_tick tg initial model Inv Φ _) fun _ => ?_
  refine flat_bind tg initial model hinv (flat_sequenceDep tg initial model hinv _ fun lay =>
    flat_layerCostSearch tg initial model parameter data hinv hsearch _ lay) fun found => ?_
  rcases found with _ | found
  · exact flat_pure tg initial model Inv Φ _
  · refine flat_bind tg initial model hinv (flat_sequenceFin tg initial model hinv _ fun _ =>
      flat_sequenceFin tg initial model hinv _ fun _ => flat_reveal tg initial model _ (hreveal _)) fun _ => ?_
    refine flat_bind tg initial model hinv (flat_sequenceFin tg initial model hinv _ fun _ =>
      flat_treeCostSource tg initial model data hinv hreveal _ _ _) fun _ => ?_
    exact flat_pure tg initial model Inv Φ _

include hinv hdigest hreveal hsearch in
theorem flat_finishCostSource (message : Message) (randomness : Randomness) :
    Flat tg initial model Inv Φ (finishCostSource parameter data message randomness) := by
  rw [finishCostSource_eq]
  exact flat_bind tg initial model hinv
    (flat_sequenceFin tg initial model hinv _ fun call => flat_ordinary tg initial model _
      (hdigest _ (msgInput_digestInput parameter data.root message randomness call)))
    fun _ => flat_finishRest tg initial model parameter data hinv hreveal hsearch _ _ _

include hinv hdigest hreveal hsearch in
theorem flat_signCostSourceLoop (message : Message) : ∀ (attempts : ℕ) (randomness : Randomness),
    Flat tg initial model Inv Φ (signCostSourceLoop parameter data message attempts randomness)
  | 0, _ => flat_pure tg initial model Inv Φ _
  | attempts + 1, randomness => by
      rw [signCostSourceLoop_succ]
      refine flat_bind tg initial model hinv (flat_ordinary tg initial model _
        (hdigest _ (msgInput_digestInput parameter data.root message randomness firstCall))) fun first => ?_
      split_ifs
      · exact flat_finishCostSource tg initial model parameter data hinv hdigest hreveal hsearch _ _
      · exact flat_signCostSourceLoop message attempts _

include hinv hdigest hreveal hsearch in
/-- A signing call at a fixed level: it does not raise in expectation a potential that neither the
message-digest queries, nor the reveals, nor the encoding searches raise, whether it ends or is aborted. -/
theorem flat_signCostSource (message : Message) :
    Flat tg initial model Inv Φ (signCostSource parameter data message) := by
  unfold signCostSource
  exact flat_bind tg initial model hinv (flat_liftProb tg initial model hinv _) fun start =>
    flat_signCostSourceLoop tg initial model parameter data hinv hdigest hreveal hsearch message _ start

end Signer

section Sample

open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
  (tg : Targeting HashInput HashOutput Coordinate)

include hprepared in
/-- An encoding search of the signer replays a prepared search: in a state that keeps the prepared cache it
leaves the state unchanged, whether it ends or is aborted. -/
theorem layerSearch_state (index : Index) (lay : Layer) (budget : ℕ) (s : State)
    (hprep : Prepared prepared.2 s)
    (out : Run HashInput Coordinate (Option (Counter × Encoding)) × State)
    (hout : out ∈ support (interp tg prepared.2 (sampleModel keyOutput highs remaining)
      (liftM (layerSearch (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) index lay) :
        OracleComp CostSpec (Option (Counter × Encoding))) budget s)) : out.2 = s := by
  set model := sampleModel keyOutput highs remaining
  obtain ⟨c0, r, hr, -, hr2⟩ := preparation_parts keyOutput fixed highs remaining prepared hprepared
    (keyAt index lay)
  have hout' : out ∈ support (interp tg prepared.2 model
      (liftM (ReferenceChoice.search (truncateHash keyOutput) lay (treeIndexAt index lay)
        (leafIndexAt index lay) (keyMessages (sampleData keyOutput fixed highs remaining) (keyAt index lay))
        encodingAttemptLimit 0) : OracleComp CostSpec _) budget s) := hout
  have hrow := noQ_search (bad := fun x => ¬model.Plain x)
    (truncateHash keyOutput) lay (treeIndexAt index lay) (leafIndexAt index lay)
    (keyMessages (sampleData keyOutput fixed highs remaining) (keyAt index lay))
    (fun counter h => h (plain_encoding keyOutput highs _ _ _ _ _)) encodingAttemptLimit 0
  exact interp_liftHash_replay_unchanged (D := HashInput) (R := HashOutput) tg prepared.2 model
    (ReferenceChoice.search (truncateHash keyOutput) lay (treeIndexAt index lay) (leafIndexAt index lay)
      (keyMessages (sampleData keyOutput fixed highs remaining) (keyAt index lay)) encodingAttemptLimit 0 :
        OracleComp HashSpec (Option (Counter × Encoding)))
    hrow c0 r hr budget s (fun x v hx => hprep x v (hr2 x v hx)) out hout'

end Sample

end leanSphincs.Security.ForsPotential

end
