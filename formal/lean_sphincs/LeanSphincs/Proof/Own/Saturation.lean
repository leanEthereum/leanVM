module

public import LeanSphincs.Proof.Own.PayInv
public import LeanSphincs.Proof.Own.SignFlat
public import LeanSphincs.Proof.LargeBudget.SurvivalWeight

@[expose] public section

/-! Weighted saturation at the adversary's own count. The saturation potential is read at a level: the
number of paid hash queries still allowed (the adversary's own and those of the final verification). A paid
digest query pays the baseline times the current survival weight; the interpreter budget is arbitrary. A
signing call keeps the level: the signer makes no probe and keeps the mean survival weight (`Calm`). Its
digest reads are untargeted and unparsed, its reveals expose coordinates, and its encoding searches replay
the prepared ones, so they read the cache only (`layerCostSearch_keeps`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### Computations that keep the state, and calm computations -/

section Calm

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- From a state that holds the prepared cache, the computation leaves the state unchanged. -/
def Keeps {α : Type} (computation : OracleComp CostSpec α) : Prop :=
  ∀ budget (s : State), Prepared initial s →
    ∀ out ∈ support (interp tg initial model computation budget s), out.2 = s

theorem keeps_pure {α : Type} (value : α) : Keeps tg initial model (pure value : OracleComp CostSpec α) := by
  intro budget s _ out hout
  rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
  rw [hout]

theorem keeps_bind {α β : Type} {first : OracleComp CostSpec α} {next : α → OracleComp CostSpec β}
    (hfirst : Keeps tg initial model first) (hnext : ∀ value, Keeps tg initial model (next value)) :
    Keeps tg initial model (first >>= next) := by
  intro budget s hs out hout
  obtain ⟨o1, ho1, h⟩ := interp_bind_mem tg initial model first next budget s out hout
  have h1 := hfirst budget s hs o1 ho1
  rcases h with ⟨_, _, _, h2⟩ | ⟨v, _, o2, ho2, _, _, h2⟩
  · rw [h2, h1]
  · rw [h2, hnext v _ o1.2 (by rw [h1]; exact hs) o2 ho2, h1]

theorem keeps_tick (amount : ℕ) :
    Keeps tg initial model (HiddenCost.tick (D := HashInput) (R := HashOutput) (ι := Coordinate) amount) := by
  intro budget s _ out hout
  unfold HiddenCost.tick at hout
  rw [← bind_pure (liftM (CostSpec.query (.inr amount))), interp_query_bind] at hout
  split_ifs at hout with hcost
  · change out ∈ support ((pure ((), s) : ProbComp _) >>= _) at hout
    rw [pure_bind, support_map] at hout
    obtain ⟨o, ho, rfl⟩ := hout
    rw [interp_pure, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
  · rw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]

/-- The computation makes no probe and does not lower the mean survival weight: the saturation invariant
holds after it with the same number of probes. -/
def Calm {α : Type} (computation : OracleComp CostSpec α) : Prop :=
  ∀ budget (s : State) (probes : ℕ), HiddenDebt.Inv tg initial s probes →
    (∀ out ∈ support (interp tg initial model computation budget s), HiddenDebt.Inv tg initial out.2 probes) ∧
    weight tg initial s ≤
      ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * weight tg initial out.2

theorem calm_pure {α : Type} (value : α) : Calm tg initial model (pure value : OracleComp CostSpec α) := by
  intro budget s probes hinv
  rw [interp_pure]
  refine ⟨fun out hout => ?_, ?_⟩
  · rw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    exact hinv
  · rw [OracleComp.tsum_prEvent_pure_mul]

theorem calm_of_keeps {α : Type} {computation : OracleComp CostSpec α}
    (h : Keeps tg initial model computation) : Calm tg initial model computation := by
  intro budget s probes hinv
  refine ⟨fun out hout => ?_, le_of_eq ?_⟩
  · rw [h budget s hinv.prepared out hout]
    exact hinv
  · calc weight tg initial s
        = ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * weight tg initial s := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]
      _ = _ := by
          refine tsum_congr fun out => ?_
          by_cases hout : out ∈ support (interp tg initial model computation budget s)
          · rw [h budget s hinv.prepared out hout]
          · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]

theorem calm_bind {α β : Type} {first : OracleComp CostSpec α} {next : α → OracleComp CostSpec β}
    (hfirst : Calm tg initial model first) (hnext : ∀ value, Calm tg initial model (next value)) :
    Calm tg initial model (first >>= next) := by
  intro budget s probes hinv
  obtain ⟨hs, hw⟩ := hfirst budget s probes hinv
  constructor
  · intro out hout
    obtain ⟨o1, ho1, h⟩ := interp_bind_mem tg initial model first next budget s out hout
    rcases h with ⟨_, _, _, h2⟩ | ⟨v, _, o2, ho2, _, _, h2⟩
    · rw [h2]
      exact hs o1 ho1
    · rw [h2]
      exact (hnext v _ o1.2 probes (hs o1 ho1)).1 o2 ho2
  · rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
    refine le_trans hw (tsum_le_tsum fun o1 => ?_)
    by_cases ho1 : o1 ∈ support (interp tg initial model first budget s)
    · refine mul_le_mul_right ?_ _
      cases hres : o1.1.1 with
      | none => rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
      | some v =>
          rw [interpThen_some tg initial model next budget o1 v hres, OracleComp.tsum_prEvent_map_mul]
          exact (hnext v _ o1.2 probes (hs o1 ho1)).2
    · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]

/-- One query whose step keeps the invariant and the mean survival weight, then calm computations. -/
theorem calm_query_bind {α : Type} (input : CostSpec.Domain) (next : CostSpec.Range input → OracleComp CostSpec α)
    (hstep : ∀ (s : State) (probes : ℕ), HiddenDebt.Inv tg initial s probes →
      (∀ r ∈ support (costStep model input s), HiddenDebt.Inv tg initial r.2 probes) ∧
      weight tg initial s ≤ meanWeight tg initial (costStep model input s))
    (hnext : ∀ value, Calm tg initial model (next value)) :
    Calm tg initial model (liftM (CostSpec.query input) >>= next) := by
  intro budget s probes hinv
  obtain ⟨hs, hw⟩ := hstep s probes hinv
  rw [interp_query_bind]
  split_ifs with hcost
  · constructor
    · intro out hout
      rw [support_bind] at hout
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
      obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
      exact (hnext result.1 _ result.2 probes (hs result hresult)).1 inner hinner
    · rw [OracleComp.tsum_prEvent_bind_mul]
      simp only [OracleComp.tsum_prEvent_map_mul]
      refine le_trans hw (tsum_le_tsum fun r => ?_)
      by_cases hr : r ∈ support (costStep model input s)
      · exact mul_le_mul_right ((hnext r.1 _ r.2 probes (hs r hr)).2) _
      · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
  · refine ⟨fun out hout => ?_, ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hinv
    · rw [OracleComp.tsum_prEvent_pure_mul]

theorem calm_tick (amount : ℕ) :
    Calm tg initial model (HiddenCost.tick (D := HashInput) (R := HashOutput) (ι := Coordinate) amount) := by
  unfold HiddenCost.tick
  rw [← bind_pure (liftM (CostSpec.query (.inr amount)))]
  refine calm_query_bind tg initial model _ _ (fun s probes hinv => ⟨fun r hr => ?_, le_of_eq ?_⟩)
    fun _ => calm_pure tg initial model _
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
    exact hinv
  · change _ = meanWeight tg initial (pure ((), s) : ProbComp _)
    rw [meanWeight, OracleComp.tsum_prEvent_pure_mul]

theorem calm_reveal (coordinate : Coordinate) :
    Calm tg initial model (HiddenCost.reveal (D := HashInput) (R := HashOutput) coordinate) := by
  unfold HiddenCost.reveal
  rw [← bind_pure (liftM (CostSpec.query (.inl (.inr (.inr coordinate)))))]
  refine calm_query_bind tg initial model _ _ (fun s probes hinv => ⟨fun r hr => ?_, le_of_eq ?_⟩)
    fun _ => calm_pure tg initial model _
  · rw [costStep_inl, lazyStep_reveal] at hr
    rw [sampleCoordinate_expose coordinate s r hr]
    exact hinv.expose tg initial _ _
  · rw [costStep_inl, lazyStep_reveal, meanWeight_sample tg initial coordinate s (hinv.finite _)]

/-- An untargeted, unparsed read: fresh or cached, it adds no debt and keeps the mean survival weight. -/
theorem calm_read (x : HashInput) (hp : model.Plain x) (hk : tg.kind x = .none) :
    Calm tg initial model (liftM (CostSpec.query (.inl (.inr (.inl x)))) : OracleComp CostSpec HashOutput) := by
  rw [← bind_pure (liftM (CostSpec.query (.inl (.inr (.inl x)))))]
  refine calm_query_bind tg initial model _ _ (fun s probes hinv => ⟨fun r hr => ?_, le_of_eq ?_⟩)
    fun _ => calm_pure tg initial model _
  · rw [costStep_inl, lazyStep_plain model x s hp] at hr
    exact inv_readOutside_none tg initial x s probes hinv hk r hr
  · rw [costStep_inl, lazyStep_plain model x s hp, meanWeight_readOutside_none tg initial x s hk hinv.prepared]

theorem calm_liftProb {α : Type} (sample : ProbComp α) :
    Calm tg initial model (liftM sample : OracleComp CostSpec α) := by
  induction sample using OracleComp.inductionOn with
  | pure value => exact calm_pure tg initial model value
  | query_bind query rest ih =>
      rw [liftM_bind]
      refine calm_query_bind tg initial model (.inl (.inl query)) _
        (fun s probes hinv => ⟨fun r hr => ?_, le_of_eq ?_⟩) ih
      · rw [costStep_inl, lazyStep_draw, support_map] at hr
        obtain ⟨value, _, rfl⟩ := hr
        exact hinv
      · rw [costStep_inl, lazyStep_draw, meanWeight, OracleComp.tsum_prEvent_map_mul]
        dsimp only
        rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]

theorem calm_sequenceFin {α : Type} : ∀ {n : ℕ} (computation : Fin n → OracleComp CostSpec α),
    (∀ i, Calm tg initial model (computation i)) → Calm tg initial model (Concrete.sequenceFin computation)
  | 0, _, _ => calm_pure tg initial model _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact calm_bind tg initial model (h 0) fun _ =>
        calm_bind tg initial model (calm_sequenceFin (fun i : Fin n => computation i.succ) fun i => h i.succ)
          fun _ => calm_pure tg initial model _

theorem calm_sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))},
    (∀ i, Calm tg initial model (computation i)) → Calm tg initial model (sequenceDep computation)
  | 0, _, _, _ => calm_pure tg initial model _
  | _ + 1, α, computation, h => by
      unfold sequenceDep
      refine calm_bind tg initial model (h 0) fun head => ?_
      rcases head with _ | head
      · exact calm_pure tg initial model _
      · refine calm_bind tg initial model (calm_sequenceDep (α := fun i => α i.succ) fun i => h i.succ)
          fun tail => ?_
        rcases tail with _ | tail <;> exact calm_pure tg initial model _

theorem calm_treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    Calm tg initial model (treeCostSource data index κ leaf) := by
  unfold treeCostSource
  exact calm_bind tg initial model (calm_sequenceFin tg initial model _ fun _ => calm_reveal tg initial model _)
    fun _ => calm_pure tg initial model _

variable (parameter : PublicParameter) (data : PublicData)

theorem calm_finishRest
    (hsearch : ∀ index lay, Keeps tg initial model (layerCostSearch parameter data index lay))
    (message : Message) (randomness : Randomness) (digest : MessageDigest) :
    Calm tg initial model (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine calm_bind tg initial model (calm_tick tg initial model _) fun _ => ?_
  refine calm_bind tg initial model
    (calm_sequenceDep tg initial model fun lay => calm_of_keeps tg initial model (hsearch _ lay)) fun found => ?_
  rcases found with _ | found
  · exact calm_pure tg initial model _
  · refine calm_bind tg initial model (calm_sequenceFin tg initial model _ fun _ =>
      calm_sequenceFin tg initial model _ fun _ => calm_reveal tg initial model _) fun _ => ?_
    refine calm_bind tg initial model
      (calm_sequenceFin tg initial model _ fun _ => calm_treeCostSource tg initial model _ _ _ _) fun _ => ?_
    exact calm_pure tg initial model _

/-- A signing call is calm: it makes no probe and keeps the mean survival weight. -/
theorem calm_signCostSource (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hsearch : ∀ index lay, Keeps tg initial model (layerCostSearch parameter data index lay))
    (message : Message) : Calm tg initial model (signCostSource parameter data message) := by
  have hloop : ∀ attempts randomness,
      Calm tg initial model (signCostSourceLoop parameter data message attempts randomness) := by
    intro attempts
    induction attempts with
    | zero => exact fun _ => calm_pure tg initial model _
    | succ attempts ih =>
        intro randomness
        rw [signCostSourceLoop_succ]
        refine calm_bind tg initial model
          (calm_read tg initial model _ (hparse (message, randomness) firstCall)
            (hkind (message, randomness) firstCall)) fun first => ?_
        split_ifs
        · rw [finishCostSource_eq]
          exact calm_bind tg initial model
            (calm_sequenceFin tg initial model _ fun call =>
              calm_read tg initial model _ (hparse (message, randomness) call) (hkind (message, randomness) call))
            fun _ => calm_finishRest tg initial model parameter data hsearch _ _ _
        · exact ih _
  unfold signCostSource
  exact calm_bind tg initial model (calm_liftProb tg initial model _) fun start => hloop _ start

end Calm

/-! ### The saturation potential at a level -/

section SatOwn

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The weighted rate: a paid digest query pays the current survival weight. -/
noncomputable def weightRate : PayRate := fun _ s x => if tg.digest x then weight tg initial s else 0

/-- Fixing in advance the answer to an untargeted input keeps the survival weight. -/
theorem presampleInv_weight : PresampleInv tg (weight tg initial) := by
  intro x hk state
  cases hc : state.cache x with
  | some v => rw [presample_cached x state v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [presample_fresh x state hc, OracleComp.tsum_prEvent_map_mul]
      simp only [weight_store_untargetedW tg initial state x _ hk]
      rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]

/-- Fixing in advance the answer to an untargeted input keeps the weighted rate. -/
theorem rateInv_weightRate : RateInv tg (weightRate tg initial) := by
  intro z x
  unfold weightRate
  by_cases hd : tg.digest x
  · simp only [ite_eq_left hd]
    exact presampleInv_weight tg initial
  · simp only [ite_eq_right hd]
    exact presampleInv_const tg 0

variable (total : ℕ) (payment : ℝ≥0∞)

/-- At the level `y`, the saturation potential and the payments `E` of the run of `prog`, at the rate
`payment`, never exceed the expected final survival weight, for every interpreter budget. -/
def SatOwn {α : Type} (prog : OracleComp CostSpec α) (y : ℕ) (E : PayFn) : Prop :=
  ∀ (Q : ℕ) (s : State) (probes : ℕ), HiddenDebt.Inv tg initial s probes → probes + y ≤ total →
    HiddenDebt.budget probes y * weight tg initial s + payment * E Q s ≤
      ∑' out, Pr{let x ← interp tg initial model prog Q s}[x = out] * weight tg initial out.2

theorem budget_le_one_of (htotal : (total : ℝ) + 1 < spaceReal) {probes y : ℕ} (hsum : probes + y ≤ total) :
    HiddenDebt.budget probes y ≤ 1 := by
  refine budget_le_one probes y ?_
  have h : ((probes + y : ℕ) : ℝ) ≤ total := by exact_mod_cast hsum
  push_cast at h
  linarith

theorem satOwn_pure (htotal : (total : ℝ) + 1 < spaceReal) {α : Type} (value : α) (y : ℕ) :
    SatOwn tg initial model total payment (pure value : OracleComp CostSpec α) y (fun _ _ => 0) := by
  intro Q s probes _ hsum
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul, mul_zero, add_zero]
  exact mul_le_of_le_one_left' (budget_le_one_of total htotal hsum)

theorem satOwn_draw {α : Type} (draw : ℕ) (next : Fin (draw + 1) → OracleComp CostSpec α) (y : ℕ)
    (E : Fin (draw + 1) → PayFn) (h : ∀ v, SatOwn tg initial model total payment (next v) y (E v)) :
    SatOwn tg initial model total payment (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y
      (payDraw draw E) := by
  intro Q s probes hinv hsum
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc HiddenDebt.budget probes y * weight tg initial s + payment * payDraw draw E Q s
      = ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
          (HiddenDebt.budget probes y * weight tg initial s + payment * E v Q s) := by
        unfold payDraw
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]
        congr 1
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun v => by ring
    _ ≤ _ := tsum_le_tsum fun v => mul_le_mul_right (h v Q s probes hinv hsum) _

/-- A calm computation, then the rest at the same level: the first part pays nothing. -/
theorem satOwn_calm_bind (htotal : (total : ℝ) + 1 < spaceReal) {α β : Type} {first : OracleComp CostSpec α}
    (hcalm : Calm tg initial model first) (next : α → OracleComp CostSpec β) (y : ℕ) (E : α → PayFn)
    (h : ∀ r, SatOwn tg initial model total payment (next r) y (E r)) :
    SatOwn tg initial model total payment (first >>= next) y (fun Q s =>
      ∑' o, Pr{let x ← interp tg initial model first Q s}[x = o] *
        o.1.1.elim 0 fun r => E r (Q - traceCost o.1.2.2.1) o.2) := by
  intro Q s probes hinv hsum
  obtain ⟨hs, hw⟩ := hcalm Q s probes hinv
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc HiddenDebt.budget probes y * weight tg initial s +
        payment * ∑' o, Pr{let x ← interp tg initial model first Q s}[x = o] *
          o.1.1.elim 0 (fun r => E r (Q - traceCost o.1.2.2.1) o.2)
      ≤ HiddenDebt.budget probes y *
          (∑' o, Pr{let x ← interp tg initial model first Q s}[x = o] * weight tg initial o.2) +
        payment * ∑' o, Pr{let x ← interp tg initial model first Q s}[x = o] *
          o.1.1.elim 0 (fun r => E r (Q - traceCost o.1.2.2.1) o.2) :=
        add_le_add (mul_le_mul_right hw _) le_rfl
    _ = ∑' o, Pr{let x ← interp tg initial model first Q s}[x = o] *
          (HiddenDebt.budget probes y * weight tg initial o.2 +
            payment * o.1.1.elim 0 (fun r => E r (Q - traceCost o.1.2.2.1) o.2)) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        exact tsum_congr fun o => by ring
    _ ≤ _ := by
        refine tsum_le_tsum fun o => ?_
        by_cases ho : o ∈ support (interp tg initial model first Q s)
        · refine mul_le_mul_right ?_ _
          cases hres : o.1.1 with
          | none =>
              rw [interpThen_none tg initial model next Q o hres, OracleComp.tsum_prEvent_pure_mul]
              simp only [Option.elim, mul_zero, add_zero]
              exact mul_le_of_le_one_left' (budget_le_one_of total htotal hsum)
          | some r =>
              rw [interpThen_some tg initial model next Q o r hres, OracleComp.tsum_prEvent_map_mul]
              exact h r _ o.2 probes (hs o ho) hsum
        · rw [prEvent_eq_zero_of_not_mem_support _ ho, zero_mul, zero_mul]

/-- A signing call at a fixed level: the signer pays nothing. -/
theorem satOwn_sign (htotal : (total : ℝ) + 1 < spaceReal) (parameter : PublicParameter) (data : PublicData)
    (m : Message) (hcalm : Calm tg initial model (signCostSource parameter data m)) {α : Type}
    (next : Option Signature → OracleComp CostSpec α) (y : ℕ) (E : Option Signature → PayFn)
    (h : ∀ r, SatOwn tg initial model total payment (next r) y (E r)) :
    SatOwn tg initial model total payment (signCostSource parameter data m >>= next) y
      (paySign tg initial model parameter data m E) :=
  satOwn_calm_bind tg initial model total payment htotal hcalm next y E h

variable (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
  (htotal : (total : ℝ) + 1 < spaceReal)
  (hpayment : ∀ probes remaining, probes + remaining + 1 ≤ total →
    payment ≤ HiddenDebt.budget probes remaining - HiddenDebt.budget probes (remaining + 1))
include hcompat htrunc htotal hpayment

/-- A paid query takes the level from `y + 1` to `y`: the one-step lemma of the saturation, at the level. -/
theorem satOwn_query {α : Type} (x : HashInput) (next : HashOutput → OracleComp CostSpec α) (y : ℕ)
    (E : HashOutput → PayFn) (h : ∀ v, SatOwn tg initial model total payment (next v) y (E v)) :
    SatOwn tg initial model total payment (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1)
      (payQuery model (fun s => weightRate tg initial y s x) x E) := by
  intro Q s probes hinv hsum
  by_cases hQ : 1 ≤ Q
  swap
  · rw [interp_ordinary, ite_eq_right hQ, OracleComp.tsum_prEvent_pure_mul]
    simp only [payQuery, ite_eq_right hQ, mul_zero, add_zero]
    exact mul_le_of_le_one_left' (budget_le_one_of total htotal hsum)
  obtain ⟨probes', hsum', hsupport, hstep⟩ := step_goodW tg initial model hcompat htrunc total htotal
    payment hpayment (.inl (.inr (.inl x))) s probes (y + 1) hinv (Nat.succ_le_succ (Nat.zero_le y)) hsum
  have hone : sourceCost (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl x))) = 1 := rfl
  rw [hone, Nat.add_sub_cancel] at hsum' hstep
  rw [costStep_ordinary] at hsupport hstep
  rw [interp_ordinary, ite_eq_left hQ, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  have hcomb := combine (ordinaryStep model x s.known s) (fun result => weight tg initial result.2)
    (fun result => E result.1 (Q - 1) result.2)
    (fun result => ∑' out, Pr{let z ← interp tg initial model (next result.1) (Q - 1) result.2}[z = out] *
      weight tg initial out.2) _ payment _ _ hstep
    fun result hresult => h result.1 (Q - 1) result.2 probes' (hsupport result hresult) hsum'
  refine le_trans (le_of_eq ?_) hcomb
  simp only [payQuery, ite_eq_left hQ, mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _,
    one_mul]
  rfl

/-- A lifted hash computation of at most `n` queries, all paid, from a level `y ≥ n`. -/
theorem satOwn_liftHash {α β : Type} (computation : OracleComp HashSpec α) (next : α → OracleComp CostSpec β)
    (E : α → ℕ → PayFn) (hnext : ∀ a y, SatOwn tg initial model total payment (next a) y (E a y)) :
    ∀ n y, HashBound computation n → n ≤ y →
      SatOwn tg initial model total payment ((liftM computation : OracleComp CostSpec α) >>= next) y
        (payHash model (weightRate tg initial) computation E y) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n y _ _
      simpa only [liftM_pure, pure_bind, payHash_pure] using hnext value y
  | query_bind x rest ih =>
      intro n y hn hy
      rw [hashBound_query_bind] at hn
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [payHash_query_bind, liftM_bind, bind_assoc]
      simp only [Nat.add_sub_cancel]
      exact satOwn_query tg initial model total payment hcompat htrunc htotal hpayment x _ y' _
        fun v => ih v (n - 1) y' (hn.2 v) (by omega)

variable (parameter : PublicParameter) (data : PublicData)

/-- Weighted saturation through the game of an adversary that itself makes at most `a` hash queries, from a
level `y ≥ a + vh` (`vh` bounds the queries of the verification): only the paid digest queries pay, the
baseline times the current survival weight; the interpreter budget is arbitrary. -/
theorem satOwn_advProg (vh : ℕ)
    (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) vh)
    (hcalm : ∀ m, Calm tg initial model (signCostSource parameter data m)) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      OwnBound M a → a + vh ≤ y →
      SatOwn tg initial model total payment (advProg parameter data M L) y
        (payAdv tg initial model (weightRate tg initial) parameter data
          (fun forgery : SignedMessage => Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
            forgery.message forgery.signature) M y) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ hy
      rw [advProg_pure, payAdv_pure]
      unfold finishGame
      exact satOwn_liftHash tg initial model total payment hcompat htrunc htotal hpayment _ _ _
        (fun verified y' => satOwn_pure tg initial model total payment htotal _ y') vh y (hverify forgery)
        (by omega)
  | query_bind input next ih =>
      intro L a y hown hy
      rcases input with (draw | bytes) | message
      · rw [advProg_draw, payAdv_draw]
        exact satOwn_draw tg initial model total payment draw _ y _
          fun v => ih v L a y ((ownBound_draw draw next a).1 hown v) hy
      · rw [advProg_hash, payAdv_hash]
        obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact satOwn_query tg initial model total payment hcompat htrunc htotal hpayment bytes _ y' _
          fun v => ih v L (a - 1) y' (hrest v) (by omega)
      · rw [advProg_sign, payAdv_sign]
        exact satOwn_sign tg initial model total payment htotal parameter data message (hcalm message) _ y _
          fun r => ih r _ a y ((ownBound_sign message next a).1 hown r) hy

/-- Weighted saturation from the start, in the form the routes use it: at the level `total ≥ a + vh`, for
every interpreter budget `Q`. -/
theorem saturationOwn_start (vh : ℕ)
    (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) vh)
    (hcalm : ∀ m, Calm tg initial model (signCostSource parameter data m))
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (a : ℕ) (hown : OwnBound M a)
    (ha : a + vh ≤ total) (Q : ℕ) (known : Knowledge Coordinate) :
    HiddenDebt.budget 0 total +
        payment * payAdv tg initial model (weightRate tg initial) parameter data
          (fun forgery : SignedMessage => Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
            forgery.message forgery.signature) M total Q (DebtState.start initial known) ≤
      ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q (DebtState.start initial known)}[x = out] *
        weight tg initial out.2 := by
  have h := satOwn_advProg tg initial model total payment hcompat htrunc htotal hpayment parameter data vh
    hverify hcalm M [] a total hown ha Q (DebtState.start initial known) 0 (inv_start tg initial known)
    (by omega)
  rwa [weight_start, mul_one] at h

end SatOwn

/-! ### The prepared searches are replayed -/

section Replay

open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The counter search of a layer leaves the state unchanged when its hash computation does. -/
theorem keeps_layerCostSearch (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput)
    (model : HiddenRows.Model HashInput HashOutput Address Coordinate) (parameter : PublicParameter)
    (data : PublicData)
    (hsearch : ∀ index lay, Keeps tg initial model
      (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))
    (index : Index) (lay : Layer) : Keeps tg initial model (layerCostSearch parameter data index lay) := by
  unfold layerCostSearch
  refine keeps_bind tg initial model (keeps_tick tg initial model _) fun _ => ?_
  refine keeps_bind tg initial model (hsearch index lay) fun found => ?_
  rcases found with _ | pair
  · exact keeps_pure tg initial model _
  · exact keeps_bind tg initial model (keeps_tick tg initial model _) fun _ => keeps_pure tg initial model _

/-- At a prepared sample, the counter search of a layer reads the cache only: its queries replay the
prepared search. -/
theorem layerCostSearch_keeps (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (index : Index) (lay : Layer) :
    Keeps tg prepared.2 (sampleModel keyOutput highs remaining)
      (layerCostSearch (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) index lay) :=
  keeps_layerCostSearch tg prepared.2 _ _ _
    (fun index lay => layerSearch_state keyOutput fixed highs remaining prepared hprepared tg index lay) index lay

end Replay

end leanSphincs.Security.ForsPotential
