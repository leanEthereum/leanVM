module

public import LeanSphincs.Proof.CoverPotential.Presample
public import LeanSphincs.Proof.Own.Pay

@[expose] public section

/-! Payments and presampling. A value of the state is invariant (`PresampleInv`) if its mean is unchanged when
the answer to an untargeted input is fixed in advance. The payment functionals of a game are invariant
(`payInv_payAdv`), so the query of one call of a new pair can be treated as a query of all its calls
(`presampleInv_new`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- A value of the state whose mean is unchanged when the answer to an untargeted input is fixed in advance. -/
def PresampleInv (F : DebtState D R ι → ℝ≥0∞) : Prop :=
  ∀ x, tg.kind x = .none → ∀ state, ∑' s, Pr{let y ← presample x state}[y = s] * F s = F state

omit [Fintype ι] in
theorem presampleInv_const (c : ℝ≥0∞) : PresampleInv tg (fun _ => c) := fun x _ state => by
  rw [ENNReal.tsum_mul_right, presample_mass, one_mul]

omit [Fintype ι] in
theorem presampleInv_add {F G : DebtState D R ι → ℝ≥0∞} (hF : PresampleInv tg F) (hG : PresampleInv tg G) :
    PresampleInv tg (fun s => F s + G s) := fun x hk state => by
  simp only [mul_add]
  rw [tsum_add, hF x hk, hG x hk]

omit [Fintype ι] in
/-- A mixture of invariant values. -/
theorem presampleInv_tsum {β : Type} (c : β → ℝ≥0∞) (F : β → DebtState D R ι → ℝ≥0∞)
    (hF : ∀ b, PresampleInv tg (F b)) : PresampleInv tg (fun s => ∑' b, c b * F b s) := fun x hk state => by
  calc ∑' s, Pr{let y ← presample x state}[y = s] * ∑' b, c b * F b s
      = ∑' s, ∑' b, c b * (Pr{let y ← presample x state}[y = s] * F b s) := by
        refine tsum_congr fun s => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => by ring
    _ = ∑' b, ∑' s, c b * (Pr{let y ← presample x state}[y = s] * F b s) := tsum_comm
    _ = _ := tsum_congr fun b => by rw [ENNReal.tsum_mul_left, hF b x hk]

omit [Fintype ι] in
/-- The mean of an invariant value after a step that commutes with the presampling. -/
theorem presampleInv_step {T : Type} (step : DebtState D R ι → ProbComp (T × DebtState D R ι))
    (hstep : ∀ x, tg.kind x = .none → ∀ state, (presample x state >>= fun s => step s) =ᵈ
      (step state >>= fun r => (fun s => (r.1, s)) <$> presample x r.2))
    (F : T → DebtState D R ι → ℝ≥0∞) (hF : ∀ t, PresampleInv tg (F t)) :
    PresampleInv tg (fun s => ∑' r, Pr{let y ← step s}[y = r] * F r.1 r.2) := fun x hk state => by
  rw [← OracleComp.tsum_prEvent_bind_mul]
  calc ∑' r, Pr{let y ← (presample x state >>= fun s => step s)}[y = r] * F r.1 r.2
      = ∑' r, Pr{let y ← (step state >>= fun r => (fun s => (r.1, s)) <$> presample x r.2)}[y = r] *
          F r.1 r.2 := tsum_congr fun r => congrArg (· * _) ((hstep x hk state).prEvent_eq _)
    _ = _ := by
        rw [OracleComp.tsum_prEvent_bind_mul]
        refine tsum_congr fun r => ?_
        rw [OracleComp.tsum_prEvent_map_mul]
        exact congrArg _ (hF r.1 x hk r.2)

omit [Fintype ι] in
theorem presampleInv_costStep (input : (SourceCostSpec D R ι).Domain)
    (F : (SourceCostSpec D R ι).Range input → DebtState D R ι → ℝ≥0∞) (hF : ∀ t, PresampleInv tg (F t)) :
    PresampleInv tg (fun s => ∑' r, Pr{let y ← costStep model input s}[y = r] * F r.1 r.2) :=
  presampleInv_step tg (fun s => costStep model input s) (fun x _ state => by
    have h := presample_costStep model x input state pure
    simp only [bind_pure] at h
    refine h.trans ?_
    simp only [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl) F hF

omit [Fintype ι] in
/-- The mean of an invariant value after an ordinary query. -/
theorem presampleInv_ordinaryStep (bytes : D) (F : R → DebtState D R ι → ℝ≥0∞) (hF : ∀ t, PresampleInv tg (F t)) :
    PresampleInv tg (fun s => ∑' r, Pr{let y ← ordinaryStep model bytes s.known s}[y = r] * F r.1 r.2) := by
  have h := presampleInv_costStep tg model (.inl (.inr (.inl bytes))) F hF
  simp only [costStep_ordinary] at h
  exact h

omit [Fintype ι] in
/-- The mean of an invariant value of the result and the last state of an interpreted run. -/
theorem presampleInv_interp {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ)
    (F : Run D ι α → DebtState D R ι → ℝ≥0∞) (hF : ∀ run, PresampleInv tg (F run)) :
    PresampleInv tg (fun s => ∑' out, Pr{let y ← interp tg initial model computation budget s}[y = out] *
      F out.1 out.2) :=
  presampleInv_step tg (fun s => interp tg initial model computation budget s)
    (fun x hk state => presample_interp tg initial model x hk computation budget state) F hF

/-! ### A family of fresh inputs -/

variable [Fintype R]

omit [Fintype ι] in
theorem presampleInv_fresh {F : DebtState D R ι → ℝ≥0∞} (hF : PresampleInv tg F) (x : D)
    (hk : tg.kind x = .none) (state : DebtState D R ι) (hx : state.cache x = none) :
    F state = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, F (state.store x v) := by
  rw [← hF x hk state, presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

omit [Fintype ι] in
theorem presampleInv_storeAll {F : DebtState D R ι → ℝ≥0∞} (hF : PresampleInv tg F) :
    ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      ∀ state : DebtState D R ι, (∀ i, state.cache (x i) = none) →
        F state = ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R, F (storeAll x u state)
  | 0, x, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      rw [presampleInv_fresh tg hF (x 0) (hk 0) state (hfresh 0)]
      have hrest : ∀ v, F (state.store (x 0) v) =
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
            F (storeAll (Fin.tail x) w (state.store (x 0) v)) := fun v =>
        presampleInv_storeAll hF (Fin.tail x) hxt (fun i => hk i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, F (state.store (x 0) v)
          = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
              F (storeAll (Fin.tail x) w (state.store (x 0) v))) :=
            congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
        _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
              F (storeAll x (Fin.cons v w) state) := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            congr 1
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl

omit [Fintype ι] in
/-- A query of one input `c` of a fresh family: the mean of an invariant value after the uniform answer at `c`
is its mean after uniform answers at the whole family. -/
theorem presampleInv_new {n : ℕ} (x : Fin n → D) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (F : R → DebtState D R ι → ℝ≥0∞)
    (hF : ∀ v, PresampleInv tg (F v)) (state : DebtState D R ι) (hfresh : ∀ i, state.cache (x i) = none) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] * F v (state.store (x c) v) =
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R, F (u c) (storeAll x u state) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → D := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, F v (state.store (x c) v) =
      ((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R, F v (storeAll x' (Fin.cons v w) state) := by
    intro v
    rw [← hx'0]
    exact presampleInv_storeAll tg (hF v) (Fin.tail x') hxt (fun i => hk _) _
      fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, F v (state.store (x c) v)
      = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
          F v (storeAll x' (Fin.cons v w) state)) :=
        congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
    _ = ((Fintype.card R : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → R, F (u' 0) (storeAll x' u' state) := by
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
        have h0 : (σ.arrowCongr (Equiv.refl R)) u' c = u' 0 := by
          simp [Equiv.arrowCongr_apply, hσ]
        show F (u' 0) (storeAll x' u' state) =
          F ((σ.arrowCongr (Equiv.refl R)) u' c) (storeAll x ((σ.arrowCongr (Equiv.refl R)) u') state)
        rw [h0, ← storeAll_perm x hx _ σ state, hu]

end leanSphincs.Security.HiddenDebt

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- Payments whose mean is unchanged when the answer to an untargeted input is fixed in advance. -/
def PayInv (E : PayFn) : Prop := ∀ budget, PresampleInv tg (E budget)

/-- A payment rate whose mean is unchanged when the answer to an untargeted input is fixed in advance. -/
def RateInv (w : PayRate) : Prop := ∀ z x, PresampleInv tg (fun s => w z s x)

theorem payInv_zero : PayInv tg (fun _ _ => 0) := fun _ => presampleInv_const tg 0

theorem payInv_payDraw (draw : ℕ) (E : Fin (draw + 1) → PayFn) (hE : ∀ v, PayInv tg (E v)) :
    PayInv tg (payDraw draw E) := fun budget =>
  presampleInv_tsum tg _ (fun v s => E v budget s) fun v => hE v budget

theorem payInv_payQuery (pay : State → ℝ≥0∞) (hpay : PresampleInv tg pay) (x : HashInput)
    (E : HashOutput → PayFn) (hE : ∀ v, PayInv tg (E v)) : PayInv tg (payQuery model pay x E) := by
  intro budget
  unfold payQuery
  by_cases hb : 1 ≤ budget
  · simp only [ite_eq_left hb]
    exact presampleInv_add tg hpay
      (presampleInv_ordinaryStep tg model x (fun v s => E v (budget - 1) s) fun v => hE v (budget - 1))
  · simp only [ite_eq_right hb]
    exact presampleInv_const tg 0

theorem payInv_paySign (parameter : PublicParameter) (data : PublicData) (m : Message)
    (E : Option Signature → PayFn) (hE : ∀ r, PayInv tg (E r)) :
    PayInv tg (paySign tg initial model parameter data m E) := by
  intro budget
  unfold paySign
  refine presampleInv_interp tg initial model (signCostSource parameter data m) budget
    (fun run s => run.1.elim 0 fun r => E r (budget - traceCost run.2.2.1) s) fun run => ?_
  cases run.1 with
  | none => exact presampleInv_const tg 0
  | some r => exact hE r _

theorem payInv_payHash (w : PayRate) (hw : RateInv tg w) {α : Type} (computation : OracleComp HashSpec α)
    (E : α → ℕ → PayFn) (hE : ∀ a y, PayInv tg (E a y)) : ∀ y, PayInv tg (payHash model w computation E y) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro y
      rw [payHash_pure]
      exact hE value y
  | query_bind x next ih =>
      intro y
      rw [payHash_query_bind]
      exact payInv_payQuery tg model _ (hw (y - 1) x) x _ fun v => ih v (y - 1)

/-- The payments of the game of an adversary are unchanged by the presampling. -/
theorem payInv_payAdv (w : PayRate) (hw : RateInv tg w) (parameter : PublicParameter) (data : PublicData)
    {α : Type} (finish : α → OracleComp HashSpec Bool) (M : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ y, PayInv tg (payAdv tg initial model w parameter data finish M y) := by
  induction M using OracleComp.inductionOn with
  | pure value =>
      intro y
      rw [payAdv_pure]
      exact payInv_payHash tg model w hw (finish value) _ (fun _ _ => payInv_zero tg) y
  | query_bind input next ih =>
      intro y
      rcases input with (draw | x) | m
      · rw [payAdv_draw]
        exact payInv_payDraw tg draw _ fun v => ih v y
      · rw [payAdv_hash]
        exact payInv_payQuery tg model _ (hw (y - 1) x) x _ fun v => ih v (y - 1)
      · rw [payAdv_sign]
        exact payInv_paySign tg initial model parameter data m _ fun r => ih r y

/-- The query of one call of a pair whose calls are all fresh and untargeted: the mean of invariant payments
after the answer at this call is their mean after answers at all the calls. -/
theorem payInv_newPair {parameter : PublicParameter} {data : PublicData}
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none) (E : HashOutput → PayFn)
    (hE : ∀ v, PayInv tg (E v)) (budget : ℕ) (s : State) (p : Pair) (c : DigestCall)
    (hfresh : ∀ call, s.cache (pblk parameter data p call) = none) :
    pairE (fun u => E (u c) budget (withPair parameter data s p u)) =
      ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        E v budget (s.store (pblk parameter data p c) v) := by
  have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
      (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  unfold pairE
  rw [tsum_uniform_eq, hcard]
  exact (presampleInv_new tg (pblk parameter data p) (pblk_call_injective parameter data p) (hkind p) c
    (fun v s => E v budget s) (fun v => hE v budget) s hfresh).symm

end leanSphincs.Security.ForsPotential
