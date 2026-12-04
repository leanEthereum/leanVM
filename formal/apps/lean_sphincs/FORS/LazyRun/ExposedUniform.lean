module

public import FORS.ScanSigner.Scan
public import FORS.LazyRun.HonestRead

-- FORS/ScanSigner/ScanReveals.lean
section

@[expose] public section

/-! **The scan signer for weights of the reveals of every run.** The walk bound of the scan
(`scan_boundW`) for a weight of the reveal list rather than of the result: aborted runs count too,
and the weight of a run of the final assembly is bounded by the weight of its pair whatever the
run does after the digest call. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.GraphView

variable [Params]

open FORS.Base
open Concrete Completeness Prefix HiddenGraph HiddenCost HiddenDebt ForsSigner FORS.LoopWalk

attribute [local instance] Classical.propDecidable

section LoopV

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- **One trial of the scan**, with any continuation, for a value of the reveals (`trial_boundF`). -/
theorem trial_boundV
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : List Coordinate → ℝ≥0∞)
    (hV0 : V [] = 0)
    (hVfin : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.2.1 ≤ pairWeight parameter data message reference gf gp ρ u)
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let x ← interp tg initial model cont b s'}[x = out] * V out.1.2.1 ≤ bound)
    (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[x = out] *
        V out.1.2.1 ≤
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
          V out.1.2.1 ≤
        pairWeight parameter data message reference gf gp ρ u := by
    intro s' u b hrel' hs' hl
    calc _ ≤ ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[x = out] *
          pairWeight parameter data message reference gf gp ρ u := by
          refine tsum_le_tsum fun out => ?_
          by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')
          · exact mul_le_mul_right (hVfin s' u b hrel' hs' hl out hout) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  exact trial_boundF tg initial model parameter data message hparse hkind reference ρ gf gp
    (fun _ R _ => V R) (fun _ => hV0) (fun _ _ _ _ _ _ => le_rfl) hfinish bound state hrel hinv hpair cont hih
    budget

/-- **The scan from a start, for any reveal weight of all runs.** The weight of the reveals of the
call, completed or not, is at most the walk value over the reference cache: a cached landed pair
pays its pool value, a fresh pair that lands pays the fresh average. The state may differ from the
reference by rejected blocks behind the start. -/
theorem loop_boundV
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : List Coordinate → ℝ≥0∞)
    (hV0 : V [] = 0)
    (hVfin : ∀ (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate)
      (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      Landed parameter (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.2.1 ≤ pairWeight parameter data message reference gf gp ρ u) :
    ∀ attempts, attempts ≤ 2 ^ 128 → ∀ budget state ρ, Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call) =
        reference.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget state}[x = out] *
          V out.1.2.1 ≤
        walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ hrel _ _
      change ∑' out, Pr{let x ← interp tg initial model (pure none) budget state}[x = out] * V out.1.2.1 ≤ _
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      change V [] ≤ _
      rw [hV0]
      exact bot_le
  | succ attempts ih =>
      intro hA budget state ρ hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
          (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) ρ)) b s'}[x = out] *
            V out.1.2.1 ≤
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
      refine le_trans (trial_boundV tg initial model parameter data message hparse hkind reference ρ gf gp V hV0
        (hVfin ρ) _ state hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget) ?_
      have h0 : state.cache (blk parameter data message ρ) = reference.cache (blk parameter data message ρ) :=
        hahead 0 (Nat.succ_pos attempts) firstCall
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

end LoopV

end FORS.Security.GraphView
end

end

-- FORS/LargeBudget/WeightedScan.lean
section

@[expose] public section

/-! The bounds of the scan signer `R = R0 + i δ`, weighted by the final survival weight. The
message-digest blocks are untargeted, so their reads keep the weight; everything after the digest
read of the final assembly lowers it in expectation. Each bound of `ScanSigner/Scan` therefore holds with
the integrand multiplied by the final weight and the walk value multiplied by the initial weight.
A trial reads the index block of a pair alone, so a fresh pair is drawn whole by presampling its
remaining digest calls: presampling keeps the weight exactly, because the blocks are untargeted
(`interp_presample_newW`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### Presampling a family of untargeted inputs, weighted -/

/-- Storing untargeted answers at a whole family keeps the weight. -/
theorem weight_storeAllW : ∀ {n : ℕ} (x : Fin n → D) (u : Fin n → R) (state : DebtState D R ι),
    (∀ i, tg.kind (x i) = .none) → weight tg initial (storeAll x u state) = weight tg initial state
  | 0, _, _, _, _ => rfl
  | _ + 1, x, u, state, hk => by
      rw [storeAll_succ, weight_storeAllW (Fin.tail x) (Fin.tail u) _ fun i => hk i.succ,
        weight_store_untargetedW tg initial state (x 0) (u 0) (hk 0)]

variable [Fintype R]

/-- Presampling one fresh untargeted input helps a weighted value whose run part is monotone under
fresh stores: the store itself leaves the weight alone. -/
theorem interp_presample_freshW (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ) (state : DebtState D R ι)
    (hx : state.cache x = none) (V : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hV : ∀ out (y : D) (v : R), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] *
        (weight tg initial out.2 * V out) ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
        (state.store x v))}[z = out] * (weight tg initial out.2 * V out) := by
  refine le_trans (interp_presample_le tg initial model x hk computation budget state
    (fun out => weight tg initial out.2 * V out) fun out s hs => ?_) ?_
  · cases hc : out.2.cache x with
    | some w =>
        rw [presample_cached x out.2 w hc, support_pure, Set.mem_singleton_iff] at hs
        rw [hs]
    | none =>
        rw [presample_fresh x out.2 hc, support_map] at hs
        obtain ⟨v, _, rfl⟩ := hs
        simp only
        rw [weight_store_untargetedW tg initial out.2 x v hk]
        exact mul_le_mul_right (hV out x v hc) _
  · rw [presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

/-- **Presampling an injective family of fresh untargeted inputs**, weighted. -/
theorem interp_presampleAllW {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ)
    (V : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hV : ∀ out (y : D) (v : R), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      ∀ state : DebtState D R ι, (∀ i, state.cache (x i) = none) →
        ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] *
            (weight tg initial out.2 * V out) ≤
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
            ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x u state)}[z = out] *
              (weight tg initial out.2 * V out)
  | 0, x, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      refine le_trans (interp_presample_freshW tg initial model (x 0) (hk 0) computation budget state
        (hfresh 0) V hV) ?_
      have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model computation budget (state.store (x 0) v)}[z = out] *
          (weight tg initial out.2 * V out) ≤
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R, ∑' out, Pr{let z ← (interp tg initial model
            computation budget (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] *
              (weight tg initial out.2 * V out) := fun v =>
        interp_presampleAllW computation budget V hV (Fin.tail x) hxt (fun i => hk i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
              (state.store (x 0) v))}[z = out] * (weight tg initial out.2 * V out)
          ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * (weight tg initial out.2 * V out)) := by
            gcongr with v
            exact hrest v
        _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll x (Fin.cons v w) state))}[z = out] * (weight tg initial out.2 * V out) := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            congr 1
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl

/-- **A query of one input of a fresh family**, weighted. -/
theorem interp_presample_newW {α : Type} {n : ℕ} (x : Fin n → D) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (next : R → OracleComp (SourceCostSpec D R ι) α)
    (budget : ℕ) (state : DebtState D R ι) (hfresh : ∀ i, state.cache (x i) = none)
    (V : Run D ι α × DebtState D R ι → ℝ≥0∞)
    (hV : ∀ out (y : D) (v : R), out.2.cache y = none → V out ≤ V (out.1, out.2.store y v)) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] *
        ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] *
          (weight tg initial out.2 * V out) ≤
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
        ∑' out, Pr{let z ← interp tg initial model (next (u c)) budget (storeAll x u state)}[z = out] *
          (weight tg initial out.2 * V out) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → D := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] *
      (weight tg initial out.2 * V out) ≤
      ((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R, ∑' out, Pr{let z ← (interp tg initial model
        (next v) budget (storeAll x' (Fin.cons v w) state))}[z = out] * (weight tg initial out.2 * V out) := by
    intro v
    rw [← hx'0]
    exact interp_presampleAllW tg initial model (next v) budget V hV (Fin.tail x') hxt (fun i => hk _) _
      fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (state.store (x c) v))}[z = out] * (weight tg initial out.2 * V out)
      ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
          ∑' out, Pr{let z ← (interp tg initial model (next v) budget
            (storeAll x' (Fin.cons v w) state))}[z = out] * (weight tg initial out.2 * V out)) := by
        gcongr with v
        exact hrest v
    _ = ((Fintype.card R : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → R,
          ∑' out, Pr{let z ← interp tg initial model (next (u' 0)) budget (storeAll x' u' state)}[z = out] *
            (weight tg initial out.2 * V out) := by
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

/-! ### Presampling and the weighted payments -/

end FORS.Security.HiddenDebt

namespace FORS.Security.GraphView

variable [Params]

open FORS.Base
open Concrete Completeness Prefix HiddenGraph HiddenCost HiddenDebt ForsSigner FORS.LoopWalk

attribute [local instance] Classical.propDecidable

section LoopSW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- A cached pair holds the blocks of its tuple. -/
theorem pcache_some {state : DebtState HashInput HashOutput Coordinate} {ρ : Randomness}
    {u : DigestCall → HashOutput} (h : pcache parameter data message state ρ = some u)
    (call : DigestCall) : state.cache (pblk parameter data message ρ call) = some (u call) := by
  unfold pcache allSome at h
  split at h
  · rename_i hall
    cases h
    exact (Option.some_get (hall call)).symm
  · cases h

/-- A cached pair stays cached when a fresh input is stored. -/
theorem pcache_store {s' : DebtState HashInput HashOutput Coordinate} {y : HashInput}
    {v : HashOutput} (hy : s'.cache y = none) (ρ : Randomness) {u : DigestCall → HashOutput}
    (h : pcache parameter data message s' ρ = some u) :
    pcache parameter data message (s'.store y v) ρ = some u :=
  allSome_of_eq _ _ fun call => by
    have hcall := pcache_some parameter data message h call
    have hne : pblk parameter data message ρ call ≠ y := fun e => by
      rw [e, hy] at hcall
      exact absurd hcall (by simp)
    rw [store_cache_ne s' y _ hne v]
    exact hcall

/-- **Final assembly from a cached pair, weighted.** -/
theorem finish_boundAllW (randomness : Randomness)
    (state : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput)
    (hc : ∀ call, state.cache (pblk parameter data message randomness call) = some (u call))
    (g : (DigestCall → HashOutput) → ℝ≥0∞) (budget : ℕ) :
    ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message randomness) budget state}[z = out] *
        (weight tg initial out.2 * (if out.1.1.isSome then
          (pcache parameter data message out.2 randomness).elim 0 g else 0)) ≤
      weight tg initial state * g u := by
  refine interp_weight_mul_leW tg initial model _ _ state _ _ fun out hout => ?_
  have hpc : pcache parameter data message out.2 randomness = some u :=
    allSome_of_eq _ _ fun call =>
      (interp_extends tg initial model _ budget state out hout).1 _ _ (hc call)
  rw [hpc]
  split_ifs
  · rfl
  · exact bot_le

/-- The arithmetic of one fresh trial: the pair lands with probability `landing` on a uniform view,
and the scan goes on otherwise. -/
theorem trials_sum_le (gf : Lifetime.KeptDigestView → ℝ≥0∞) (bound : ℝ≥0∞) :
    ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound) ≤
      ForsPrice.landing * Domination.freshAvg Finset.univ gf + (1 - ForsPrice.landing) * bound := by
  have hsplit : (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
      (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0)) +
      bound * ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then 0 else 1) := by
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun u => ?_
    split_ifs
    · simp
    · simp [mul_comm]
  rw [hsplit, unlanded_mass parameter, fresh_view_mean parameter gf, mul_comm bound]

/-- **One trial of the scan, weighted**, with any continuation. -/
theorem trial_boundSW
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hVabort : ∀ s', V none s' = 0)
    (hVstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → V r s' ≤ V r (s'.store y v))
    (hVfin : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0))
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let z ← interp tg initial model cont b s'}[z = out] *
          (weight tg initial out.2 * V out.1.1 out.2) ≤ weight tg initial s' * bound)
    (budget : ℕ) :
    ∑' out, Pr{let z ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data message ρ))))) >>= fun first =>
          if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
          else cont) budget state)}[z = out] *
        (weight tg initial out.2 * V out.1.1 out.2) ≤
      weight tg initial state * (state.cache (blk parameter data message ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed parameter (blockIndex u0) then poolValue parameter data message reference gp ρ
          else bound) := by
  have hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∑' out, Pr{let z ← interp tg initial model (finishCostSource parameter data message ρ) b s'}[z = out] *
          (weight tg initial out.2 * V out.1.1 out.2) ≤
        weight tg initial s' * pairWeight parameter data message reference gf gp ρ u := by
    intro s' u b hrel' hs'
    refine le_trans (tsum_le_tsum fun out => ?_)
      (finish_boundAllW tg initial model parameter data message ρ s' u hs' _ b)
    by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')
    · exact mul_le_mul_right (mul_le_mul_right (hVfin s' u b hrel' hs' out hout) _) _
    · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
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
          exact hfinish state u _ (fun ρ' _ => hrel ρ') hucall
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih state hrel hinv (fun _ _ => rfl) _
    | none =>
        have hfresh : ∀ call, state.cache (pblk parameter data message ρ call) = none := (hinv ρ).1 hc
        have href : reference.cache (blk parameter data message ρ) = none := by
          rw [← hpair firstCall]; exact hc
        rw [readOutside_fresh _ state hc, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim]
        refine le_trans (interp_presample_newW tg initial model (pblk parameter data message ρ)
          (pblk_injective parameter data message ρ) (hkind ρ) firstCall
          (fun first => if Landed parameter (blockIndex first) then finishCostSource parameter data message ρ
            else cont) (budget - 1) state hfresh (fun out => V out.1.1 out.2)
          (fun out y v hy => hVstore out.1.1 out.2 y v hy)) ?_
        have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
            (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have hrhs : weight tg initial state *
            (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
              (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
            ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ *
              ∑ u : DigestCall → HashOutput, weight tg initial state *
                (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else bound) := by
          rw [tsum_uniform_eq, hcard, mul_left_comm, Finset.mul_sum]
        rw [hrhs]
        refine mul_le_mul_right (Finset.sum_le_sum fun u _ => ?_) _
        rw [← weight_storeAllW tg initial (pblk parameter data message ρ) u state (hkind ρ)]
        by_cases hl : Landed parameter (blockIndex (u firstCall))
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hall : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
              (pblk parameter data message ρ call) = some (u call) :=
            fun call => storeAll_cache_self _ (pblk_injective parameter data message ρ) u state call
          have hpw : pairWeight parameter data message reference gf gp ρ u = gf (viewOf u) := by
            unfold pairWeight
            rw [ite_eq_left href, ite_eq_left hl]
          rw [← hpw]
          exact hfinish _ u _ (relatedOff_storeAll parameter data message reference state hrel ρ u) hall
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih _ (related_storeAll parameter data message reference state hrel ρ hc u hl)
            (pairInv_storeAll parameter data message state hinv ρ u hl)
            (fun x hx => storeAll_cache_other _ _ _ _ fun call => Ne.symm (hx call)) _
  · rw [OracleComp.tsum_prEvent_pure_mul]
    rw [hVabort, mul_zero]
    exact zero_le

/-- **The scan from a start, weighted.** The weighted weight of the signed pair is at most the
initial weight times the walk value over the reference cache. The state may differ from the
reference by rejected blocks behind the start. -/
theorem loop_boundSW
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hVabort : ∀ s', V none s' = 0)
    (hVstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → V r s' ≤ V r (s'.store y v))
    (hVnone : ∀ s' : DebtState HashInput HashOutput Coordinate, Related parameter data message reference s' →
      V (some none) s' = 0)
    (hVfin : ∀ (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate)
      (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        V out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0)) :
    ∀ attempts, attempts ≤ 2 ^ 128 → ∀ budget state ρ, Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call) =
        reference.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget state}[x = out] *
          (weight tg initial out.2 * V out.1.1 out.2) ≤
        weight tg initial state * walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ hrel _ _
      change ∑' out, Pr{let x ← interp tg initial model (pure none) budget state}[x = out] *
        (weight tg initial out.2 * V out.1.1 out.2) ≤ _
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      change weight tg initial state * V (some none) state ≤ _
      rw [hVnone state hrel, mul_zero]
      exact bot_le
  | succ attempts ih =>
      intro hA budget state ρ hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
          (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) ρ)) b s'}[x = out] *
            (weight tg initial out.2 * V out.1.1 out.2) ≤
          weight tg initial s' * walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand (data.steps message) ρ) := by
        intro s' hrel' hinv' hsame b
        refine ih (Nat.le_of_succ_le hA) b s' (nextRand (data.steps message) ρ) hrel' hinv'
          fun i hi call => ?_
        have hpow : (nextRand (data.steps message) ^ i) (nextRand (data.steps message) ρ) = (nextRand (data.steps message) ^ (i + 1)) ρ := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow, hsame _ fun call' => pblk_ne_of_ne parameter data message
          (nextRand_pow_ne (data.steps message) ρ (i + 1) (Nat.succ_pos i) (by omega)) call call']
        exact hahead (i + 1) (Nat.succ_lt_succ hi) call
      refine le_trans (trial_boundSW tg initial model parameter data message hparse hkind reference ρ gf gp V
        hVabort hVstore (hVfin ρ) _ state hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget)
        (mul_le_mul_right ?_ _)
      have h0 : state.cache (blk parameter data message ρ) = reference.cache (blk parameter data message ρ) :=
        hahead 0 (Nat.succ_pos attempts) firstCall
      rw [h0]
      cases hc : reference.cache (blk parameter data message ρ) with
      | none =>
          have hst : stOf parameter data message reference ρ = .fresh := by simp [stOf, hc]
          rw [walk_succ_fresh _ _ _ _ hst]
          simp only [Option.elim]
          exact trials_sum_le parameter gf _
      | some u0 =>
          simp only [Option.elim]
          by_cases hl : Landed parameter (blockIndex u0)
          · have hst : stOf parameter data message reference ρ = .hit := by simp [stOf, hc, hl]
            rw [walk_succ_hit _ _ _ _ hst, ite_eq_left hl]
          · have hst : stOf parameter data message reference ρ = .miss := by simp [stOf, hc, hl]
            rw [walk_succ_miss _ _ _ _ hst, ite_eq_right hl]

/-- The combined weight of a non-signing outcome vanishes. -/
theorem comb_none (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (s' : DebtState HashInput HashOutput Coordinate) (hrel : Related parameter data message reference s') :
    freshNewWeight parameter data message reference gf ((some none, [], [], []), s') +
      outWeight parameter data message reference 0 gp ((some none, [], [], []), s') = 0 := by
  simp only [freshNewWeight, outWeight, Option.isSome_some, ite_true, add_zero]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  split_ifs with hn
  · cases hpc : pcache parameter data message s' ρ with
    | none => rfl
    | some u =>
        have hfirst := pcache_some parameter data message hpc firstCall
        rcases hrel ρ with h | ⟨_, u0, hu', hnl⟩
        · rw [h, hn] at hfirst
          exact absurd hfirst (by simp)
        · have hwu : u firstCall = u0 := Option.some_inj.1 (hfirst.symm.trans hu')
          simp only [Option.elim, hwu]
          rw [ite_eq_right hnl]
  · rfl

/-- The combined weight of an outcome only grows when a fresh input is stored. -/
theorem comb_store (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (r : Option (Option Signature)) (s' : DebtState HashInput HashOutput Coordinate)
    (y : HashInput) (v : HashOutput) (hy : s'.cache y = none) :
    freshNewWeight parameter data message reference gf ((r, [], [], []), s') +
        outWeight parameter data message reference 0 gp ((r, [], [], []), s') ≤
      freshNewWeight parameter data message reference gf ((r, [], [], []), s'.store y v) +
        outWeight parameter data message reference 0 gp ((r, [], [], []), s'.store y v) := by
  refine add_le_add ?_ ?_
  · simp only [freshNewWeight]
    split_ifs with hs
    · refine Finset.sum_le_sum fun ρ _ => ?_
      split_ifs with hn
      · cases hpc : pcache parameter data message s' ρ with
        | none => exact bot_le
        | some u => rw [pcache_store parameter data message hy ρ hpc]
      · exact le_rfl
    · exact le_rfl
  · rcases r with _ | (_ | sig)
    · exact le_rfl
    · exact le_rfl
    · show (pcache parameter data message s' sig.randomness).elim 0
          (pairWeight parameter data message reference 0 gp sig.randomness) ≤
        (pcache parameter data message (s'.store y v) sig.randomness).elim 0
          (pairWeight parameter data message reference 0 gp sig.randomness)
      cases hpc : pcache parameter data message s' sig.randomness with
      | none => exact bot_le
      | some u => rw [pcache_store parameter data message hy _ hpc]

/-- The combined weight of a completed assembly is the weight of its own pair. -/
theorem comb_fin (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ)
    (hoff : RelatedOff parameter data message reference s' ρ)
    (hs0 : ∀ call, s'.cache (pblk parameter data message ρ call) = some (u call))
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')) :
    freshNewWeight parameter data message reference gf ((out.1.1, [], [], []), out.2) +
      outWeight parameter data message reference 0 gp ((out.1.1, [], [], []), out.2) ≤
      (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
        (pairWeight parameter data message reference gf gp ρ) else 0) := by
  have hpc : pcache parameter data message out.2 ρ = some u :=
    allSome_of_eq _ _ fun call =>
      (interp_extends tg initial model _ b s' out hout).1 _ _ (hs0 call)
  have hoffsame : ∀ ρ', ρ' ≠ ρ → pcache parameter data message out.2 ρ' =
      pcache parameter data message s' ρ' := by
    intro ρ' hρ'
    unfold pcache
    refine congrArg _ (funext fun call => ?_)
    exact finish_keeps_msg tg initial model parameter data message ρ b s' out hout _
      (msgInput_digestInput parameter data.root message ρ' call)
      fun call' => pblk_ne_of_ne parameter data message hρ' call call'
  by_cases hsome : out.1.1.isSome
  · rw [ite_eq_left hsome, hpc]
    simp only [Option.elim]
    have hfresh : freshNewWeight parameter data message reference gf ((out.1.1, [], [], []), out.2) =
        if reference.cache (blk parameter data message ρ) = none then
          (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0) else 0 := by
      simp only [freshNewWeight, ite_eq_left hsome]
      rw [Finset.sum_eq_single ρ]
      · simp only [hpc, Option.elim]
      · intro ρ' _ hne
        split_ifs with hn
        · rw [hoffsame ρ' hne]
          cases hpc' : pcache parameter data message s' ρ' with
          | none => rfl
          | some w =>
              have hfirst := pcache_some parameter data message hpc' firstCall
              rcases hoff ρ' hne with h | ⟨_, u0, hu', hnl⟩
              · rw [h, hn] at hfirst
                exact absurd hfirst (by simp)
              · have hwu : w firstCall = u0 := Option.some_inj.1 (hfirst.symm.trans hu')
                simp only [Option.elim, hwu]
                rw [ite_eq_right hnl]
        · rfl
      · intro h; exact absurd (Finset.mem_univ ρ) h
    rw [hfresh]
    have hout' : outWeight parameter data message reference 0 gp ((out.1.1, [], [], []), out.2) ≤
        if reference.cache (blk parameter data message ρ) = none then 0 else gp ρ (viewOf u) := by
      have := outWeight_finish_le tg initial model parameter data message reference 0 gp ρ b s' out hout
      simp only [ite_eq_left hsome, hpc, Option.elim, pairWeight] at this
      refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_))
      · rfl
      · split_ifs <;> rfl
    refine le_trans (add_le_add_right hout' _) (le_of_eq ?_)
    simp only [pairWeight]
    split_ifs <;> simp
  · rw [ite_eq_right hsome]
    simp only [freshNewWeight, ite_eq_right hsome, zero_add]
    unfold outWeight
    cases hr : out.1.1 with
    | none => rfl
    | some r => simp [hr] at hsome

/-- **The scan from a start, with the fresh pair it completes, weighted.** -/
theorem loop_bound_combSW
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞) :
    ∀ attempts, attempts ≤ 2 ^ 128 → ∀ budget state ρ, Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call) =
        reference.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget state}[x = out] *
          (weight tg initial out.2 * (freshNewWeight parameter data message reference gf out +
            outWeight parameter data message reference 0 gp out)) ≤
        weight tg initial state * walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ :=
  loop_boundSW tg initial model parameter data message hparse hkind reference gf gp
    (fun r s' => freshNewWeight parameter data message reference gf ((r, [], [], []), s') +
      outWeight parameter data message reference 0 gp ((r, [], [], []), s'))
    (fun _ => by simp [freshNewWeight, outWeight])
    (fun r s' y v hy => comb_store parameter data message reference gf gp r s' y v hy)
    (comb_none parameter data message reference gf gp)
    (fun ρ s' u b hoff hs0 out hout => comb_fin tg initial model parameter data message reference gf gp
      ρ s' u b hoff hs0 out hout)

end LoopSW

end FORS.Security.GraphView
end

end

-- FORS/SmallBudget/Linear/Payments.lean
section

@[expose] public section

section

/-! Bookkeeping for linear potentials on the interpreted comparison: the number of message-digest
queries of a trace, and the expected final payoff of a state once its unexposed coordinates are
completed. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Number of message-digest queries of a trace. -/
noncomputable def digestCount (entries : List (Entry D)) : ℕ :=
  (entries.filter fun entry => match entry with
    | .inl input => decide (tg.digest input)
    | .inr _ => false).length

omit [Fintype ι] [SampleableType R] in
theorem digestCount_append (first second : List (Entry D)) :
    digestCount tg (first ++ second) = digestCount tg first + digestCount tg second := by
  simp [digestCount, List.filter_append]

/-- Expected final payoff of a state, once its unexposed coordinates are completed. -/
noncomputable def endValue (payoff : (ι → Digest) → DebtState D R ι → ℝ≥0∞) (state : DebtState D R ι) :
    ℝ≥0∞ :=
  ∑' table, Pr{let x ← completion state.known}[x = table] * payoff table state

end FORS.Security.HiddenDebt

end

section

/-! A linear potential on the interpreted comparison with two payments: a fixed amount per
message-digest query, and a fixed amount per query whose input lies in a second class (later, the
FORS leaf inputs, counted whether fresh or cached). If every step keeps the potential in
expectation while making both payments, the potential at the start bounds the expected final
payoff plus all payments of the run. Interpreted runs have total mass one. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Number of queries of a trace whose input satisfies `IsFleaf`. -/
noncomputable def fleafCount (IsFleaf : D → Prop) (entries : List (Entry D)) : ℕ :=
  (entries.filter fun entry => match entry with
    | .inl input => decide (IsFleaf input)
    | .inr _ => false).length

theorem fleafCount_append (IsFleaf : D → Prop) (first second : List (Entry D)) :
    fleafCount IsFleaf (first ++ second) = fleafCount IsFleaf first + fleafCount IsFleaf second := by
  simp [fleafCount, List.filter_append]

@[simp]
theorem fleafCount_cons_inr (IsFleaf : D → Prop) (amount : ℕ) (entries : List (Entry D)) :
    fleafCount IsFleaf (.inr amount :: entries) = fleafCount IsFleaf entries := by
  simp [fleafCount]

theorem fleafCount_cons_inl (IsFleaf : D → Prop) (input : D) (entries : List (Entry D)) :
    (fleafCount IsFleaf (.inl input :: entries) : ℝ≥0∞) =
      (if IsFleaf input then 1 else 0) + fleafCount IsFleaf entries := by
  by_cases h : IsFleaf input
  · simp [fleafCount, h, add_comm]
  · simp [fleafCount, h]

theorem fleafCount_recorded_inl {H : Type} (IsFleaf : D → Prop) (input : D) :
    (fleafCount IsFleaf (recorded (H := H) (D := D) (R := R) (ι := ι) (.inl (.inr (.inl input)))) : ℝ≥0∞) =
      if IsFleaf input then 1 else 0 := by
  change (fleafCount IsFleaf [.inl input] : ℝ≥0∞) = _
  have h := fleafCount_cons_inl IsFleaf input []
  simpa using h

/-- Steps other than ordinary queries record no input of the class. -/
theorem fleafCount_recorded_eq_zero {H : Type} (IsFleaf : D → Prop) (input : (SourceCostSpec D R ι H).Domain)
    (h : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬IsFleaf bytes) :
    fleafCount IsFleaf (recorded input) = 0 := by
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · rfl
  · have hb := h bytes rfl
    simp [fleafCount, recorded, hb]
  · rfl
  · simp [fleafCount, recorded]
  · rfl

/-! ### Honest reads

A computation over the cost interface with honest reads (`SourceCostSpec D R ι H`) whose every
honest read stands for a raw input of a class `P`. The potential arguments below take the honest
case of their step hypothesis only at inputs of `P`: an honest read is free (no cost, nothing
recorded), so its step must keep the potential at the same budget, which holds for harmless
classes only (prepared inputs, inputs no potential term reads). -/

section Honest

variable {H : Type} [HonestInputs H D]

/-- Every honest read of the computation stands for a raw input of the class `P`. -/
def HonestWith (P : D → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next =>
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) ∧ ∀ value, next value)
    computation

omit [Fintype ι] [SampleableType R] in
theorem honestWith_pure (P : D → Prop) {α : Type} (value : α) :
    HonestWith (R := R) (ι := ι) (H := H) P (pure value : OracleComp (SourceCostSpec D R ι H) α) := trivial

omit [Fintype ι] [SampleableType R] in
theorem honestWith_query_bind (P : D → Prop) {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    HonestWith P (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) ∧
        ∀ value, HonestWith P (next value) :=
  Iff.rfl

end Honest

omit [Fintype ι] [SampleableType R] in
/-- Without honest reads (`H = Empty`) every computation is honest for every class. -/
theorem honestWith_empty (P : D → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) :
    HonestWith P computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestWith_pure P value
  | query_bind input next ih =>
      exact (honestWith_query_bind P input next).2 ⟨fun honest _ => Empty.elim honest, ih⟩

/-- Interpreted runs lose no mass. -/
theorem interp_mass {H : Type} [HonestInputs H D] {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] = 1 := by
  simp

end FORS.Security.HiddenDebt

end
end

end

-- FORS/LazyRun/ExposedUniform.lean
section

@[expose] public section

/-! **An exposed value is uniform.** In an interpreted run started with coordinate `c` unexposed,
the final value of `c` equals a given digest `t0` with probability `2^-128` times the probability
that `c` is exposed at all: `c` is exposed by exactly one step, which samples it uniformly, and its
value never changes afterwards. Nothing is assumed about the computation. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenOutside HiddenCost HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
noncomputable local instance exposeMeanDecEqCoordinate : DecidableEq ι := Classical.decEq _

variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- One digest's share. -/
noncomputable def shareν : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹

theorem sum_digest_eq (t0 : Digest) :
    ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * (if v = t0 then (1 : ℝ≥0∞) else 0) = shareν := by
  have h : ∀ v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] = shareν := fun v => by
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_digest]
    simp [shareν]
    norm_num
  simp only [h, mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq]

theorem tsum_digest_one : ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] = 1 :=
  OracleComp.tsum_prEvent_eq_one _

omit [Fintype ι] [SampleableType R] in
/-- Sampling a coordinate exposes the target value with its share. -/
theorem sample_value_le (c c' : ι) (s : DebtState D R ι) (hc : s.known c = none) (t0 : Digest) :
    ∑' r, Pr{let x ← sampleCoordinate c' s}[x = r] * (if r.2.known c = some t0 then (1 : ℝ≥0∞) else 0) ≤
      shareν * ∑' r, Pr{let x ← sampleCoordinate c' s}[x = r] * (if r.2.known c ≠ none then (1 : ℝ≥0∞) else 0) := by
  cases hk : s.known c' with
  | some w =>
      rw [sampleCoordinate_known c' s w hk, OracleComp.tsum_prEvent_pure_mul, OracleComp.tsum_prEvent_pure_mul]
      simp [hc]
  | none =>
      rw [sampleCoordinate_unknown c' s hk, OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
      by_cases hcc : c' = c
      · subst hcc
        have h1 : ∀ v : Digest, (s.expose c' v).known c' = some v := fun v => by
          simp [DebtState.expose, QueryCache.cacheQuery_self]
        simp only [h1, Option.some.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, mul_one]
        rw [tsum_digest_one, mul_one, sum_digest_eq]
      · have h1 : ∀ v : Digest, (s.expose c' v).known c = s.known c := fun v => by
          simp only [DebtState.expose]
          exact QueryCache.cacheQuery_of_ne (cache := s.known) v (Ne.symm hcc)
        simp [h1, hc, -SampleableType.prEvent_uniformSample]

omit [Fintype ι] in
/-- **One step.** -/
theorem costStep_value_le (input : (SourceCostSpec D R ι).Domain) (s : DebtState D R ι) (c : ι)
    (hc : s.known c = none) (t0 : Digest) :
    ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c = some t0 then (1 : ℝ≥0∞) else 0) ≤
      shareν * ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c ≠ none then (1 : ℝ≥0∞) else 0) := by
  have hzero : ∀ (step : ProbComp ((SourceCostSpec D R ι).Range input × DebtState D R ι)),
      (∀ r ∈ support step, r.2.known c = s.known c) →
      ∑' r, Pr{let x ← step}[x = r] * (if r.2.known c = some t0 then (1 : ℝ≥0∞) else 0) = 0 := by
    intro step hstep
    refine tsum_eq_zero_iff.2 fun r => ?_
    by_cases hr : r ∈ support step
    · rw [hstep r hr, hc]; simp
    · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul]
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · refine le_of_eq_of_le (hzero _ fun r hr => ?_) bot_le
    rw [costStep_inl, lazyStep_draw, support_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · rw [costStep_inl]
    cases hp : model.parse bytes with
    | none =>
        rw [lazyStep_unparsed model bytes s hp]
        exact le_of_eq_of_le (hzero _ fun r hr => congrFun (congrArg QueryCache.toFn (readOutside_known bytes s r hr)) c) bot_le
    | some q =>
        cases hk : s.known (model.incoming q.1) with
        | none =>
            rw [lazyStep_guess model bytes s q hp hk]
            exact le_of_eq_of_le (hzero _ fun r hr => congrFun (congrArg QueryCache.toFn (readOutside_known bytes _ r hr)) c) bot_le
        | some canonical =>
            by_cases heq : q.2 = canonical
            · rw [lazyStep_canonical model bytes s q hp canonical hk heq, OracleComp.tsum_prEvent_map_mul,
                OracleComp.tsum_prEvent_map_mul]
              exact sample_value_le c (model.outgoing q.1) s hc t0
            · rw [lazyStep_other model bytes s q hp canonical hk heq]
              exact le_of_eq_of_le (hzero _ fun r hr => congrFun (congrArg QueryCache.toFn (readOutside_known bytes s r hr)) c) bot_le
  · rw [costStep_inl, lazyStep_reveal]
    exact sample_value_le c coordinate s hc t0
  · refine le_of_eq_of_le (hzero _ fun r hr => ?_) bot_le
    change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  · exact Empty.elim honest

/-- **An exposed value is uniform**, over a whole interpreted run. -/
theorem interp_value_le {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (c : ι) (t0 : Digest) :
    ∀ budget (s : DebtState D R ι), s.known c = none →
      ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] *
          (if out.2.known c = some t0 then (1 : ℝ≥0∞) else 0) ≤
        shareν * ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] *
          (if out.2.known c ≠ none then (1 : ℝ≥0∞) else 0) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s hc
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul, OracleComp.tsum_prEvent_pure_mul]
      simp [hc]
  | query_bind input next ih =>
      intro budget s hc
      rw [interp_query_bind]
      split_ifs with hcost
      swap
      · rw [OracleComp.tsum_prEvent_pure_mul, OracleComp.tsum_prEvent_pure_mul]
        simp [hc]
      rw [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_bind_mul]
      simp only [OracleComp.tsum_prEvent_map_mul]
      set E : (SourceCostSpec D R ι).Range input × DebtState D R ι → ℝ≥0∞ := fun r =>
        ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - sourceCost input) r.2}[x = out] *
          (if out.2.known c = some t0 then (1 : ℝ≥0∞) else 0) with hE
      set F : (SourceCostSpec D R ι).Range input × DebtState D R ι → ℝ≥0∞ := fun r =>
        ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - sourceCost input) r.2}[x = out] *
          (if out.2.known c ≠ none then (1 : ℝ≥0∞) else 0) with hF
      have hpt : ∀ r ∈ support (costStep model input s),
          E r ≤ (if r.2.known c = some t0 then 1 else 0) + shareν * (if r.2.known c = none then F r else 0) := by
        intro r _
        cases hrk : r.2.known c with
        | none =>
            simp only [reduceCtorEq, ite_false, ite_true, zero_add]
            exact ih r.1 _ r.2 hrk
        | some v =>
            simp only [reduceCtorEq, ite_false, add_zero, mul_zero]
            have hstay : ∀ out ∈ support (interp tg initial model (next r.1) (budget - sourceCost input) r.2),
                out.2.known c = some v := fun out hout =>
              (interp_extends tg initial model (next r.1) _ r.2 out hout).2.1 c v hrk
            calc E r ≤ ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - sourceCost input) r.2}[x = out] *
                  (if some v = some t0 then (1 : ℝ≥0∞) else 0) := by
                  refine tsum_le_tsum fun out => ?_
                  by_cases hout : out ∈ support (interp tg initial model (next r.1) (budget - sourceCost input) r.2)
                  · rw [hstay out hout]
                  · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
              _ ≤ (if some v = some t0 then 1 else 0) := by
                  rw [ENNReal.tsum_mul_right]
                  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
      have hFeq : ∀ r ∈ support (costStep model input s), r.2.known c ≠ none →
          F r = 1 := by
        intro r _ hr
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hr
        have hstay : ∀ out ∈ support (interp tg initial model (next r.1) (budget - sourceCost input) r.2),
            out.2.known c ≠ none := fun out hout => by
          rw [(interp_extends tg initial model (next r.1) _ r.2 out hout).2.1 c v hv]
          exact Option.some_ne_none _
        calc F r = ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - sourceCost input) r.2}[x = out] := by
              refine tsum_congr fun out => ?_
              by_cases hout : out ∈ support (interp tg initial model (next r.1) (budget - sourceCost input) r.2)
              · rw [ite_eq_left (hstay out hout), mul_one]
              · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul]
          _ = 1 := interp_mass tg initial model (next r.1) _ r.2
      calc ∑' r, Pr{let x ← costStep model input s}[x = r] * E r
          ≤ ∑' r, Pr{let x ← costStep model input s}[x = r] *
              ((if r.2.known c = some t0 then 1 else 0) + shareν * (if r.2.known c = none then F r else 0)) := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r ∈ support (costStep model input s)
            · exact mul_le_mul_right (hpt r hr) _
            · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
        _ = ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c = some t0 then 1 else 0) +
            shareν * ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c = none then F r else 0) := by
            simp only [mul_add, tsum_add]
            congr 1
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun r => by ring
        _ ≤ shareν * ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c ≠ none then 1 else 0) +
            shareν * ∑' r, Pr{let x ← costStep model input s}[x = r] * (if r.2.known c = none then F r else 0) :=
            add_le_add (costStep_value_le model input s c hc t0) le_rfl
        _ = shareν * ∑' r, Pr{let x ← costStep model input s}[x = r] * F r := by
            rw [← mul_add, ← tsum_add]
            congr 1
            refine tsum_congr fun r => ?_
            by_cases hr : r ∈ support (costStep model input s)
            · by_cases hn : r.2.known c = none
              · rw [ite_eq_right (fun h => h hn), ite_eq_left hn, mul_zero, zero_add]
              · rw [ite_eq_left hn, ite_eq_right hn, mul_zero, add_zero, hFeq r hr hn, mul_one]
            · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul, zero_mul, add_zero]

end FORS.Security.HiddenDebt
end

end
