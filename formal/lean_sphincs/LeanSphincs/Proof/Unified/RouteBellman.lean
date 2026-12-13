module

public import LeanSphincs.Proof.Unified.RouteOnlyA
public import LeanSphincs.Proof.Unified.UnarmedA4
public import LeanSphincs.Proof.SmallBudget.Closing
public import LeanSphincs.Proof.Own.PairGuess

@[expose] public section

/-! Unified Bellman route (`RouteBellman`) for `q ∈ [1, q_cut]`:
Combines:
- Contact-capped survival `coreWeightB K s F_arm y`,
- Exact delayed-arming survival `SBellmanU = SOnlyA + SDelta` (switching to `SOnlyA` once `K.Armed s`),
- Unarmed FORS contact potential `psiU` (for `f ∉ F_arm`, armed only when `K.Armed s ∨ NearAny (livePV ...) d`),
- Zero-cost `FCov` + `hExtraRate` compensation for unarmed FORS leaf queries.

Proves `small_seedFree_boundBellman` with a single induction over the entire game. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner ForsPotential
  HiddenReveal HiddenBridge PotentialA EncodingCode leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### Section 1: `SDelta`, `SBellmanU`, `FBellmanU`, `FCov`, `gNew`, `hExtraRate` -/

noncomputable def SDelta (s_cap B_min : ℝ≥0∞) (r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  (if NearAny P d then 0 else 1) * bellmanDelta s_cap B_min r (price d) (priceNear d)

noncomputable def SBellmanU (s_cap B_min : ℝ≥0∞) (p r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  SOnlyA p r P d + SDelta s_cap B_min r P d

noncomputable def FBellmanU (s_cap B_min : ℝ≥0∞) (p r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  1 - SBellmanU s_cap B_min p r P d

noncomputable def SCov (r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  (if CoverAny P d then 0 else 1) * (1 - price d) ^ r

noncomputable def FCov (r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  1 - SCov r P d

noncomputable def deltaCap (B_min : ℝ≥0∞) : ℝ≥0∞ :=
  B_min / ((neighborBound + 1 : ℕ) : ℝ≥0∞)

noncomputable def gNew (B_min : ℝ≥0∞) (d : Multiset View) : ℝ≥0∞ :=
  price d + priceNear d * deltaCap B_min

noncomputable def cCoinDet (x Lmax : ℕ) : ℝ≥0∞ :=
  ν * ((x : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (Lmax : ℝ≥0∞)) + (x : ℝ≥0∞) * ν

noncomputable def failCoefU (x : ℕ) : ℝ≥0∞ :=
  (signatureLimit : ℝ≥0∞) + ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) + (signatureLimit : ℝ≥0∞))

noncomputable def wMinOf (x : ℕ) : ℝ≥0∞ :=
  probeFactor x ^ (2 * x)

noncomputable def cNearDrop : ℝ≥0∞ :=
  (digestAttemptLimit : ℝ≥0∞) * ν

noncomputable def hExtraRate (x Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞) (d : Multiset View) : ℝ≥0∞ :=
  max
    (((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d + s_cap + 2 * deltaCap B_min) -
     wMinOf x * probeFactor x * bellmanA 0 x (1 - price d))
    (((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d) - covCap)

noncomputable def bellmanUFn (s_cap B_min : ℝ≥0∞) (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  1 - (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) (priceNear d))

noncomputable def covFn (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  1 - (1 - price d) ^ x

/-- Valid Bellman parameters `(x, s_cap, B_min)` for `RouteBellman`. -/
structure BellmanParams (x : ℕ) (s_cap B_min : ℝ≥0∞) : Prop where
  hx : (2 * x : ℝ) < spaceReal
  hBmin : B_min ≤ (1 - ν) * budget 0 x
  hsCap_isA : s_cap + 3 * deltaCap B_min ≤ (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min
  hsCap_isB : s_cap + 3 * deltaCap B_min ≤ probeFactor x * ccStep ^ x * B_min

section SignCoreWeightB

variable (K : Ctx) (data : PublicData) {A : Type}
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- `CalmB`: a CostSpec computation preserves `Armed`, `Prepared`, `debts`, `guesses`,
`CoreLB`, `JointDebtBound`, and is an exact martingale on `coreWeightB` from any `Prepared` state! -/
def CalmB (F_arm : Set FIn) (m p x r : ℕ) {α : Type} (comp : OracleComp CostSpec α) : Prop :=
  ∀ budget (s : State), Prepared K.initial s →
    (∀ out ∈ support (interp K.tg K.initial model comp budget s),
      (K.Armed out.2 ↔ K.Armed s) ∧
      Prepared K.initial out.2 ∧
      (∀ c, debts K.tg K.initial out.2 c = debts K.tg K.initial s c) ∧
      out.2.guesses = s.guesses ∧
      (CoreLB K s F_arm m x → CoreLB K out.2 F_arm m x) ∧
      (JointDebtBound K s F_arm p → JointDebtBound K out.2 F_arm p)) ∧
    (∑' out, Pr{let z ← interp K.tg K.initial model comp budget s}[z = out] *
        coreWeightB K out.2 F_arm r) = coreWeightB K s F_arm r

end SignCoreWeightB

section GoodBellman

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (x Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- `F_arm`-independent winning event at completion (dominates `CorrectGuess ∨ badAV` via `small_pointwiseF`). -/
noncomputable def finalBellman (R : List Coordinate)
    (out : Run HashInput Coordinate HiddenBridge.Outcome × State) : ℝ≥0∞ :=
  Pr{let T ← completion out.2.known}[
    Hit K.tg K.initial T out.2 ∨
    K.WotsBad out.2 ∨
    (∃ f : FIn, K.FCT T out.2 f ∧ ¬Ctx.Recd out.2 f) ∨
    (∃ outcome, out.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1 ∧
      A4ev K data.root T out.2 outcome (R ++ out.1.2.1)) ∨
    (∃ outcome, out.1.1 = some outcome ∧ ForsCover K.p data.root outcome (R ++ out.1.2.1) out.2.cache)]

/-- All landed pairs paired with their cached views. -/
noncomputable def allPV (s : State) (P : List Pair) : List PV :=
  P.map fun q => (q, pview K.p data s q)

/-- The unified Bellman potential `potBellman`. -/
noncomputable def potBellman (s : State) (F_arm : Set FIn) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) (p y : ℕ) : ℝ≥0∞ :=
  (if signatureLimit < L.length then
      1 - coreWeightB K s F_arm y *
        (if K.Armed s then SOnlyA p y [] 0 else SBellmanU s_cap B_min p y [] 0)
   else
     (if HasFailPV Fail (livePV K.p data s L P) then 1
      else 1 - coreWeightB K s F_arm y *
        (1 - termP K.p data wbar s Ms L
          (if K.Armed s then FOnlyA p y else FBellmanU s_cap B_min p y)
          (livePV K.p data s L P) d (signatureLimit - L.length) y)) +
     psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y +
     (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False)
       (hExtraRate x Lmax s_cap B_min covCap) d (signatureLimit - L.length) y) +
     (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov y)
       (livePV K.p data s L P) d (signatureLimit - L.length) y) +
     (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False)
       (gNew B_min) d (signatureLimit - L.length) y) +
     (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False)
       price d (signatureLimit - L.length) y) +
     ((y + (signatureLimit - L.length) : ℕ) : ℝ≥0∞) * failMass Fail +
     (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
     ((x : ℝ≥0∞) * ν) * ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * failMass Fail +
     (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν)) +
  lam Lmax (livePairs L P).length y

/-- State invariants maintained throughout the `GoodBellman` induction. -/
structure BellmanInv (s : State) (F_arm : Set FIn) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) (m p y : ℕ) : Prop where
  debtInv : HiddenDebt.Inv K.tg K.initial s p
  ctxInv : K.Inv s
  gc : GuessCached model s
  rinv : ∀ c ∈ R, s.known c ≠ none
  coreLB : CoreLB K s F_arm m x
  jdb : JointDebtBound K s F_arm p
  pinv : PInv K.p data s P
  minv : MInv K.p data s Ms
  dinv : DInv R d
  cinv : CountInvOwn K.p data x L s y
  lcinv : LiveCachedInv K.p data x Ms L s y
  farmCached : ∀ f ∈ F_arm, s.cache (f.input K.p) ≠ none
  hpy : p + y ≤ x
  hmy : m + 2 * y ≤ 2 * x

/-- `GoodBellman`: the unified inductive hypothesis for `RouteBellman`. -/
def GoodBellman (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) : Prop :=
  ∀ budget (s : State) (F_arm : Set FIn) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (m p : ℕ),
    BellmanInv K data x model s F_arm P Ms L d R m p y →
    ∑' out, Pr{let z ← interp K.tg K.initial model prog budget s}[z = out] *
        (cHit * finalBellman K data R out) ≤
      potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y

end GoodBellman

theorem neighborBound_succ_mul_nu_le_one : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν ≤ 1 := by
  have hlt : neighborBound + 1 ≤ 2 ^ digestBits := by
    have hnb : neighborBound = 1260 := by
      unfold neighborBound
      have h := Params.code
      rw [h.2.2.1]
    have hd : digestBits = 144 := by unfold digestBits; have h := Params.code; omega
    rw [hnb, hd]; norm_num
  rw [nu_eq_one_div_space, mul_one_div, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp))
    (Or.inl (by unfold space; simp)), one_mul]
  unfold space
  exact_mod_cast hlt

theorem SBellmanU_le_one (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r : ℝ) < spaceReal)
    (P : List PV) (d : Multiset View) :
    SBellmanU s_cap B_min p r P d ≤ 1 := by
  unfold SBellmanU SOnlyA SDelta
  have h1 : (if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p r (1 - price d) ≤ budget 0 r := by
    split_ifs
    · simp
    · rw [one_mul]; exact (bellmanA_le_budget p r _).trans (budget_anti_p p r hb)
  have h2 : (if NearAny P d then (0 : ℝ≥0∞) else 1) * bellmanDelta s_cap B_min r (price d) (priceNear d) ≤
      bellmanDelta s_cap B_min r (price d) (priceNear d) := by
    split_ifs <;> simp
  exact (add_le_add h1 h2).trans (budget_add_bellmanDelta_le_one s_cap B_min _ _ r (by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _; linarith))

theorem FBellmanU_add_SBellmanU (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r : ℝ) < spaceReal)
    (P : List PV) (d : Multiset View) :
    FBellmanU s_cap B_min p r P d + SBellmanU s_cap B_min p r P d = 1 :=
  tsub_add_cancel_of_le (SBellmanU_le_one s_cap B_min p r hb P d)

theorem FBellmanU_le_FOnlyA (s_cap B_min : ℝ≥0∞) (p r : ℕ) (P : List PV) (d : Multiset View) :
    FBellmanU s_cap B_min p r P d ≤ FOnlyA p r P d :=
  tsub_le_tsub_left le_self_add 1

theorem FBellmanU_eq_one_of_cover (s_cap B_min : ℝ≥0∞) (p r : ℕ) {P : List PV} {d : Multiset View}
    (h : CoverAny P d) : FBellmanU s_cap B_min p r P d = 1 := by
  have hn : NearAny P d := let ⟨pv, hpv, hc⟩ := h; ⟨pv, hpv, nearAll_of_coverAll hc⟩
  unfold FBellmanU SBellmanU SOnlyA SDelta
  rw [ite_eq_left h, ite_eq_left hn, zero_mul, zero_mul, add_zero, tsub_zero]

theorem FBellmanU_monoP (s_cap B_min : ℝ≥0∞) (p r : ℕ) : MonoP (FBellmanU s_cap B_min p r) where
  monoP := fun {P₁ P₂} hsub d => by
    unfold FBellmanU SBellmanU SOnlyA SDelta
    refine tsub_le_tsub_left (add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)) 1
    · by_cases h1 : CoverAny P₁ d
      · rw [ite_eq_left h1, ite_eq_left (coverAny_monoP hsub h1)]
      · rw [ite_eq_right h1]; split_ifs <;> simp
    · by_cases h1 : NearAny P₁ d
      · rw [ite_eq_left h1, ite_eq_left (nearAny_monoP hsub h1)]
      · rw [ite_eq_right h1]; split_ifs <;> simp
  monoD := fun P d₁ d₂ hle => by
    unfold FBellmanU SBellmanU SOnlyA SDelta
    refine tsub_le_tsub_left (add_le_add ?_ ?_) 1
    · refine mul_le_mul' ?_ (bellmanA_mono_u p r (tsub_le_tsub_left (price_mono _ _ hle) 1))
      by_cases h1 : CoverAny P d₁
      · rw [ite_eq_left h1, ite_eq_left (coverAny_monoD hle h1)]
      · rw [ite_eq_right h1]; split_ifs <;> simp
    · refine mul_le_mul' ?_ (bellmanDelta_anti s_cap B_min r (price_mono _ _ hle) (priceNear_mono hle))
      by_cases h1 : NearAny P d₁
      · rw [ite_eq_left h1, ite_eq_left (nearAny_monoD hle h1)]
      · rw [ite_eq_right h1]; split_ifs <;> simp
  le_one := fun _ _ => tsub_le_self

theorem SBellmanU_step_digest (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal)
    (P : List PV) (d : Multiset View) :
    SBellmanU s_cap B_min p (r + 1) P d ≤
      (1 - price d) * SOnlyA p r P d + (1 - (price d + priceNear d)) * SDelta s_cap B_min r P d := by
  unfold SBellmanU SOnlyA SDelta
  have hI : (if NearAny P d then (0 : ℝ≥0∞) else 1) ≤ (if CoverAny P d then 0 else 1) := by
    by_cases hcov : CoverAny P d
    · have hn : NearAny P d := let ⟨pv, hpv, hc⟩ := hcov; ⟨pv, hpv, nearAll_of_coverAll hc⟩
      rw [ite_eq_left hcov, ite_eq_left hn]
    · rw [ite_eq_right hcov]; split_ifs <;> simp
  have hp1 : price d ≤ 1 := (price_le_landing d).trans ForsPrice.landing_le_one
  have h := bellman_digest_step s_cap B_min p r (price d) (priceNear d) hp1 hb
    (if CoverAny P d then 0 else 1) (if NearAny P d then 0 else 1) hI
  calc _ ≤ (if CoverAny P d then (0 : ℝ≥0∞) else 1) * (1 - price d) * bellmanA p r (1 - price d) +
        (if NearAny P d then (0 : ℝ≥0∞) else 1) * (1 - (price d + priceNear d)) *
          bellmanDelta s_cap B_min r (price d) (priceNear d) := h
    _ = _ := by ring

theorem FBellmanU_h1 (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal)
    (P : List PV) (d : Multiset View) :
    FBellmanU s_cap B_min p r P d ≤ FBellmanU s_cap B_min p (r + 1) P d := by
  unfold FBellmanU
  refine tsub_le_tsub_left ((SBellmanU_step_digest s_cap B_min p r hb P d).trans ?_) 1
  exact add_le_add (mul_le_of_le_one_left' tsub_le_self) (mul_le_of_le_one_left' tsub_le_self)

theorem freshAvg_nearAll_le_witnessNear (d : Multiset View) :
    landing * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) ≤ priceNear d := by
  unfold priceNear priceW
  refine mul_le_mul_right (freshAvg_mono _ fun v _ => ?_) _
  by_cases hn : NearAll v d
  · obtain ⟨κ, hκ⟩ := hn
    rw [ite_eq_left ⟨κ, hκ⟩]
    unfold witnessNearU
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ κ))
    rw [ite_eq_left hκ]
  · rw [ite_eq_right hn]; exact bot_le

theorem FBellmanU_h2 (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal)
    (q : Pair) (P : List PV) (d : Multiset View) :
    landing * (freshAvg Finset.univ fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) +
        (1 - landing) * FBellmanU s_cap B_min p r P d ≤
      FBellmanU s_cap B_min p (r + 1) P d := by
  have hS1 : ∀ P', SBellmanU s_cap B_min p r P' d ≤ 1 := fun P' =>
    SBellmanU_le_one s_cap B_min p r (by linarith) P' d
  have hA1 : bellmanA p r (1 - price d) ≤ 1 := bellmanA_le_one p r _ (by linarith)
  have hD1 : bellmanDelta s_cap B_min r (price d) (priceNear d) ≤ 1 :=
    bellmanDelta_le_one s_cap B_min _ _ r (by have : (0 : ℝ) ≤ p := Nat.cast_nonneg _; linarith)
  -- Express `landing * E_v[SBellmanU ((q, v) :: P)] + (1 - landing) * SBellmanU P`
  have hS_avg : landing * (freshAvg Finset.univ fun v => SBellmanU s_cap B_min p r ((q, v) :: P) d) +
      (1 - landing) * SBellmanU s_cap B_min p r P d ≥
      (1 - price d) * SOnlyA p r P d + (1 - (price d + priceNear d)) * SDelta s_cap B_min r P d := by
    have h1 : landing * (freshAvg Finset.univ fun v => SOnlyA p r ((q, v) :: P) d) +
        (1 - landing) * SOnlyA p r P d = (1 - price d) * SOnlyA p r P d := by
      by_cases hcov : CoverAny P d
      · have h0 : ∀ v, SOnlyA p r ((q, v) :: P) d = 0 := fun v => by
          unfold SOnlyA; rw [ite_eq_left (coverAny_monoP (fun x hx => List.mem_cons_of_mem _ hx) hcov), zero_mul]
        have h0P : SOnlyA p r P d = 0 := by unfold SOnlyA; rw [ite_eq_left hcov, zero_mul]
        simp [h0, h0P, freshAvg_const _ Finset.univ_nonempty]
      · have hpt : ∀ v, SOnlyA p r ((q, v) :: P) d = (1 - witness v d) * bellmanA p r (1 - price d) := fun v => by
          unfold SOnlyA witness
          by_cases hv : CoverAll v d
          · rw [ite_eq_left ⟨(q, v), List.mem_cons_self .., hv⟩, ite_eq_left hv, tsub_self, zero_mul]
          · have hnc : ¬CoverAny ((q, v) :: P) d := by
              rintro ⟨pv, hpv, hcp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
              · exact hv hcp
              · exact hcov ⟨pv, hpv', hcp⟩
            rw [ite_eq_right hnc, ite_eq_right hv, tsub_zero]
        have hSP : SOnlyA p r P d = bellmanA p r (1 - price d) := by unfold SOnlyA; rw [ite_eq_right hcov, one_mul]
        have havg_w : freshAvg Finset.univ (fun v => 1 - witness v d) + freshAvg Finset.univ (fun v => witness v d) = 1 := by
          rw [← freshAvg_add]
          have h1w : (fun v => 1 - witness v d + witness v d) = fun _ => (1 : ℝ≥0∞) := funext fun v => by
            unfold witness; split_ifs <;> simp
          rw [h1w, freshAvg_const _ Finset.univ_nonempty]
        have havg_sub : freshAvg Finset.univ (fun v => 1 - witness v d) = 1 - freshAvg Finset.univ (fun v => witness v d) :=
          ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (by
            calc freshAvg Finset.univ (fun v => witness v d) ≤ freshAvg Finset.univ (fun _ => 1) :=
                  freshAvg_mono _ fun v _ => by unfold witness; split_ifs <;> simp
              _ = 1 := freshAvg_const _ Finset.univ_nonempty 1)) havg_w
        simp_rw [hpt, mul_comm _ (bellmanA p r (1 - price d))]
        rw [freshAvg_mul, havg_sub, hSP]
        have hp1 : price d ≤ 1 := (price_le_landing d).trans ForsPrice.landing_le_one
        have hcoef : landing * (1 - freshAvg Finset.univ fun v => witness v d) + (1 - landing) = 1 - price d := by
          refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hp1) ?_
          unfold price
          calc landing * (1 - freshAvg Finset.univ fun v => witness v d) + (1 - landing) +
                landing * freshAvg Finset.univ (fun v => witness v d)
              = landing * ((1 - freshAvg Finset.univ fun v => witness v d) +
                  freshAvg Finset.univ (fun v => witness v d)) + (1 - landing) := by ring
            _ = landing * 1 + (1 - landing) := by rw [← havg_sub, havg_w]
            _ = 1 := by rw [mul_one, add_tsub_cancel_of_le ForsPrice.landing_le_one]
        calc landing * (bellmanA p r (1 - price d) * (1 - freshAvg Finset.univ fun v => witness v d)) +
              (1 - landing) * bellmanA p r (1 - price d)
            = (landing * (1 - freshAvg Finset.univ fun v => witness v d) + (1 - landing)) *
                bellmanA p r (1 - price d) := by ring
          _ = (1 - price d) * bellmanA p r (1 - price d) := by rw [hcoef]
    have h2 : (1 - (price d + priceNear d)) * SDelta s_cap B_min r P d ≤
        landing * (freshAvg Finset.univ fun v => SDelta s_cap B_min r ((q, v) :: P) d) +
          (1 - landing) * SDelta s_cap B_min r P d := by
      by_cases hnear : NearAny P d
      · have h0P : SDelta s_cap B_min r P d = 0 := by unfold SDelta; rw [ite_eq_left hnear, zero_mul]
        rw [h0P, mul_zero]; exact bot_le
      · set D := bellmanDelta s_cap B_min r (price d) (priceNear d)
        have hpt : ∀ v, SDelta s_cap B_min r ((q, v) :: P) d =
            (1 - if NearAll v d then (1 : ℝ≥0∞) else 0) * D := fun v => by
          unfold SDelta
          by_cases hv : NearAll v d
          · rw [ite_eq_left ⟨(q, v), List.mem_cons_self .., hv⟩, ite_eq_left hv, tsub_self, zero_mul]
          · have hnn : ¬NearAny ((q, v) :: P) d := by
              rintro ⟨pv, hpv, hnp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
              · exact hv hnp
              · exact hnear ⟨pv, hpv', hnp⟩
            rw [ite_eq_right hnn, ite_eq_right hv, tsub_zero]
        have hSP : SDelta s_cap B_min r P d = D := by unfold SDelta; rw [ite_eq_right hnear, one_mul]
        have havg_n : freshAvg Finset.univ (fun v => 1 - if NearAll v d then (1 : ℝ≥0∞) else 0) +
            freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) = 1 := by
          rw [← freshAvg_add]
          have h1n : (fun v => (1 - if NearAll v d then (1 : ℝ≥0∞) else 0) +
              (if NearAll v d then 1 else 0)) = fun _ => (1 : ℝ≥0∞) := funext fun v => by split_ifs <;> simp
          rw [h1n, freshAvg_const _ Finset.univ_nonempty]
        have havg_le1 : freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) ≤ 1 := by
          calc _ ≤ freshAvg Finset.univ (fun _ => (1 : ℝ≥0∞)) := freshAvg_mono _ fun _ _ => by split_ifs <;> simp
            _ = 1 := freshAvg_const _ Finset.univ_nonempty 1
        have havg_sub : freshAvg Finset.univ (fun v => 1 - if NearAll v d then (1 : ℝ≥0∞) else 0) =
            1 - freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) :=
          ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top havg_le1) havg_n
        have hcoef : landing * (1 - freshAvg Finset.univ fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) +
            (1 - landing) = 1 - landing * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) := by
          refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
            (mul_le_one' ForsPrice.landing_le_one havg_le1)) ?_
          calc landing * (1 - freshAvg Finset.univ fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) + (1 - landing) +
                landing * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0)
              = landing * ((1 - freshAvg Finset.univ fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) +
                  freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0)) + (1 - landing) := by ring
            _ = landing * 1 + (1 - landing) := by rw [← havg_sub, havg_n]
            _ = 1 := by rw [mul_one, add_tsub_cancel_of_le ForsPrice.landing_le_one]
        simp_rw [hpt, mul_comm _ D]
        rw [freshAvg_mul, havg_sub, hSP]
        calc (1 - (price d + priceNear d)) * D
            ≤ (1 - landing * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0)) * D :=
              mul_le_mul_left (tsub_le_tsub_left ((freshAvg_nearAll_le_witnessNear d).trans le_add_self) 1) D
          _ = (landing * (1 - freshAvg Finset.univ fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) +
                (1 - landing)) * D := by rw [hcoef]
          _ = _ := by ring
    unfold SBellmanU
    rw [freshAvg_add, mul_add, mul_add]
    calc (1 - price d) * SOnlyA p r P d + (1 - (price d + priceNear d)) * SDelta s_cap B_min r P d
        ≤ (landing * freshAvg Finset.univ (fun v => SOnlyA p r ((q, v) :: P) d) + (1 - landing) * SOnlyA p r P d) +
          (landing * freshAvg Finset.univ (fun v => SDelta s_cap B_min r ((q, v) :: P) d) +
            (1 - landing) * SDelta s_cap B_min r P d) := add_le_add h1.ge h2
      _ = _ := by ring
  -- Convert `1 - SBellmanU` identity
  have hcompl : landing * (freshAvg Finset.univ fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) +
      (1 - landing) * FBellmanU s_cap B_min p r P d +
      (landing * (freshAvg Finset.univ fun v => SBellmanU s_cap B_min p r ((q, v) :: P) d) +
        (1 - landing) * SBellmanU s_cap B_min p r P d) = 1 := by
    have hsum_v : freshAvg Finset.univ (fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) +
        freshAvg Finset.univ (fun v => SBellmanU s_cap B_min p r ((q, v) :: P) d) = 1 := by
      rw [← freshAvg_add]
      have h1v : (fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d +
          SBellmanU s_cap B_min p r ((q, v) :: P) d) = fun _ => (1 : ℝ≥0∞) :=
        funext fun v => FBellmanU_add_SBellmanU s_cap B_min p r (by linarith) ((q, v) :: P) d
      rw [h1v, freshAvg_const _ Finset.univ_nonempty]
    calc _ = landing * (freshAvg Finset.univ (fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) +
              freshAvg Finset.univ (fun v => SBellmanU s_cap B_min p r ((q, v) :: P) d)) +
            (1 - landing) * (FBellmanU s_cap B_min p r P d + SBellmanU s_cap B_min p r P d) := by ring
      _ = landing * 1 + (1 - landing) * 1 := by
            rw [hsum_v, FBellmanU_add_SBellmanU s_cap B_min p r (by linarith) P d]
      _ = 1 := by rw [mul_one, mul_one, add_tsub_cancel_of_le ForsPrice.landing_le_one]
  have hSavg_le1 : landing * (freshAvg Finset.univ fun v => SBellmanU s_cap B_min p r ((q, v) :: P) d) +
      (1 - landing) * SBellmanU s_cap B_min p r P d ≤ 1 := by
    calc _ ≤ landing * freshAvg Finset.univ (fun _ => (1 : ℝ≥0∞)) + (1 - landing) * 1 :=
          add_le_add (mul_le_mul_right (freshAvg_mono _ fun v _ => hS1 _) _) (mul_le_mul_right (hS1 P) _)
      _ = 1 := by rw [freshAvg_const _ Finset.univ_nonempty, mul_one, mul_one,
          add_tsub_cancel_of_le ForsPrice.landing_le_one]
  have heq_lhs := ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hSavg_le1) hcompl
  rw [heq_lhs]
  unfold FBellmanU
  exact tsub_le_tsub_left ((SBellmanU_step_digest s_cap B_min p r hb P d).trans hS_avg) 1

theorem FBellmanU_h3 (s_cap B_min : ℝ≥0∞) (p r : ℕ) (hb : (p + r : ℝ) < spaceReal)
    (q : Pair) (P : List PV) (d : Multiset View) :
    landing * ((freshAvg Finset.univ fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) -
        FBellmanU s_cap B_min p r P d) ≤ gNew B_min d := by
  have hS_diff : ∀ v, FBellmanU s_cap B_min p r ((q, v) :: P) d ≤
      FBellmanU s_cap B_min p r P d + (witness v d + (if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min) := fun v => by
    have hS0 := SBellmanU_le_one s_cap B_min p r hb P d
    have hSv := SBellmanU_le_one s_cap B_min p r hb ((q, v) :: P) d
    have hA1 : bellmanA p r (1 - price d) ≤ 1 := bellmanA_le_one p r _ hb
    have hDcap : bellmanDelta s_cap B_min r (price d) (priceNear d) ≤ deltaCap B_min :=
      bellmanDelta_le_wots_cap s_cap B_min _ _ neighborBound_succ_mul_nu_le_one r
    have hsub : SBellmanU s_cap B_min p r P d ≤ SBellmanU s_cap B_min p r ((q, v) :: P) d +
        (witness v d + (if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min) := by
      unfold SBellmanU
      have h1 : SOnlyA p r P d ≤ SOnlyA p r ((q, v) :: P) d + witness v d := by
        unfold SOnlyA witness
        by_cases hcov : CoverAny P d
        · rw [ite_eq_left hcov, zero_mul]; exact bot_le
        · by_cases hv : CoverAll v d
          · rw [ite_eq_right hcov, one_mul, ite_eq_left hv]
            exact hA1.trans le_add_self
          · have hnc : ¬CoverAny ((q, v) :: P) d := by
              rintro ⟨pv, hpv, hcp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
              · exact hv hcp
              · exact hcov ⟨pv, hpv', hcp⟩
            rw [ite_eq_right hcov, ite_eq_right hnc, ite_eq_right hv, add_zero]
      have h2 : SDelta s_cap B_min r P d ≤ SDelta s_cap B_min r ((q, v) :: P) d +
          (if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min := by
        unfold SDelta
        by_cases hnear : NearAny P d
        · rw [ite_eq_left hnear, zero_mul]; exact bot_le
        · by_cases hv : NearAll v d
          · rw [ite_eq_right hnear, one_mul, ite_eq_left hv, one_mul]
            exact hDcap.trans le_add_self
          · have hnn : ¬NearAny ((q, v) :: P) d := by
              rintro ⟨pv, hpv, hnp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
              · exact hv hnp
              · exact hnear ⟨pv, hpv', hnp⟩
            rw [ite_eq_right hnear, ite_eq_right hnn, ite_eq_right hv, zero_mul, add_zero]
      calc SOnlyA p r P d + SDelta s_cap B_min r P d
          ≤ (SOnlyA p r ((q, v) :: P) d + witness v d) +
              (SDelta s_cap B_min r ((q, v) :: P) d + (if NearAll v d then 1 else 0) * deltaCap B_min) :=
            add_le_add h1 h2
        _ = _ := by ring
    unfold FBellmanU
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = (1 - SBellmanU s_cap B_min p r P d) + SBellmanU s_cap B_min p r P d :=
          (tsub_add_cancel_of_le hS0).symm
      _ ≤ (1 - SBellmanU s_cap B_min p r P d) + (SBellmanU s_cap B_min p r ((q, v) :: P) d +
            (witness v d + (if NearAll v d then 1 else 0) * deltaCap B_min)) := add_le_add le_rfl hsub
      _ = _ := by ring
  have havg : freshAvg Finset.univ (fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) ≤
      FBellmanU s_cap B_min p r P d + (freshAvg Finset.univ (fun v => witness v d) +
        freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min) := by
    calc freshAvg Finset.univ (fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d)
        ≤ freshAvg Finset.univ (fun v => FBellmanU s_cap B_min p r P d +
            (witness v d + (if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min)) :=
          freshAvg_mono _ fun v _ => hS_diff v
      _ = FBellmanU s_cap B_min p r P d + (freshAvg Finset.univ (fun v => witness v d) +
            deltaCap B_min * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0)) := by
          rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty, freshAvg_add]
          congr 2
          simp_rw [mul_comm _ (deltaCap B_min)]
          rw [freshAvg_mul]
      _ = _ := by ring
  have hsub_le : (freshAvg Finset.univ fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) -
      FBellmanU s_cap B_min p r P d ≤
      freshAvg Finset.univ (fun v => witness v d) +
        freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min :=
    tsub_le_iff_left.2 havg
  calc landing * ((freshAvg Finset.univ fun v => FBellmanU s_cap B_min p r ((q, v) :: P) d) -
        FBellmanU s_cap B_min p r P d)
      ≤ landing * (freshAvg Finset.univ (fun v => witness v d) +
          freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0) * deltaCap B_min) :=
        mul_le_mul_right hsub_le _
    _ = price d + (landing * freshAvg Finset.univ (fun v => if NearAll v d then (1 : ℝ≥0∞) else 0)) *
          deltaCap B_min := by unfold price; ring
    _ ≤ gNew B_min d := add_le_add le_rfl (mul_le_mul_left (freshAvg_nearAll_le_witnessNear d) _)

/-! ### `FCov` properties -/

theorem FCov_monoP (r : ℕ) : MonoP (FCov r) where
  monoP := fun {P₁ P₂} hsub d => by
    unfold FCov SCov
    refine tsub_le_tsub_left (mul_le_mul_left ?_ _) 1
    by_cases h1 : CoverAny P₁ d
    · rw [ite_eq_left h1, ite_eq_left (coverAny_monoP hsub h1)]
    · rw [ite_eq_right h1]; split_ifs <;> simp
  monoD := fun P d₁ d₂ hle => by
    unfold FCov SCov
    refine tsub_le_tsub_left (mul_le_mul' ?_ (pow_le_pow_left' (tsub_le_tsub_left (price_mono _ _ hle) 1) r)) 1
    by_cases h1 : CoverAny P d₁
    · rw [ite_eq_left h1, ite_eq_left (coverAny_monoD hle h1)]
    · rw [ite_eq_right h1]; split_ifs <;> simp
  le_one := fun _ _ => tsub_le_self

theorem FCov_h1 (r : ℕ) (P : List PV) (d : Multiset View) : FCov r P d ≤ FCov (r + 1) P d := by
  unfold FCov SCov
  refine tsub_le_tsub_left (mul_le_mul_right ?_ _) 1
  rw [pow_succ']; exact mul_le_of_le_one_left' tsub_le_self

theorem FCov_h2 (r : ℕ) (q : Pair) (P : List PV) (d : Multiset View) :
    landing * (freshAvg Finset.univ fun v => FCov r ((q, v) :: P) d) + (1 - landing) * FCov r P d ≤
      FCov (r + 1) P d := by
  set u := (1 - price d) ^ r with hu
  have hu1 : u ≤ 1 := pow_le_one' tsub_le_self r
  by_cases hcov : CoverAny P d
  · have h1 : ∀ v, FCov r ((q, v) :: P) d = 1 := fun v => by
      unfold FCov SCov; rw [ite_eq_left (coverAny_monoP (fun x hx => List.mem_cons_of_mem _ hx) hcov), zero_mul, tsub_zero]
    have hP1 : FCov r P d = 1 := by unfold FCov SCov; rw [ite_eq_left hcov, zero_mul, tsub_zero]
    have hP2 : FCov (r + 1) P d = 1 := by unfold FCov SCov; rw [ite_eq_left hcov, zero_mul, tsub_zero]
    simp only [h1, freshAvg_const _ Finset.univ_nonempty, hP1, hP2, mul_one,
      add_tsub_cancel_of_le ForsPrice.landing_le_one, le_refl]
  · have hpt : ∀ v, FCov r ((q, v) :: P) d = (1 - u) + witness v d * u := fun v => by
      unfold FCov SCov witness
      by_cases hv : CoverAll v d
      · rw [ite_eq_left ⟨(q, v), List.mem_cons_self .., hv⟩, zero_mul, tsub_zero, ite_eq_left hv, one_mul,
          tsub_add_cancel_of_le hu1]
      · have hnc : ¬CoverAny ((q, v) :: P) d := by
          rintro ⟨pv, hpv, hcp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
          · exact hv hcp
          · exact hcov ⟨pv, hpv', hcp⟩
        rw [ite_eq_right hnc, one_mul, ite_eq_right hv, zero_mul, add_zero]
    have hF0 : FCov r P d = 1 - u := by unfold FCov SCov; rw [ite_eq_right hcov, one_mul]
    have hF1 : FCov (r + 1) P d = 1 - (1 - price d) * u := by
      unfold FCov SCov; rw [ite_eq_right hcov, one_mul, hu, pow_succ']
    simp_rw [hpt, mul_comm (witness _ d) u]
    rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty, freshAvg_mul, hF0, hF1]
    have hmul : landing * ((1 - u) + u * freshAvg Finset.univ fun v => witness v d) + (1 - landing) * (1 - u) =
        (1 - u) + price d * u := by
      unfold price
      calc _ = (landing + (1 - landing)) * (1 - u) + (landing * freshAvg Finset.univ fun v => witness v d) * u := by ring
        _ = (1 - u) + (landing * freshAvg Finset.univ fun v => witness v d) * u := by
            rw [add_tsub_cancel_of_le ForsPrice.landing_le_one, one_mul]
    rw [hmul]
    have hp1 : price d ≤ 1 := (price_le_landing d).trans ForsPrice.landing_le_one
    have heq : (1 - u) + price d * u = 1 - (1 - price d) * u := by
      refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self hu1)) ?_
      calc (1 - u) + price d * u + (1 - price d) * u = (1 - u) + (price d + (1 - price d)) * u := by ring
        _ = (1 - u) + u := by rw [add_tsub_cancel_of_le hp1, one_mul]
        _ = 1 := tsub_add_cancel_of_le hu1
    rw [heq]

theorem FCov_h3 (r : ℕ) (q : Pair) (P : List PV) (d : Multiset View) :
    landing * ((freshAvg Finset.univ fun v => FCov r ((q, v) :: P) d) - FCov r P d) ≤ price d := by
  set u := (1 - price d) ^ r with hu
  have hu1 : u ≤ 1 := pow_le_one' tsub_le_self r
  by_cases hcov : CoverAny P d
  · have h1 : ∀ v, FCov r ((q, v) :: P) d = 1 := fun v => by
      unfold FCov SCov; rw [ite_eq_left (coverAny_monoP (fun x hx => List.mem_cons_of_mem _ hx) hcov), zero_mul, tsub_zero]
    have hP1 : FCov r P d = 1 := by unfold FCov SCov; rw [ite_eq_left hcov, zero_mul, tsub_zero]
    simp only [h1, freshAvg_const _ Finset.univ_nonempty, hP1, tsub_self, mul_zero]; exact bot_le
  · have hpt : ∀ v, FCov r ((q, v) :: P) d = (1 - u) + witness v d * u := fun v => by
      unfold FCov SCov witness
      by_cases hv : CoverAll v d
      · rw [ite_eq_left ⟨(q, v), List.mem_cons_self .., hv⟩, zero_mul, tsub_zero, ite_eq_left hv, one_mul,
          tsub_add_cancel_of_le hu1]
      · have hnc : ¬CoverAny ((q, v) :: P) d := by
          rintro ⟨pv, hpv, hcp⟩; rcases List.mem_cons.1 hpv with rfl | hpv'
          · exact hv hcp
          · exact hcov ⟨pv, hpv', hcp⟩
        rw [ite_eq_right hnc, one_mul, ite_eq_right hv, zero_mul, add_zero]
    have hF0 : FCov r P d = 1 - u := by unfold FCov SCov; rw [ite_eq_right hcov, one_mul]
    simp_rw [hpt, mul_comm (witness _ d) u]
    rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty, freshAvg_mul, hF0]
    rw [ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    calc landing * (u * freshAvg Finset.univ fun v => witness v d) = price d * u := by unfold price; ring
      _ ≤ price d * 1 := mul_le_mul_right hu1 _
      _ = price d := mul_one _

theorem gNew_monoFin {B_min : ℝ≥0∞} (hB : B_min ≠ ⊤) : MonoFin (gNew B_min) :=
  ⟨fun _ _ hle => add_le_add (price_mono _ _ hle) (mul_le_mul_left (priceNear_mono hle) _),
   fun d => ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
     ((price_le_landing d).trans ForsPrice.landing_le_one),
     ENNReal.mul_ne_top (priceNear_ne_top d)
       (ENNReal.div_ne_top hB (by simp))⟩⟩

theorem hExtraRate_monoFin (x Lmax : ℕ) {s_cap B_min : ℝ≥0∞} (covCap : ℝ≥0∞)
    (hs : s_cap ≠ ⊤) (hB : B_min ≠ ⊤) :
    MonoFin (hExtraRate x Lmax s_cap B_min covCap) := by
  refine ⟨fun d₁ d₂ hle => ?_, fun d => ?_⟩
  · unfold hExtraRate
    refine max_le_max (tsub_le_tsub ?_ ?_) (tsub_le_tsub ?_ le_rfl)
    · refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right (priceNear_mono hle) _)) le_rfl) le_rfl
    · exact mul_le_mul_right (bellmanA_mono_u 0 x (tsub_le_tsub_left (price_mono _ _ hle) 1)) _
    · exact add_le_add le_rfl (mul_le_mul_right (priceNear_mono hle) _)
  · unfold hExtraRate
    have hnu : ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top nu_le_one
    have hidx : idxRate ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
    have hcc : cCoinDet x Lmax ≠ ⊤ := by
      unfold cCoinDet
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hnu (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)⟩),
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hnu⟩
    have hinv : ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
    have hdc : deltaCap B_min ≠ ⊤ := ENNReal.div_ne_top hB (by simp)
    have hbase : ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
        (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hidx, hcc⟩, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hnu⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinv) (priceNear_ne_top d)⟩
    exact max_ne_top
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hbase, hs⟩,
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top hdc⟩) tsub_le_self)
      (ne_top_of_le_ne_top hbase tsub_le_self)

/-! ### Section 2: Bellman numeric parameters and single-step algebra helpers -/

theorem BellmanParams.hx1 {x : ℕ} {s_cap B_min : ℝ≥0∞} (hp : BellmanParams x s_cap B_min) :
    (x : ℝ) < spaceReal := by
  have : (0 : ℝ) ≤ x := Nat.cast_nonneg _; linarith [hp.hx]

theorem BellmanParams.Bmin_le_budget {x : ℕ} {s_cap B_min : ℝ≥0∞} (hp : BellmanParams x s_cap B_min) :
    B_min ≤ budget 0 x :=
  hp.hBmin.trans (mul_le_of_le_one_left' tsub_le_self)

theorem BellmanParams.Bmin_le_one {x : ℕ} {s_cap B_min : ℝ≥0∞} (hp : BellmanParams x s_cap B_min) :
    B_min ≤ 1 :=
  hp.Bmin_le_budget.trans (budget_le_one 0 x (by simpa using hp.hx1))

theorem BellmanParams.sCap_le_Bmin {x : ℕ} {s_cap B_min : ℝ≥0∞} (hp : BellmanParams x s_cap B_min) :
    s_cap ≤ B_min := by
  have h1 : (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ 1 :=
    mul_le_one' (mul_le_one' (by norm_num) tsub_le_self) (probeFactor_le_one x hp.hx1)
  exact le_self_add.trans (hp.hsCap_isA.trans (mul_le_of_le_one_left' h1))

theorem one_sub_probeFactor_le {p x : ℕ} (hpx : p ≤ x) (hx : (2 * x : ℝ) < spaceReal) :
    1 - probeFactor p ≤ 2 * ν := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hp_le : (p : ℝ) ≤ x := by exact_mod_cast hpx
  have hpos_p : (0 : ℝ) < spaceReal - p := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  have hle_half : spaceReal / 2 ≤ spaceReal - p := by linarith
  have hdiv : 1 / (spaceReal - p) ≤ 2 / spaceReal := by
    rw [div_le_div_iff₀ hpos_p hsp]; linarith
  have h1 : (1 : ℝ≥0∞) - probeFactor p = ENNReal.ofReal (1 / (spaceReal - p)) := by
    unfold probeFactor
    have hle1 : 1 / (spaceReal - p) ≤ 1 := by
      have hgt1 : (1 : ℝ) < spaceReal - p := by
        have h1 : (1 : ℝ) ≤ spaceReal / 2 := by
          unfold spaceReal
          have : (2 : ℕ) ≤ 2 ^ digestBits := by
            have hd : digestBits = 144 := by unfold digestBits; have h := Params.code; omega
            rw [hd]; norm_num
          have h2 : (2 : ℝ) ≤ (2 ^ digestBits : ℕ) := by exact_mod_cast this
          have h2' : (2 : ℝ) ≤ (2 : ℝ) ^ digestBits := by simpa using h2
          linarith
        linarith
      rw [div_le_one hpos_p]; linarith
    refine (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_).symm
    rw [← ENNReal.ofReal_add (by positivity) (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  rw [h1, nu_eq_one_div_space]
  have h2 : (2 : ℝ≥0∞) * (1 / space) = ENNReal.ofReal (2 / spaceReal) := by
    rw [ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_ofNat]
    unfold space spaceReal
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_one_div]
  rw [h2]
  exact ENNReal.ofReal_le_ofReal hdiv

theorem one_sub_mul_le_add {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by
  refine tsub_le_iff_right.2 ?_
  calc (1 : ℝ≥0∞) = (1 - a) + a := (tsub_add_cancel_of_le ha).symm
    _ = (1 - a) + a * ((1 - b) + b) := by rw [tsub_add_cancel_of_le hb, mul_one]
    _ ≤ (1 - a) + (1 * (1 - b) + a * b) := by
        rw [mul_add]; exact add_le_add le_rfl (add_le_add (mul_le_mul_left ha _) le_rfl)
    _ = ((1 - a) + (1 - b)) + a * b := by ring

/-- Pointwise survival step for `IsA` / `IsB` / `other` when `¬K.Armed s`:
if `E[W_next] ≥ facW * W_s` and `E[W_unarmed_next] ≥ facU * W_s`, and `facW - facA ≥ gap * ν`
with `s_cap + (1 - facU)/ν * D_max ≤ gap * B_min`, then
`W_s * (SOnlyA p (r+1) + SDelta (r+1)) ≤ E[W_next] * SOnlyA p' r + E[W_unarmed_next] * SDelta r`! -/
theorem survival_step_unarmed_cap {s_cap B_min : ℝ≥0∞} {x p p' r : ℕ}
    (hbp : BellmanParams x s_cap B_min) (hle : p + r + 1 ≤ x)
    (hp' : p' = p + 1 ∨ p' = p)
    {W_s W_m W_u facW facU facA gap : ℝ≥0∞}
    (hWm : facW * W_s ≤ W_m) (hWu : facU * W_s ≤ W_u)
    (_hfacW1 : facW ≤ 1) (hfacU1 : facU ≤ 1)
    (hA_step : ∀ u, bellmanA p (r + 1) u ≤ facA * bellmanA p' r u)
    (hgap_fac : facA + gap * ν ≤ facW)
    (hgap_cap : s_cap * ν + (1 - facU) * deltaCap B_min ≤ gap * B_min * ν)
    (P : List PV) (d : Multiset View) :
    W_s * SBellmanU s_cap B_min p (r + 1) P d ≤
      W_m * SOnlyA p' r P d + W_u * SDelta s_cap B_min r P d := by
  unfold SBellmanU SOnlyA SDelta
  by_cases hnear : NearAny P d
  · simp only [hnear, ite_true, zero_mul, add_zero, mul_zero]
    calc W_s * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p (r + 1) (1 - price d))
        ≤ W_s * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * (facA * bellmanA p' r (1 - price d))) :=
          mul_le_mul_right (mul_le_mul_right (hA_step _) _) _
      _ = (facA * W_s) * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p' r (1 - price d)) := by ring
      _ ≤ W_m * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p' r (1 - price d)) :=
          mul_le_mul_left ((mul_le_mul_left (le_self_add.trans hgap_fac) _).trans hWm) _
  · have hncov : ¬CoverAny P d := fun hc => hnear (let ⟨pv, hpv, h⟩ := hc; ⟨pv, hpv, nearAll_of_coverAll h⟩)
    simp only [hnear, hncov, ite_false, one_mul]
    set A1 := bellmanA p (r + 1) (1 - price d)
    set A0 := bellmanA p' r (1 - price d)
    set D1 := bellmanDelta s_cap B_min (r + 1) (price d) (priceNear d)
    set D0 := bellmanDelta s_cap B_min r (price d) (priceNear d)
    by_cases hD0 : D1 = 0
    · rw [hD0, add_zero]
      calc W_s * A1 ≤ W_s * (facA * A0) := mul_le_mul_right (hA_step _) _
        _ = (facA * W_s) * A0 := by ring
        _ ≤ W_m * A0 := mul_le_mul_left ((mul_le_mul_left (le_self_add.trans hgap_fac) _).trans hWm) _
        _ ≤ W_m * A0 + W_u * D0 := le_self_add
    · have hA0_ge : B_min ≤ A0 := by
        have h2 := budget_zero_le_bellmanA_of_delta_ne_zero s_cap B_min (price d) (priceNear d) hle hbp.hx1 hD0
        rcases hp' with rfl | rfl
        · exact hbp.Bmin_le_budget.trans h2.1
        · exact hbp.Bmin_le_budget.trans h2.2
      have hD0_cap : D0 ≤ deltaCap B_min :=
        bellmanDelta_le_wots_cap s_cap B_min _ _ neighborBound_succ_mul_nu_le_one r
      have hD_step : D1 ≤ facU * D0 + (s_cap * ν + (1 - facU) * deltaCap B_min) := by
        calc D1 ≤ D0 + s_cap * ν := bellmanDelta_step_le_cap s_cap B_min r _ _
          _ = (facU + (1 - facU)) * D0 + s_cap * ν := by rw [add_tsub_cancel_of_le hfacU1, one_mul]
          _ = facU * D0 + (s_cap * ν + (1 - facU) * D0) := by ring
          _ ≤ facU * D0 + (s_cap * ν + (1 - facU) * deltaCap B_min) :=
              add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hD0_cap _))
      calc W_s * (A1 + D1)
          ≤ W_s * (facA * A0 + (facU * D0 + gap * B_min * ν)) :=
            mul_le_mul_right (add_le_add (hA_step _) (hD_step.trans (add_le_add le_rfl hgap_cap))) _
        _ ≤ W_s * (facA * A0 + (facU * D0 + gap * A0 * ν)) :=
            mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl
              (mul_le_mul_left (mul_le_mul_right hA0_ge _) _))) _
        _ = ((facA + gap * ν) * W_s) * A0 + (facU * W_s) * D0 := by ring
        _ ≤ W_m * A0 + W_u * D0 :=
            add_le_add (mul_le_mul_left ((mul_le_mul_left hgap_fac _).trans hWm) _) (mul_le_mul_left hWu _)

theorem probeFactor_add_nu_le_one (p : ℕ) (hp : (p : ℝ) < spaceReal) :
    probeFactor p + ν ≤ 1 := by
  calc probeFactor p + ν ≤ (1 - 1 / space) + 1 / space := by
        rw [nu_eq_one_div_space]; exact add_le_add (HiddenDebt.probeFactor_le_fresh p hp) le_rfl
    _ = 1 := tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)

/-- Pointwise survival step for `IsEnc` when `¬K.Armed s`! -/
theorem survival_step_unarmed_enc {s_cap B_min : ℝ≥0∞} {x p r : ℕ}
    (hbp : BellmanParams x s_cap B_min) (hle : p + r + 1 ≤ x)
    {W_s W_m W_u : ℝ≥0∞}
    (hWm : (1 - 1 / space) * W_s ≤ W_m)
    (hWu : (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * W_s ≤ W_u)
    (P : List PV) (d : Multiset View) :
    W_s * SBellmanU s_cap B_min p (r + 1) P d ≤
      W_m * SOnlyA (p + 1) r P d + W_u * SDelta s_cap B_min r P d := by
  have hb : (p + r + 1 : ℝ) < spaceReal := by
    have : ((p + r + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle
    push_cast at this; linarith [hbp.hx1]
  have hp1 : (p : ℝ) + 1 < spaceReal := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p (by linarith)
  unfold SBellmanU SOnlyA SDelta
  by_cases hnear : NearAny P d
  · simp only [hnear, ite_true, zero_mul, add_zero, mul_zero]
    calc W_s * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p (r + 1) (1 - price d))
        ≤ W_s * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) *
            (probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r (1 - price d))) :=
          mul_le_mul_right (mul_le_mul_right (bellmanA_probe p r _ hb) _) _
      _ ≤ ((1 - 1 / space) * W_s) * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA (p + 1) r (1 - price d)) := by
          have hsq : probeFactor p * (1 - 1 / space) ≤ 1 - 1 / space := mul_le_of_le_one_left' hpf1
          calc _ = (probeFactor p * (1 - 1 / space) * W_s) *
                ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA (p + 1) r (1 - price d)) := by ring
            _ ≤ _ := mul_le_mul_left (mul_le_mul_left hsq _) _
      _ ≤ W_m * ((if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA (p + 1) r (1 - price d)) :=
          mul_le_mul_left hWm _
  · have hncov : ¬CoverAny P d := fun hc => hnear (let ⟨pv, hpv, h⟩ := hc; ⟨pv, hpv, nearAll_of_coverAll h⟩)
    simp only [hnear, hncov, ite_false, one_mul]
    set A1 := bellmanA p (r + 1) (1 - price d)
    set A0 := bellmanA (p + 1) r (1 - price d)
    set D1 := bellmanDelta s_cap B_min (r + 1) (price d) (priceNear d)
    set D0 := bellmanDelta s_cap B_min r (price d) (priceNear d)
    by_cases hD0 : D1 = 0
    · rw [hD0, add_zero]
      calc W_s * A1 ≤ W_s * (probeFactor p * (1 - 1 / space) * A0) :=
            mul_le_mul_right (bellmanA_probe p r _ hb) _
        _ ≤ ((1 - 1 / space) * W_s) * A0 := by
            have hsq : probeFactor p * (1 - 1 / space) ≤ 1 - 1 / space := mul_le_of_le_one_left' hpf1
            calc _ = (probeFactor p * (1 - 1 / space) * W_s) * A0 := by ring
              _ ≤ _ := mul_le_mul_left (mul_le_mul_left hsq _) _
        _ ≤ W_m * A0 := mul_le_mul_left hWm _
        _ ≤ W_m * A0 + W_u * D0 := le_self_add
    · have hA0_ge : budget 0 x ≤ A0 :=
        (budget_zero_le_bellmanA_of_delta_ne_zero s_cap B_min (price d) (priceNear d) hle hbp.hx1 hD0).1
      have hB_le : B_min ≤ (1 - 1 / space) * A0 := by
        rw [← nu_eq_one_div_space]
        exact hbp.hBmin.trans (mul_le_mul_right hA0_ge _)
      have hsplit : probeFactor p * (1 - 1 / space) + (1 - 1 / space) * ν ≤ 1 - 1 / space := by
        calc probeFactor p * (1 - 1 / space) + (1 - 1 / space) * ν
            = (probeFactor p + ν) * (1 - 1 / space) := by ring
          _ ≤ 1 * (1 - 1 / space) := mul_le_mul_left (probeFactor_add_nu_le_one p (by linarith)) _
          _ = 1 - 1 / space := one_mul _
      calc W_s * (A1 + D1)
          ≤ W_s * (probeFactor p * (1 - 1 / space) * A0 +
              (B_min * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * D0)) :=
            mul_le_mul_right (add_le_add (bellmanA_probe p r _ hb)
              (bellmanDelta_step_le_enc s_cap B_min r _ _)) _
        _ ≤ W_s * (probeFactor p * (1 - 1 / space) * A0 +
              (((1 - 1 / space) * A0) * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * D0)) :=
            mul_le_mul_right (add_le_add le_rfl (add_le_add (mul_le_mul_left hB_le _) le_rfl)) _
        _ = ((probeFactor p * (1 - 1 / space) + (1 - 1 / space) * ν) * W_s) * A0 +
              ((1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * W_s) * D0 := by ring
        _ ≤ ((1 - 1 / space) * W_s) * A0 + ((1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * W_s) * D0 :=
              add_le_add (mul_le_mul_left (mul_le_mul_left hsplit _) _) le_rfl
        _ ≤ W_m * A0 + W_u * D0 := add_le_add (mul_le_mul_left hWm _) (mul_le_mul_left hWu _)

/-- Pointwise survival step for an unarmed `IsFleafIn` query (when `W_s ≥ wMinOf x`):
releases enough survival from `SOnlyA` + `hExtraRate` + `FCov` to pay `baseCoefU` (non-fail part) + `SDelta`! -/
theorem survival_step_unarmed_fleaf {s_cap B_min covCap : ℝ≥0∞} {x Lmax p r : ℕ}
    (hbp : BellmanParams x s_cap B_min) (hle : p + r + 1 ≤ x)
    {W_s W_m : ℝ≥0∞} (hWs1 : W_s ≤ 1) (hWmin : wMinOf x ≤ W_s)
    (hWm : probeFactor p * W_s ≤ W_m)
    (P : List PV) (d : Multiset View) :
    W_s * SBellmanU s_cap B_min p (r + 1) P d +
      ν * ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
        (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d) ≤
      W_m * SBellmanU s_cap B_min (p + 1) r P d +
        ν * hExtraRate x Lmax s_cap B_min covCap d + ν * covCap * FCov r P d := by
  set LHS_r : ℝ≥0∞ := (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
    (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d
  by_cases hcov : CoverAny P d
  · have hnear : NearAny P d := by
      obtain ⟨pv, hmem, hc⟩ := hcov
      exact ⟨pv, hmem, ⟨0, Params.forsTrees_pos⟩, fun κ _ => hc κ⟩
    have hSB0 : SBellmanU s_cap B_min p (r + 1) P d = 0 := by
      unfold SBellmanU SOnlyA SDelta
      rw [ite_eq_left hcov, ite_eq_left hnear, zero_mul, zero_mul, add_zero]
    have hFC1 : FCov r P d = 1 := by unfold FCov SCov; rw [ite_eq_left hcov, zero_mul, tsub_zero]
    rw [hSB0, mul_zero, zero_add, hFC1, mul_one]
    have hrate_cov : LHS_r ≤ covCap + hExtraRate x Lmax s_cap B_min covCap d := by
      refine le_add_tsub.trans (add_le_add le_rfl ?_)
      unfold hExtraRate; exact le_max_right _ _
    calc ν * LHS_r
        ≤ ν * (covCap + hExtraRate x Lmax s_cap B_min covCap d) := mul_le_mul_right hrate_cov _
      _ = ν * hExtraRate x Lmax s_cap B_min covCap d + ν * covCap := by ring
      _ ≤ W_m * SBellmanU s_cap B_min (p + 1) r P d +
            ν * hExtraRate x Lmax s_cap B_min covCap d + ν * covCap := by
            rw [add_assoc]; exact le_add_self
  have hb : (p + r + 1 : ℝ) < spaceReal := by
    have : ((p + r + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hle
    push_cast at this; linarith [hbp.hx1]
  have hpx : p ≤ x := by omega
  have hpf_le : probeFactor x ≤ probeFactor p := probeFactor_anti hpx hbp.hx1
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p (by
    have hp_le : (p : ℝ) ≤ x := by exact_mod_cast hpx
    linarith [hbp.hx1])
  -- Bound `W_s * SDelta (r+1)` in terms of `W_m * SDelta r` + `ν * (s_cap + 2 * deltaCap)`
  have hD_le : W_s * SDelta s_cap B_min (r + 1) P d ≤
      W_m * SDelta s_cap B_min r P d + ν * (s_cap + 2 * deltaCap B_min) := by
    unfold SDelta
    by_cases hnear : NearAny P d
    · rw [ite_eq_left hnear, zero_mul, mul_zero]; exact bot_le
    · rw [ite_eq_right hnear, one_mul, one_mul]
      set D0 := bellmanDelta s_cap B_min r (price d) (priceNear d)
      have hDcap : D0 ≤ deltaCap B_min :=
        bellmanDelta_le_wots_cap s_cap B_min _ _ neighborBound_succ_mul_nu_le_one r
      have h1pf : 1 - probeFactor p ≤ 2 * ν := one_sub_probeFactor_le hpx hbp.hx
      calc W_s * bellmanDelta s_cap B_min (r + 1) (price d) (priceNear d)
          ≤ W_s * (D0 + s_cap * ν) := mul_le_mul_right (bellmanDelta_step_le_cap s_cap B_min r _ _) _
        _ = W_s * ((probeFactor p + (1 - probeFactor p)) * D0 + s_cap * ν) := by
            rw [add_tsub_cancel_of_le hpf1, one_mul]
        _ = (probeFactor p * W_s) * D0 + W_s * (s_cap * ν + (1 - probeFactor p) * D0) := by ring
        _ ≤ W_m * D0 + 1 * (s_cap * ν + (2 * ν) * deltaCap B_min) :=
            add_le_add (mul_le_mul_left hWm _) (mul_le_mul' hWs1 (add_le_add le_rfl (mul_le_mul' h1pf hDcap)))
        _ = W_m * D0 + ν * (s_cap + 2 * deltaCap B_min) := by ring
  -- Bound `cBase + (x/2^a)*priceNear + s_cap + 2*deltaCap` using `hExtraRate` + `wMin*probeFactor x*bellmanA 0 x`
  have hrate_split : LHS_r + (s_cap + 2 * deltaCap B_min) ≤
      wMinOf x * probeFactor x * bellmanA 0 x (1 - price d) + hExtraRate x Lmax s_cap B_min covCap d := by
    refine le_trans ?_ (add_le_add le_rfl (show _ ≤ hExtraRate x Lmax s_cap B_min covCap d from le_max_left _ _))
    have heq : LHS_r + (s_cap + 2 * deltaCap B_min) =
        ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
          (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d + s_cap + 2 * deltaCap B_min) := by
      dsimp only [LHS_r]; ring
    rw [heq]
    exact le_add_tsub
  -- Compare `wMinOf x * probeFactor x * bellmanA 0 x (1 - price d)` against `SOnlyA (p+1) r` (since `¬CoverAny P d`)
  have hA_split : W_s * SOnlyA p (r + 1) P d +
      ν * (wMinOf x * probeFactor x * bellmanA 0 x (1 - price d)) ≤
      W_m * SOnlyA (p + 1) r P d + ν * covCap * FCov r P d := by
    have hS1 : SOnlyA p (r + 1) P d = bellmanA p (r + 1) (1 - price d) := by
      unfold SOnlyA; rw [ite_eq_right hcov, one_mul]
    have hS0 : SOnlyA (p + 1) r P d = bellmanA (p + 1) r (1 - price d) := by
      unfold SOnlyA; rw [ite_eq_right hcov, one_mul]
    rw [hS1, hS0]
    have hA_mono : bellmanA 0 x (1 - price d) ≤ bellmanA (p + 1) r (1 - price d) := by
      unfold bellmanA
      refine min_le_min (budget_zero_le_budget_of_add_le (by omega) hbp.hx1) ?_
      exact pow_le_pow_of_le_one bot_le tsub_le_self (by omega)
    have hstep : bellmanA p (r + 1) (1 - price d) ≤
        probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r (1 - price d) :=
      bellmanA_probe p r (1 - price d) hb
    calc W_s * bellmanA p (r + 1) (1 - price d) +
          ν * (wMinOf x * probeFactor x * bellmanA 0 x (1 - price d))
        ≤ W_s * (probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r (1 - price d)) +
          ν * (W_s * probeFactor p * bellmanA (p + 1) r (1 - price d)) :=
          add_le_add (mul_le_mul_right hstep _)
            (mul_le_mul_right (mul_le_mul' (mul_le_mul' hWmin hpf_le) hA_mono) _)
      _ = (probeFactor p * W_s) * ((1 - 1 / space) + ν) * bellmanA (p + 1) r (1 - price d) := by ring
      _ = (probeFactor p * W_s) * bellmanA (p + 1) r (1 - price d) := by
          rw [nu_eq_one_div_space, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one), mul_one]
      _ ≤ W_m * bellmanA (p + 1) r (1 - price d) := mul_le_mul_left hWm _
      _ ≤ W_m * bellmanA (p + 1) r (1 - price d) + ν * covCap * FCov r P d := le_self_add
  unfold SBellmanU
  calc W_s * (SOnlyA p (r + 1) P d + SDelta s_cap B_min (r + 1) P d) + ν * LHS_r
      = W_s * SOnlyA p (r + 1) P d + W_s * SDelta s_cap B_min (r + 1) P d + ν * LHS_r := by ring
    _ ≤ W_s * SOnlyA p (r + 1) P d + (W_m * SDelta s_cap B_min r P d + ν * (s_cap + 2 * deltaCap B_min)) +
          ν * LHS_r := add_le_add (add_le_add le_rfl hD_le) le_rfl
    _ = W_s * SOnlyA p (r + 1) P d + ν * (LHS_r + (s_cap + 2 * deltaCap B_min)) +
          W_m * SDelta s_cap B_min r P d := by ring
    _ ≤ W_s * SOnlyA p (r + 1) P d +
          ν * (wMinOf x * probeFactor x * bellmanA 0 x (1 - price d) + hExtraRate x Lmax s_cap B_min covCap d) +
          W_m * SDelta s_cap B_min r P d := add_le_add (add_le_add le_rfl (mul_le_mul_right hrate_split _)) le_rfl
    _ = (W_s * SOnlyA p (r + 1) P d + ν * (wMinOf x * probeFactor x * bellmanA 0 x (1 - price d))) +
          W_m * SDelta s_cap B_min r P d + ν * hExtraRate x Lmax s_cap B_min covCap d := by ring
    _ ≤ (W_m * SOnlyA (p + 1) r P d + ν * covCap * FCov r P d) +
          W_m * SDelta s_cap B_min r P d + ν * hExtraRate x Lmax s_cap B_min covCap d :=
        add_le_add (add_le_add hA_split le_rfl) le_rfl
    _ = W_m * (SOnlyA (p + 1) r P d + SDelta s_cap B_min r P d) +
          ν * hExtraRate x Lmax s_cap B_min covCap d + ν * covCap * FCov r P d := by ring

/-! ### Section 3: Sign-call preservation (`CalmB`) of `coreWeightB`, `Armed`, `CoreLB`, `JointDebtBound` -/

section SignCoreWeightB

variable (K : Ctx) (data : PublicData) {A : Type}
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- Every coordinate in the revealed list of any `interp` output is known in the output state. -/
theorem interp_revealed_known {α : Type} (comp : OracleComp CostSpec α) :
    ∀ budget (s : State) (out : Run HashInput Coordinate α × State),
      out ∈ support (interp K.tg K.initial model comp budget s) →
      ∀ c ∈ out.1.2.1, out.2.known c ≠ none := by
  induction comp using OracleComp.inductionOn with
  | pure a =>
      intro budget s out hout c hc
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; cases hc
  | query_bind input next ih =>
      intro budget s out hout c hc
      rw [interp_query_bind] at hout
      split_ifs at hout
      · rw [support_bind] at hout
        obtain ⟨res, hres, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o2, ho2, rfl⟩ := hout
        have hext := interp_extends K.tg K.initial model (next res.1) (budget - sourceCost input) res.2 o2 ho2
        rcases List.mem_append.1 hc with h1 | h2
        · rcases input with ((draw | (q | c0)) | ticks)
          · cases h1
          · cases h1
          · rw [List.mem_singleton.1 h1]
            simp only [costStep] at hres
            change res ∈ support (sampleCoordinate c0 s) at hres
            cases hk : s.known c0 with
            | some v =>
                rw [sampleCoordinate_known c0 s v hk, support_pure, Set.mem_singleton_iff] at hres
                subst hres; rw [hext.2.1 c0 v hk]; simp
            | none =>
                rw [sampleCoordinate_unknown c0 s hk, support_map] at hres
                obtain ⟨v, _, rfl⟩ := hres
                rw [hext.2.1 c0 v (expose_known_self s c0 v)]; simp
          · cases h1
        · exact ih res.1 (budget - sourceCost input) res.2 o2 ho2 c h2
      · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout; cases hc

theorem calmB_of_keeps {F_arm : Set FIn} {m p x r : ℕ} {α : Type} {comp : OracleComp CostSpec α}
    (hk : Keeps K.tg K.initial model comp) :
    CalmB K model F_arm m p x r comp := by
  intro budget s hprep
  refine ⟨fun out hout => ?_, ?_⟩
  · have hst := hk budget s hprep out hout
    refine ⟨by rw [hst], by rw [hst]; exact hprep, fun c => by rw [hst], by rw [hst],
      fun h => by rw [hst]; exact h, fun h => by rw [hst]; exact h⟩
  · calc ∑' out, Pr{let z ← interp K.tg K.initial model comp budget s}[z = out] * coreWeightB K out.2 F_arm r
        = ∑' out, Pr{let z ← interp K.tg K.initial model comp budget s}[z = out] * coreWeightB K s F_arm r := by
          refine tsum_congr fun out => ?_
          by_cases hout : out ∈ support (interp K.tg K.initial model comp budget s)
          · rw [hk budget s hprep out hout]
          · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
      _ = coreWeightB K s F_arm r := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

theorem calmB_pure {F_arm : Set FIn} {m p x r : ℕ} {α : Type} (a : α) :
    CalmB K model F_arm m p x r (pure a) :=
  calmB_of_keeps K model (keeps_pure K.tg K.initial model a)

theorem calmB_tick {F_arm : Set FIn} {m p x r : ℕ} (n : ℕ) :
    CalmB K model F_arm m p x r (HiddenCost.tick n) :=
  calmB_of_keeps K model (keeps_tick K.tg K.initial model n)

theorem calmB_bind {F_arm : Set FIn} {m p x r : ℕ} {α β : Type} {c : OracleComp CostSpec α}
    {f : α → OracleComp CostSpec β} (hc : CalmB K model F_arm m p x r c)
    (hf : ∀ a, CalmB K model F_arm m p x r (f a)) : CalmB K model F_arm m p x r (c >>= f) := by
  intro budget s hprep
  obtain ⟨hc_sup, hc_mean⟩ := hc budget s hprep
  refine ⟨fun out hout => ?_, ?_⟩
  · rw [interp_bind, support_bind] at hout
    obtain ⟨o1, ho1, hout⟩ := Set.mem_iUnion₂.1 hout
    obtain ⟨harm1, hprep1, hdeb1, hgu1, hlb1, hjb1⟩ := hc_sup o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none _ _ _ _ _ o1 hres, support_pure, Set.mem_singleton_iff] at hout
        subst hout; exact ⟨harm1, hprep1, hdeb1, hgu1, hlb1, hjb1⟩
    | some a =>
        rw [interpThen_some _ _ _ _ _ o1 a hres, support_map] at hout
        obtain ⟨o2, ho2, rfl⟩ := hout
        obtain ⟨harm2, hprep2, hdeb2, hgu2, hlb2, hjb2⟩ :=
          (hf a (budget - traceCost o1.1.2.2.1) o1.2 hprep1).1 o2 ho2
        exact ⟨harm2.trans harm1, hprep2, fun c' => (hdeb2 c').trans (hdeb1 c'), hgu2.trans hgu1,
          fun h => hlb2 (hlb1 h), fun h => hjb2 (hjb1 h)⟩
  · rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
    calc ∑' o1, Pr{let z ← interp K.tg K.initial model c budget s}[z = o1] *
          ∑' out, Pr{let z ← interpThen K.tg K.initial model f budget o1}[z = out] * coreWeightB K out.2 F_arm r
        = ∑' o1, Pr{let z ← interp K.tg K.initial model c budget s}[z = o1] * coreWeightB K o1.2 F_arm r := by
          refine tsum_congr fun o1 => ?_
          by_cases ho1 : o1 ∈ support (interp K.tg K.initial model c budget s)
          · obtain ⟨-, hprep1, -, -, -, -⟩ := hc_sup o1 ho1
            cases hres : o1.1.1 with
            | none =>
                rw [interpThen_none _ _ _ _ _ o1 hres, OracleComp.tsum_prEvent_pure_mul]
            | some a =>
                rw [interpThen_some _ _ _ _ _ o1 a hres, OracleComp.tsum_prEvent_map_mul]
                exact congrArg (Pr{let z ← interp K.tg K.initial model c budget s}[z = o1] * ·)
                  (hf a (budget - traceCost o1.1.2.2.1) o1.2 hprep1).2
          · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
      _ = coreWeightB K s F_arm r := hc_mean

theorem calmB_liftProb {F_arm : Set FIn} {m p x r : ℕ} {α : Type} (c : ProbComp α) :
    CalmB K model F_arm m p x r (liftM c : OracleComp CostSpec α) := by
  induction c using OracleComp.inductionOn with
  | pure a => rw [liftM_pure]; exact calmB_pure K model a
  | query_bind draw next ih =>
      rw [liftM_bind]
      refine calmB_bind K model ?_ ih
      intro budget s hprep
      have hdraw : interp K.tg K.initial model
            (liftM (liftM (OracleSpec.query draw) : ProbComp _) : OracleComp CostSpec _) budget s =
          (fun v => ((some v, [], [], []), s)) <$> (liftM (unifSpec.query draw) : ProbComp _) := by
        change interp K.tg K.initial model ((liftM (CostSpec.query (.inl (.inl draw)))) >>= pure) budget s = _
        rw [interp_draw]
        simp only [interp_pure, map_pure, bind_pure_comp]
      rw [hdraw]
      refine ⟨fun out hout => ?_, ?_⟩
      · rw [support_map] at hout; obtain ⟨_, _, rfl⟩ := hout
        exact ⟨Iff.rfl, hprep, fun _ => rfl, rfl, id, id⟩
      · rw [OracleComp.tsum_prEvent_map_mul]
        dsimp only
        rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

theorem calmB_reveal {F_arm : Set FIn} {m p x r : ℕ} (c : Coordinate) :
    CalmB K model F_arm m p x r (HiddenCost.reveal c) := by
  intro budget s hprep
  have hrev : interp K.tg K.initial model (HiddenCost.reveal c) budget s =
      (fun res => ((some res.1, [c], [], []), res.2)) <$> sampleCoordinate c s := by
    unfold HiddenCost.reveal
    change interp K.tg K.initial model (liftM (CostSpec.query (.inl (.inr (.inr c)))) >>= pure) budget s = _
    rw [interp_query_bind, ite_eq_left (by simp [sourceCost])]
    simp only [costStep, interp_pure, map_pure, bind_pure_comp]
    rfl
  rw [hrev]
  refine ⟨fun out hout => ?_, ?_⟩
  · rw [support_map] at hout; obtain ⟨res, hres, rfl⟩ := hout
    cases hc : s.known c with
    | some v =>
        rw [sampleCoordinate_known c s v hc, support_pure, Set.mem_singleton_iff] at hres
        subst hres
        exact ⟨Iff.rfl, hprep, fun _ => rfl, rfl, id, id⟩
    | none =>
        rw [sampleCoordinate_unknown c s hc, support_map] at hres
        obtain ⟨v, _, rfl⟩ := hres
        exact ⟨Iff.rfl, hprep, fun c' => debts_expose K.tg K.initial s c v c', rfl,
          coreLB_expose K c v hc, jointDebtBound_expose K c v⟩
  · rw [OracleComp.tsum_prEvent_map_mul]
    exact coreWeightB_sample_mean K s F_arm r c

theorem calmB_digestRead {F_arm : Set FIn} {m p x r : ℕ} (q : HashInput)
    (hq_msg : IsMsgInput q) (hq_parse : model.Plain q) (hq_kind : K.tg.kind q = .none) :
    CalmB K model F_arm m p x r (liftM (CostSpec.query (.inl (.inr (.inl q)))) : OracleComp CostSpec HashOutput) := by
  intro budget s hprep
  change (∀ out ∈ support (interp K.tg K.initial model (liftM (CostSpec.query (.inl (.inr (.inl q)))) >>= pure) budget s), _) ∧
    (∑' out, Pr{let z ← interp K.tg K.initial model (liftM (CostSpec.query (.inl (.inr (.inl q)))) >>= pure) budget s}[z = out] *
      coreWeightB K out.2 F_arm r) = _
  rw [interp_ordinary]
  split_ifs with hb
  · rw [ordinaryStep_plain _ _ _ _ hq_parse]
    simp only [interp_pure, map_pure, bind_pure_comp]
    cases hcx : s.cache q with
    | some u =>
        rw [readOutside_cached q s u hcx, map_pure]
        refine ⟨fun out hout => ?_, ?_⟩
        · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
          exact ⟨Iff.rfl, hprep, fun _ => rfl, rfl, id, id⟩
        · rw [OracleComp.tsum_prEvent_pure_mul]
    | none =>
        have hi : K.initial q = none := initial_none_of_fresh K.initial s hprep q hcx
        rw [readOutside_fresh q s hcx]
        refine ⟨fun out hout => ?_, ?_⟩
        · rw [support_map] at hout; obtain ⟨res, hres, rfl⟩ := hout
          rw [support_map] at hres; obtain ⟨u, _, rfl⟩ := hres
          exact ⟨(wots_store_digest K u hcx hi hq_msg).2.1,
            fun i o hio => (extends_store s q u hcx).1 i o (hprep i o hio),
            fun c' => debts_store_untargeted K.tg K.initial s q u hq_kind c', rfl,
            coreLB_store_digest K u hcx hi hq_msg hq_kind,
            jointDebtBound_store_digest K u hq_msg hq_kind⟩
        · rw [OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
          dsimp only
          simp_rw [coreWeightB_store_digest K _ F_arm r hcx hi hq_msg hq_kind]
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
  · refine ⟨fun out hout => ?_, ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨Iff.rfl, hprep, fun _ => rfl, rfl, id, id⟩
    · rw [OracleComp.tsum_prEvent_pure_mul]

theorem calmB_sequenceFin {F_arm : Set FIn} {m p x r : ℕ} {α : Type} :
    ∀ {n : ℕ} (cs : Fin n → OracleComp CostSpec α),
      (∀ i, CalmB K model F_arm m p x r (cs i)) → CalmB K model F_arm m p x r (sequenceFin cs)
  | 0, _, _ => calmB_pure K model _
  | _ + 1, cs, h => by
      rw [sequenceFin]
      exact calmB_bind K model (h 0) fun head =>
        calmB_bind K model (calmB_sequenceFin (fun i => cs i.succ) fun i => h i.succ) fun tail =>
          calmB_pure K model _

theorem calmB_sequenceDep {F_arm : Set FIn} {m p x r : ℕ} :
    ∀ {n : ℕ} {α : Fin n → Type} (cs : (i : Fin n) → OracleComp CostSpec (Option (α i))),
      (∀ i, CalmB K model F_arm m p x r (cs i)) → CalmB K model F_arm m p x r (sequenceDep cs)
  | 0, _, _, _ => calmB_pure K model _
  | _ + 1, _, cs, h => by
      unfold sequenceDep
      refine calmB_bind K model (h 0) fun head => ?_
      cases head with
      | none => exact calmB_pure K model none
      | some a =>
          refine calmB_bind K model (calmB_sequenceDep (fun i => cs i.succ) fun i => h i.succ) fun tail => ?_
          cases tail <;> exact calmB_pure K model _

theorem calmB_treeCostSource {F_arm : Set FIn} {m p x r : ℕ} (index : Index) (κ : FTree) (leaf : FLeaf) :
    CalmB K model F_arm m p x r (treeCostSource data index κ leaf) := by
  unfold treeCostSource
  exact calmB_bind K model (calmB_sequenceFin K model _ fun _ => calmB_reveal K model _) fun _ =>
    calmB_pure K model _

theorem calmB_finishRest {F_arm : Set FIn} {m p x r : ℕ}
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (msg : Message) (ρ : Randomness) (digest : MessageDigest) :
    CalmB K model F_arm m p x r (finishRest K.p data msg ρ digest) := by
  unfold finishRest
  refine calmB_bind K model (calmB_tick K model _) fun _ =>
    calmB_bind K model (calmB_sequenceDep K model _ fun lay => calmB_of_keeps K model (hsearch _ lay)) fun opt => ?_
  cases opt with
  | none => exact calmB_pure K model none
  | some found =>
      exact calmB_bind K model (calmB_sequenceFin K model _ fun lay =>
        calmB_sequenceFin K model _ fun ch => calmB_reveal K model _) fun _ =>
        calmB_bind K model (calmB_sequenceFin K model _ fun κ => calmB_treeCostSource K data model _ κ _) fun _ =>
          calmB_pure K model _

theorem calmB_finishCostSource {F_arm : Set FIn} {m p x r : ℕ}
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (msg : Message) (ρ : Randomness) :
    CalmB K model F_arm m p x r (finishCostSource K.p data msg ρ) := by
  rw [finishCostSource_eq]
  exact calmB_bind K model (calmB_sequenceFin K model _ fun call =>
    calmB_digestRead K model _ (msgInput_digestInput K.p data.root msg ρ call)
      (hparse _ (msgInput_digestInput K.p data.root msg ρ call))
      (hmsg _ (msgInput_digestInput K.p data.root msg ρ call))) fun _ =>
    calmB_finishRest K data model hsearch msg ρ _

theorem calmB_signCostSourceLoop {F_arm : Set FIn} {m p x r : ℕ}
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (msg : Message) : ∀ attempts ρ, CalmB K model F_arm m p x r (signCostSourceLoop K.p data msg attempts ρ)
  | 0, _ => calmB_pure K model none
  | attempts + 1, ρ => by
      rw [signCostSourceLoop_succ]
      refine calmB_bind K model (calmB_digestRead K model _ (msgInput_digestInput K.p data.root msg ρ firstCall)
        (hparse _ (msgInput_digestInput K.p data.root msg ρ firstCall))
        (hmsg _ (msgInput_digestInput K.p data.root msg ρ firstCall))) fun first => ?_
      split_ifs
      · exact calmB_finishCostSource K data model hparse hmsg hsearch msg ρ
      · exact calmB_signCostSourceLoop hparse hmsg hsearch msg attempts (nextRand ρ)

theorem calmB_signCostSource {F_arm : Set FIn} {m p x r : ℕ}
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (msg : Message) : CalmB K model F_arm m p x r (signCostSource K.p data msg) :=
  calmB_bind K model (calmB_liftProb K model _) fun ρ =>
    calmB_signCostSourceLoop K data model hparse hmsg hsearch msg _ ρ

end SignCoreWeightB

/-! ### Section 4: `finalBellman`, `potBellman`, `BellmanInv`, and `GoodBellman` -/

section GoodBellman

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (x Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem finalBellman_le_one (R : List Coordinate)
    (out : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    finalBellman K data R out ≤ 1 :=
  prEvent_le_one _

theorem finalBellman_store_digest (R : List Coordinate)
    (out : Run HashInput Coordinate HiddenBridge.Outcome × State)
    (q : HashInput) (u : HashOutput) (hq : out.2.cache q = none)
    (hi : K.initial q = none) (hd : IsMsgInput q) (hk : K.tg.kind q = .none) :
    finalBellman K data R out ≤ finalBellman K data R (out.1, out.2.store q u) := by
  have hext := extends_store out.2 q u hq
  unfold finalBellman
  change Pr{let T ← completion out.2.known}[_] ≤ Pr{let T ← completion out.2.known}[_]
  refine prEvent_mono_of_support _ _ _ fun T _ h => ?_
  rcases h with hhit | hw | ⟨f, hf, hnr⟩ | ⟨outcome, hres, hval, ha4⟩ | ⟨outcome, hres, hfc⟩
  · left
    rcases hhit with hreal | ⟨c, hkn, hmem⟩
    · exact Or.inl ((realized_store_of_none K.tg K.initial out.2 q u hq hi hk).2 hreal)
    · exact Or.inr ⟨c, hkn, by rw [debts_store_untargeted K.tg K.initial out.2 q u hk]; exact hmem⟩
  · exact Or.inr (Or.inl ((wots_store_digest K u hq hi hd).1.2 hw))
  · exact Or.inr (Or.inr (Or.inl ⟨f, let ⟨w, hfr, ht⟩ := hf; ⟨w, K.fr_store_of u hq hi hfr, ht⟩, hnr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨outcome, hres, hval, a4ev_store K data.root T out.2 outcome _ q u hq ha4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨outcome, hres, forsCover_mono K.p data.root outcome _ hext.1 hfc⟩)))

/-- At any leaf, for ANY `F_arm`, `cHit * finalBellman` splits cleanly into `coreWeightB`, `finalValue`, and `finalA4Unarmed`. -/
theorem finalBellman_le_split (R : List Coordinate) (F_arm : Set FIn) (y : ℕ)
    (out : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    cHit * finalBellman K data R out ≤
      (1 - coreWeightB K out.2 F_arm y) +
        coreWeightB K out.2 F_arm y * (cHit * finalValue K.p data K.tg K.initial R out) +
        finalA4Unarmed K data.root F_arm out.1.1 (R ++ out.1.2.1) out.2 := by
  by_cases hreal : Realized K.tg K.initial out.2
  · have hcw0 : coreWeightB K out.2 F_arm y = 0 := by
      unfold coreWeightB coreWeight jointWeight JointRealized; rw [ite_eq_left (Or.inl hreal)]; simp
    rw [hcw0, tsub_zero, zero_mul, add_zero]
    exact (mul_le_one' cHit_le_one (finalBellman_le_one K data R out)).trans le_self_add
  by_cases hfv : finalValue K.p data K.tg K.initial R out = 1
  · rw [hfv, mul_one]
    have hcb1 : coreWeightB K out.2 F_arm y ≤ 1 := coreWeightB_le_one K out.2 F_arm y
    calc cHit * finalBellman K data R out
        ≤ cHit * 1 := mul_le_mul_right (finalBellman_le_one K data R out) _
      _ = cHit := mul_one _
      _ = (1 - coreWeightB K out.2 F_arm y) * cHit + coreWeightB K out.2 F_arm y * cHit := by
          rw [← add_mul, tsub_add_cancel_of_le hcb1, one_mul]
      _ ≤ (1 - coreWeightB K out.2 F_arm y) + coreWeightB K out.2 F_arm y * cHit :=
          add_le_add (mul_le_of_le_one_right' cHit_le_one) le_rfl
      _ ≤ _ := le_self_add
  · have hnoCov : ¬∃ outcome, out.1.1 = some outcome ∧ ForsCover K.p data.root outcome (R ++ out.1.2.1) out.2.cache := by
      rintro ⟨outcome, hres, hfc⟩
      apply hfv
      unfold finalValue
      rw [hres]; simp only [Option.elim]
      rw [ite_eq_left ⟨hfc, hreal⟩]
    let CoreBad : (Coordinate → Digest) → Prop := fun T =>
      Hit K.tg K.initial T out.2 ∨ K.WotsBad out.2 ∨ ∃ f : FIn, (f ∈ F_arm ∨ ¬Ctx.Recd out.2 f) ∧ K.FCT T out.2 f
    have hsplit : finalBellman K data R out ≤
        Pr{let T ← completion out.2.known}[CoreBad T] +
        finalA4Unarmed K data.root F_arm out.1.1 (R ++ out.1.2.1) out.2 := by
      set E_un : (Coordinate → Digest) → Prop := fun T =>
        ∃ outcome, out.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1 ∧
          A4Unarmed K data.root T out.2 F_arm outcome (R ++ out.1.2.1) with hEun
      have hEun_le : Pr{let T ← completion out.2.known}[E_un T] ≤
          finalA4Unarmed K data.root F_arm out.1.1 (R ++ out.1.2.1) out.2 := by
        cases hres : out.1.1 with
        | none =>
            refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) bot_le
            obtain ⟨_, h1, _⟩ := h; rw [hres] at h1; cases h1
        | some outcome =>
            unfold finalA4Unarmed; simp only [Option.elim]
            refine prEvent_mono_of_support _ _ _ fun T _ h => ?_
            obtain ⟨outcome', h1, h2, h3⟩ := h; rw [hres] at h1; cases h1; exact ⟨h2, h3⟩
      refine le_trans (prEvent_mono_of_support _ _ (fun T => CoreBad T ∨ E_un T) fun T _ h => ?_)
        ((prEvent_or_le _ _ _).trans (add_le_add le_rfl hEun_le))
      rcases h with hhit | hw | ⟨f, hf, hnr⟩ | ⟨outcome, hres, hval, ha4⟩ | hfc
      · exact Or.inl (Or.inl hhit)
      · exact Or.inl (Or.inr (Or.inl hw))
      · exact Or.inl (Or.inr (Or.inr ⟨f, Or.inr hnr, hf⟩))
      · rcases ha4 with ⟨index, κ, leaf, hmem, v, hfct, hrec⟩ |
          ⟨hval', digest, hdig, hland, huns, κ, ⟨v, hfct, hrec⟩, _hsib, hcov⟩ |
          ⟨f, g, hrel, hf, hrf, hg, hrg⟩
        · set f : FIn := ⟨index, κ, leaf, v⟩
          by_cases hfa : f ∈ F_arm
          · exact Or.inl (Or.inr (Or.inr ⟨f, Or.inl hfa, hfct⟩))
          · exact Or.inr ⟨outcome, hres, hval, Or.inl ⟨f, hfa, hrec, hfct, hmem⟩⟩
        · set f : FIn := ⟨digestIndex digest, κ, digestLeaves digest κ, v⟩
          by_cases hfa : f ∈ F_arm
          · exact Or.inl (Or.inr (Or.inr ⟨f, Or.inl hfa, hfct⟩))
          · exact Or.inr ⟨outcome, hres, hval, Or.inr (Or.inl ⟨f, hfa, hrec, hfct, hval', digest, hdig,
              hland, huns, rfl, rfl, hcov⟩)⟩
        · by_cases hfa : f ∈ F_arm
          · exact Or.inl (Or.inr (Or.inr ⟨f, Or.inl hfa, hf⟩))
          · by_cases hga : g ∈ F_arm
            · exact Or.inl (Or.inr (Or.inr ⟨g, Or.inl hga, hg⟩))
            · exact Or.inr ⟨outcome, hres, hval, Or.inr (Or.inr ⟨f, g, hfa, hga, hrel, hf, hrf, hg, hrg⟩)⟩
      · exact absurd hfc hnoCov
    have hbad : Pr{let T ← completion out.2.known}[CoreBad T] ≤ 1 - coreWeightB K out.2 F_arm y := by
      have hnb : coreWeight K out.2 F_arm ≤ Pr{let T ← completion out.2.known}[¬CoreBad T] := by
        refine (coreWeight_le_noBad K out.2 F_arm).trans (prEvent_mono_of_support _ _ _ fun T _ h => ?_)
        rintro (h1 | h2 | ⟨f, hfa, hf⟩)
        · exact h.1 h1
        · exact h.2.1 h2
        · exact h.2.2 f hfa hf
      have hcompl : Pr{let T ← completion out.2.known}[CoreBad T] +
          Pr{let T ← completion out.2.known}[¬CoreBad T] = 1 := by
        rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite, ← tsum_add]
        calc _ = ∑' T, Pr{let x ← completion out.2.known}[x = T] :=
              tsum_congr fun T => by split_ifs <;> simp
          _ = 1 := OracleComp.tsum_prEvent_eq_one _
      have heq := ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)) hcompl
      rw [heq]
      exact tsub_le_tsub_left ((coreWeightB_le_coreWeight K out.2 F_arm y).trans hnb) 1
    calc cHit * finalBellman K data R out
        ≤ finalBellman K data R out := mul_le_of_le_one_left' cHit_le_one
      _ ≤ (1 - coreWeightB K out.2 F_arm y) + finalA4Unarmed K data.root F_arm out.1.1 (R ++ out.1.2.1) out.2 :=
          hsplit.trans (add_le_add hbad le_rfl)
      _ ≤ _ := add_le_add le_self_add le_rfl

theorem allPV_map_fst (s : State) (P : List Pair) : (allPV K data s P).map Prod.fst = P := by
  unfold allPV; rw [List.map_map]; change P.map id = P; exact List.map_id P

theorem unsignedPV_allPV (s : State) (L : QueryLog SigningSpec) (P : List Pair) :
    unsignedPV L (allPV K data s P) = livePV K.p data s L P := by
  unfold unsignedPV allPV livePV
  rw [List.filter_map]
  rfl

theorem allPV_addPair_fresh {s : State} {P : List Pair} (hP : PInv K.p data s P)
    {p : Pair} (hp0 : s.cache (ForsPotential.pblk K.p data p firstCall) = none)
    (u : DigestCall → HashOutput) :
    allPV K data (withPair K.p data s p u) (addPair P p u) = addPairPV (allPV K data s P) p u := by
  have hp_not : p ∉ P := fun h => by
    obtain ⟨u0, h0, _⟩ := (hP.mem p).1 h; rw [hp0] at h0; cases h0
  unfold allPV addPair addPairPV
  by_cases hl : Landed (blockIndex (u firstCall))
  · rw [ite_eq_left hl, ite_eq_left hl, List.map_cons, pview_withPair_self]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [pview_withPair_other s p q (fun h => hp_not (h ▸ hq)) u]
  · rw [ite_eq_right hl, ite_eq_right hl]
    refine List.map_congr_left fun q hq => ?_
    rw [pview_withPair_other s p q (fun h => hp_not (h ▸ hq)) u]

theorem allPV_sign {m : Message} {s s' : State} {P : List Pair} (hP : PInv K.p data s P)
    (hext : Extends s s') :
    allPV K data s' (newPairs K.p data m s s' ++ P) =
      newPairsPV K.p data m s s' ++ allPV K data s P := by
  unfold allPV newPairsPV
  rw [List.map_append]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [pview_congr K.p data (fun call => landed_blocks hext hP ((hP.mem q).1 hq) call)]

theorem one_le_potBellman_of_cw_zero {s : State} {F_arm : Set FIn} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {R : List Coordinate} {p y : ℕ}
    (h0 : coreWeight K s F_arm = 0) :
    1 ≤ potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y := by
  have hcb0 : coreWeightB K s F_arm y = 0 := by unfold coreWeightB; rw [h0, zero_mul]
  unfold potBellman
  refine le_trans ?_ le_self_add
  by_cases hL : signatureLimit < L.length
  · rw [ite_eq_left hL, hcb0, zero_mul, tsub_zero]
  · rw [ite_eq_right hL]
    by_cases hfl : HasFailPV Fail (livePV K.p data s L P)
    · rw [ite_eq_left hfl]
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))))
    · rw [ite_eq_right hfl, hcb0, zero_mul, tsub_zero]
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))))

theorem one_le_potBellman_of_hasFail {s : State} {F_arm : Set FIn} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {R : List Coordinate} {p y : ℕ}
    (hL : ¬signatureLimit < L.length) (hf : HasFailPV Fail (livePV K.p data s L P)) :
    1 ≤ potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y := by
  unfold potBellman
  rw [ite_eq_right hL, ite_eq_left hf]
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))))

theorem one_le_potBellman_of_lam {s : State} {F_arm : Set FIn} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {R : List Coordinate} {p y : ℕ}
    (hlam : 1 ≤ lam Lmax (livePairs L P).length y) :
    1 ≤ potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y := by
  unfold potBellman
  exact hlam.trans le_add_self

theorem goodBellman_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ v, GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (next v) y) :
    GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L
      (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y := by
  intro budget s F_arm P Ms d R m p hB
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let z ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[z = v] *
        potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s F_arm P Ms d R m p hB) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

theorem goodBellman_pure (hw : wbar ≤ 1) (hbp : BellmanParams x s_cap B_min)
    (L : QueryLog SigningSpec) (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (pure (forgery, L, verified)) y := by
  intro budget s F_arm P Ms d R m p hB
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  have hpy_lt : (p + y : ℝ) < spaceReal := by
    have : ((p + y : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  by_cases hL : signatureLimit < L.length
  · refine (finalBellman_le_split K data R F_arm y ((some (forgery, L, verified), [], [], []), s)).trans ?_
    simp only [List.append_nil]
    have hfv0 : finalValue K.p data K.tg K.initial R ((some (forgery, L, verified), [], [], []), s) = 0 := by
      unfold finalValue; simp only [Option.elim, List.append_nil]
      rw [ite_eq_right]
      rintro ⟨⟨hvalid, -⟩, -⟩
      simp only [SigningTranscript.Valid] at hvalid; omega
    have ha40 : finalA4Unarmed K data.root F_arm (some (forgery, L, verified)) R s = 0 := by
      unfold finalA4Unarmed; simp only [Option.elim]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_
      have hv := h.1; simp only [SigningTranscript.Valid] at hv; omega
    rw [hfv0, mul_zero, mul_zero, add_zero, ha40, add_zero]
    unfold potBellman
    rw [ite_eq_left hL]
    refine le_trans ?_ le_self_add
    refine tsub_le_tsub_left ?_ 1
    refine mul_le_of_le_one_right' ?_
    split_ifs
    · unfold SOnlyA
      split_ifs
      · simp
      · rw [one_mul]; exact bellmanA_le_one p y _ hpy_lt
    · exact SBellmanU_le_one s_cap B_min p y hpy_lt [] 0
  · by_cases hfl : HasFailPV Fail (livePV K.p data s L P)
    · exact (mul_le_one' cHit_le_one (finalBellman_le_one K data R _)).trans
        (one_le_potBellman_of_hasFail K data wbar Fail x Lmax s_cap B_min covCap hL hfl)
    · refine (finalBellman_le_split K data R F_arm y ((some (forgery, L, verified), [], [], []), s)).trans ?_
      simp only [List.append_nil]
      have ha4_le : finalA4Unarmed K data.root F_arm (some (forgery, L, verified)) R s ≤
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y :=
        finalA4Unarmed_le_psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R hB.dinv
          (fun q hland => List.mem_map.2 ⟨q, (hB.pinv.mem q).2 hland, rfl⟩)
          (some (forgery, L, verified)) (fun _ h => by cases h; rfl) y
      have hfv_le : cHit * finalValue K.p data K.tg K.initial R ((some (forgery, L, verified), [], [], []), s) ≤
          termP K.p data wbar s Ms L (if K.Armed s then FOnlyA p y else FBellmanU s_cap B_min p y)
            (livePV K.p data s L P) d (signatureLimit - L.length) y := by
        unfold finalValue; simp only [Option.elim, List.append_nil]
        by_cases hcov : ForsCover K.p data.root (forgery, L, verified) R s.cache ∧ ¬Realized K.tg K.initial s
        swap
        · rw [ite_eq_right hcov, mul_zero]; exact bot_le
        rw [ite_eq_left hcov, mul_one]
        obtain ⟨⟨hvalid, digest, hdig, hland, hunsigned, hcovered⟩, _⟩ := hcov
        set q : Pair := (forgery.message, forgery.signature.randomness)
        unfold HiddenBridge.cachedDigest at hdig
        cases h0 : pcache K.p data q.1 s q.2 with
        | none =>
            have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
                s.cache (messageDigestInput K.p data.root forgery.message forgery.signature.randomness)) = none := h0
            rw [h0'] at hdig; cases hdig
        | some a =>
            have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
                s.cache (messageDigestInput K.p data.root forgery.message forgery.signature.randomness)) = some a := h0
            rw [h0'] at hdig
            have hdig' : truncateMessageDigest a = digest := by simpa using hdig
            subst hdig'
            have hlanded : LandedIn K.p data s q :=
              ⟨a firstCall, first_of_pcache K.p data h0, by rwa [digestIndex_truncate] at hland⟩
            have hqP := (hB.pinv.mem q).2 hlanded
            have hv : pview K.p data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
              simp only [pview, h0, Option.elim, viewOf]
            have hcov_q : CoverAll (pview K.p data s q) d := by
              have hw1 : 1 ≤ witness (pview K.p data s q) d := by
                rw [hv]; exact witness_pos_of_covered hB.dinv _ hcovered
              unfold witness at hw1
              split_ifs at hw1 with hc
              · exact hc
              · exact absurd hw1 (by simp)
            have hmem : (q, pview K.p data s q) ∈ livePV K.p data s L P :=
              mem_livePV.2 ⟨hqP, hunsigned, rfl⟩
            split_ifs
            · exact one_sub_hit_le_termP hw s Ms hB.minv.nodup L q (pview K.p data s q) (FOnlyA_monoP p y) hmem d
                (fun P' e hq' he => le_of_eq (FOnlyA_eq_one_of_cover p y
                  ⟨_, hq', fun κ => treeCovered_mono he (hcov_q κ)⟩).symm)
                (signatureLimit - L.length) y
            · exact one_sub_hit_le_termP hw s Ms hB.minv.nodup L q (pview K.p data s q)
                (FBellmanU_monoP s_cap B_min p y) hmem d
                (fun P' e hq' he => le_of_eq (FBellmanU_eq_one_of_cover s_cap B_min p y
                  ⟨_, hq', fun κ => treeCovered_mono he (hcov_q κ)⟩).symm)
                (signatureLimit - L.length) y
      have hcb1 : coreWeightB K s F_arm y ≤ 1 := coreWeightB_le_one K s F_arm y
      set T_cur := termP K.p data wbar s Ms L (if K.Armed s then FOnlyA p y else FBellmanU s_cap B_min p y)
            (livePV K.p data s L P) d (signatureLimit - L.length) y with hTcur
      have hT1 : T_cur ≤ 1 := by
        rw [hTcur]; split_ifs
        · exact termP_le_one hw _ _ _ (fun _ _ => (FOnlyA_monoP p y).le_one _ _) _ _ _ _
        · exact termP_le_one hw _ _ _ (fun _ _ => (FBellmanU_monoP s_cap B_min p y).le_one _ _) _ _ _ _
      have hsplit_eq : (1 - coreWeightB K s F_arm y) + coreWeightB K s F_arm y * T_cur =
          1 - coreWeightB K s F_arm y * (1 - T_cur) := by
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hcb1 tsub_le_self)) ?_
        calc (1 - coreWeightB K s F_arm y) + coreWeightB K s F_arm y * T_cur + coreWeightB K s F_arm y * (1 - T_cur)
            = (1 - coreWeightB K s F_arm y) + coreWeightB K s F_arm y * (T_cur + (1 - T_cur)) := by ring
          _ = (1 - coreWeightB K s F_arm y) + coreWeightB K s F_arm y := by
              rw [add_tsub_cancel_of_le hT1, mul_one]
          _ = 1 := tsub_add_cancel_of_le hcb1
      unfold potBellman
      rw [ite_eq_right hL, ite_eq_right hfl]
      refine le_trans ?_ le_self_add
      refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))))
      rw [← hsplit_eq]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_right hfv_le _)) ha4_le

/-! ### Helper: `termP` complement identity for `SOnlyA` and `SBellmanU` -/

theorem one_sub_termP_FOnlyA (hw : wbar ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (P : List PV) (d : Multiset View) (n k p r : ℕ) (hb : (p + r : ℝ) < spaceReal) :
    1 - termP K.p data wbar s Ms L (FOnlyA p r) P d n k =
      termP K.p data wbar s Ms L (SOnlyA p r) P d n k := by
  refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
    (termP_le_one hw s Ms L (fun _ _ => (FOnlyA_monoP p r).le_one _ _) P d n k)) ?_).symm
  rw [add_comm]
  exact termP_add_compl hw s Ms L (fun P' e => FOnlyA_add_SOnlyA p r P' e hb) P d n k

theorem one_sub_termP_FBellmanU (hw : wbar ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (P : List PV) (d : Multiset View) (n k p r : ℕ) (hb : (p + r : ℝ) < spaceReal) :
    1 - termP K.p data wbar s Ms L (FBellmanU s_cap B_min p r) P d n k =
      termP K.p data wbar s Ms L (SBellmanU s_cap B_min p r) P d n k := by
  refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
    (termP_le_one hw s Ms L (fun _ _ => (FBellmanU_monoP s_cap B_min p r).le_one _ _) P d n k)) ?_).symm
  rw [add_comm]
  exact termP_add_compl hw s Ms L (fun P' e => FBellmanU_add_SBellmanU s_cap B_min p r hb P' e) P d n k

/-- Helper: expected value of `1 - W(r) * S(r)` is `1 - E[W(r) * S(r)]` for any `ProbComp` with `W(r) * S(r) ≤ 1`. -/
theorem tsum_one_sub {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    (∑' a, Pr{let z ← mx}[z = a] * (1 - f a)) = 1 - ∑' a, Pr{let z ← mx}[z = a] * f a := by
  have hle1 : ∑' a, Pr{let z ← mx}[z = a] * f a ≤ 1 := by
    calc _ ≤ ∑' a, Pr{let z ← mx}[z = a] * 1 := tsum_le_tsum fun a => mul_le_mul_right (hf a) _
      _ = 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_eq_one _
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) ?_
  rw [← tsum_add]
  calc _ = ∑' a, Pr{let z ← mx}[z = a] := tsum_congr fun a => by
        rw [← mul_add, tsub_add_cancel_of_le (hf a), mul_one]
    _ = 1 := OracleComp.tsum_prEvent_eq_one _

/-- Helper: `1 - b + c ≤ 1 - a + d` whenever `a + c ≤ b + d` (with `a, b ≤ 1`). -/
theorem one_sub_add_le' {a b c d : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (h : a + c ≤ b + d) :
    (1 - b) + c ≤ (1 - a) + d := by
  have ha_nt : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hsum : ((1 - b) + c) + a ≤ ((1 - a) + d) + a := by
    calc ((1 - b) + c) + a = (1 - b) + (a + c) := by ring
      _ ≤ (1 - b) + (b + d) := add_le_add le_rfl h
      _ = ((1 - b) + b) + d := by ring
      _ = 1 + d := by rw [tsub_add_cancel_of_le hb]
      _ = ((1 - a) + a) + d := by rw [tsub_add_cancel_of_le ha]
      _ = ((1 - a) + d) + a := by ring
  exact (ENNReal.add_le_add_iff_right ha_nt).1 hsum

/-! ### Helper lemmas for recording, untargeted stores, `IsB`, and `baseCoefU` -/

theorem coreWeight_record_any {s : State} (F_arm : Set FIn) (g : Coordinate × Digest)
    (hc : s.known g.1 = none) (probes : ℕ)
    (hcnt : (jointDebts K s F_arm g.1).encard ≤ probes) (hp : (probes : ℝ) < spaceReal) :
    probeFactor probes * coreWeight K s F_arm ≤ coreWeight K (s.record g) F_arm := by
  have hw := jointWeight_record_general K s F_arm F_arm g hc probes hcnt hp
    (fleafRealized_record_imp K s F_arm g) (fleafDebts_record_sub K s F_arm g)
  have hwots : K.WotsBad (s.record g) ↔ K.WotsBad s := Iff.rfl
  unfold coreWeight
  rw [uaSurvival_record]
  simp only [hwots]
  calc probeFactor probes * (jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s)
      = (probeFactor probes * jointWeight K s F_arm) * (if K.WotsBad s then 0 else 1) * uaSurvival K s := by ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left hw _) _

theorem coreLB_record_any {s : State} {F_arm : Set FIn} {m p : ℕ} (g : Coordinate × Digest)
    (hinv : K.Inv s) (hc : s.known g.1 = none)
    (hcnt : (jointDebts K s F_arm g.1).encard ≤ p) (hpx : p ≤ x) (hx : (x : ℝ) < spaceReal)
    (h : CoreLB K s F_arm m x) : CoreLB K (s.record g) F_arm (m + 1) x := by
  rintro ⟨hr', hw', hf'⟩
  have hr : ¬Realized K.tg K.initial s := fun hr0 => hr' ((realized_record K.tg K.initial s g hc).2 hr0)
  have hw : ¬K.WotsBad s := hw'
  have hf : ¬FleafRealized K s F_arm := by
    intro ⟨f, hfa, u, w, hfr, hkn, ht⟩
    apply hf'
    refine ⟨f, ?_, u, w, hfr, hkn, ht⟩
    rcases hfa with ha | hnr
    · exact Or.inl ha
    · refine Or.inr fun hmem => hnr ?_
      simp only [Ctx.Recd, DebtState.record, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · have hkn_in : s.known f.inC = none := by rw [show f.inC = g.1 from congrArg Prod.fst heq]; exact hc
        have hparse : HiddenGraph.parse K.p (candidateActive) (f.input K.p) =
            some (Address.fleaf f.index f.κ f.leaf, f.v) :=
          (parse_some_iff K.p (candidateActive) (f.input K.p) (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨rfl, trivial⟩
        exact hinv.guessed (f.input K.p) u (Address.fleaf f.index f.κ f.leaf, f.v) hfr hparse hkn_in
      · exact hmem
  have hp : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hpx) hx
  calc probeFactor x ^ (m + 1) = probeFactor x * probeFactor x ^ m := pow_succ' _ m
    _ ≤ probeFactor p * coreWeight K s F_arm := mul_le_mul' (probeFactor_anti hpx hx) (h ⟨hr, hw, hf⟩)
    _ ≤ coreWeight K (s.record g) F_arm := coreWeight_record_any K F_arm g hc p hcnt hp

theorem coreWeightB_record_any {s : State} (F_arm : Set FIn) (g : Coordinate × Digest) (r : ℕ)
    (hc : s.known g.1 = none) (probes : ℕ)
    (hcnt : (jointDebts K s F_arm g.1).encard ≤ probes) (hp : (probes : ℝ) < spaceReal) :
    probeFactor probes * coreWeightB K s F_arm r ≤ coreWeightB K (s.record g) F_arm r := by
  unfold coreWeightB
  rw [ccFactor_record K s g r, ← mul_assoc]
  exact mul_le_mul_left (coreWeight_record_any K F_arm g hc probes hcnt hp) _

theorem coreWeightB_store_other_untargeted {s : State} {qx : HashInput} (F_arm : Set FIn) (r : ℕ) (u : HashOutput)
    (hx : s.cache qx = none) (hi : K.initial qx = none) (hk : K.tg.kind qx = .none)
    (hAB : ∀ l, Retained l → (∀ i, ¬K.IsA l i qx) ∧ ∀ i v, ¬K.IsB l i v qx)
    (hE : ∀ l (msg : HashInput) ctr, Retained l → msg.length = hashBytes →
      qx ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr)
    (hF : ∀ f : FIn, qx ≠ f.input K.p) :
    (K.Armed (s.store qx u) ↔ K.Armed s) ∧
    coreWeightB K s F_arm (r + 1) ≤ coreWeightB K (s.store qx u) F_arm r := by
  have hsame : ∀ l, Retained l → K.SameLeaf s (s.store qx u) l := fun l hl =>
    K.sameLeaf_store u hx hi l (hAB l hl).1 (hAB l hl).2 (fun msg ctr => hE l msg ctr hl)
  obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsame
  have hUA : K.UAset (s.store qx u) = K.UAset s := by
    refine Set.Subset.antisymm (K.uaSet_store_of_not u hx hi fun l i hl => (hAB l hl).1 i) ?_
    rintro y ⟨l, i, w, hl, hA', hfr, hnb⟩
    refine ⟨l, i, w, hl, hA', K.fr_store_of u hx hi hfr, ?_⟩
    rw [K.bPay_store u hx hi]
    exact fun h => h.elim hnb ((hAB l hl).2 i _)
  refine ⟨hA, ?_⟩
  unfold coreWeightB coreWeight uaSurvival
  rw [jointWeight_store_other_none K u F_arm hF hk, hUA]
  simp only [hW]
  exact mul_le_mul_right ((ccFactor_anti_r K s r).trans (by unfold ccFactor; rw [hC])) _

theorem isB_of_not_armed_not_wotsBad {s : State} {l : OtsKey} {i : ChainIndex} {v : Digest}
    (hl : Retained l) (hna : ¬K.Armed s) (hnw : ¬K.WotsBad s)
    (hbl : K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty) :
    v ∈ K.AAns s l i := by
  have hnb : ¬K.BadLeaf s l := fun hb => hnw ⟨l, hl, hb⟩
  rcases hbl with hb | hobs | hm | ⟨i', -, hne⟩
  · exact absurd hb hnb
  · exact hobs
  · exact absurd ⟨l, hl, hnb, Or.inl ⟨i, hm⟩⟩ hna
  · exact absurd (K.armed_of_contact hl hnb hne) hna

theorem one_sub_nu_div_uaFactor_ge :
    (1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ν ≤ (1 - 1 / space) / uaFactor := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hv_pos : (0 : ℝ) < 1 / spaceReal := by positivity
  have hv_le1 : 1 / spaceReal ≤ 1 := by
    rw [div_le_one hsp]
    have : (1 : ℕ) ≤ 2 ^ digestBits := Nat.one_le_two_pow
    unfold spaceReal; exact_mod_cast this
  have hsp_eq : space = ENNReal.ofReal spaceReal := by
    unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hnu_eq : ν = ENNReal.ofReal (1 / spaceReal) := by
    rw [nu_eq_one_div_space, hsp_eq, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_one]
  have h1nu_eq : 1 - ν = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [hnu_eq, ENNReal.ofReal_sub _ hv_pos.le, ENNReal.ofReal_one]
  have h1sp_eq : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [← nu_eq_one_div_space, h1nu_eq]
  have hua_eq : uaFactor = ENNReal.ofReal (1 - 1 / (2 * spaceReal)) := by
    unfold uaFactor
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hsp_eq]
  have hua_pos : 0 < 1 - 1 / (2 * spaceReal) := by
    have : 1 / (2 * spaceReal) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hv_le1, (div_le_one hsp).1 hv_le1]
    linarith
  have hua_ne0 : uaFactor ≠ 0 := by rw [hua_eq]; exact (ENNReal.ofReal_pos.2 hua_pos).ne'
  have hua_nt : uaFactor ≠ ⊤ := by rw [hua_eq]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hua_ne0) (Or.inl hua_nt)]
  have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [h1sp_eq, h1nu_eq, hnu_eq, h2inv, hua_eq, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_mul (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  have hhalf : 1 / (2 * spaceReal) = (1 / 2) * (1 / spaceReal) := by ring
  rw [hhalf]
  set v := 1 / spaceReal
  nlinarith [sq_nonneg v]

theorem baseCoefU_le_termP (hw : wbar ≤ 1) {s : State} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {y : ℕ}
    (hL : ¬signatureLimit < L.length) (hP : PInv K.p data s P) (hM : MInv K.p data s Ms)
    (hLC : LiveCachedInv K.p data x Ms L s y) (hℓ : (livePairs L P).length ≤ Lmax) (hyx : y ≤ x) :
    baseCoefU K data wbar Fail s Ms L d y ≤
      termP K.p data wbar s Ms L
        (fun _ e => (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
          (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e)
        (livePV K.p data s L P) d (signatureLimit - L.length) y +
      failCoefU x * failMass Fail := by
  set n := signatureLimit - L.length with hn
  set Ppv := livePV K.p data s L P with hPpv
  have hsig : sigIdxRisk Fail L ≤ (signatureLimit : ℝ≥0∞) * idxRate + (signatureLimit : ℝ≥0∞) * failMass Fail := by
    unfold sigIdxRisk
    rw [mul_add]
    have hnle : (n : ℝ≥0∞) ≤ (signatureLimit : ℝ≥0∞) := by exact_mod_cast Nat.sub_le signatureLimit L.length
    exact add_le_add (mul_le_mul_left hnle _) (mul_le_mul_left hnle _)
  have hcoin : coinRiskF K data s Ms L y ≤ cCoinDet x Lmax := coinRiskF_le_det K data hP hM hLC hℓ
  have hnear : nearFutRisk K data wbar Fail s Ms L d y ≤
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
        termP K.p data wbar s Ms L (fun _ e => priceNear e) Ppv d n y +
      ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) + (signatureLimit : ℝ≥0∞)) * failMass Fail := by
    unfold nearFutRisk potG coreG hValueG
    simp only [false_or, hL, ite_false, List.map_nil, List.sum_nil, zero_add]
    have hpn_eq : excessW witnessNearU 0 = priceNear := funext fun e => by unfold excessW priceNear; simp
    rw [hpn_eq, ← termP_of_indep s Ms L priceNear Ppv d n y]
    have hy_le : (y : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by exact_mod_cast hyx
    have hn_le : (n : ℝ≥0∞) ≤ (signatureLimit : ℝ≥0∞) := by exact_mod_cast Nat.sub_le signatureLimit L.length
    calc ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          ((y : ℝ≥0∞) * (termP K.p data wbar s Ms L (fun _ e => priceNear e) Ppv d n y + failMass Fail) +
            (n : ℝ≥0∞) * failMass Fail)
        ≤ ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          ((x : ℝ≥0∞) * (termP K.p data wbar s Ms L (fun _ e => priceNear e) Ppv d n y + failMass Fail) +
            (signatureLimit : ℝ≥0∞) * failMass Fail) := by gcongr
      _ = _ := by ring
  have hterm_eq : termP K.p data wbar s Ms L
        (fun _ e => (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
          (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e) Ppv d n y =
      ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν) +
        (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          termP K.p data wbar s Ms L (fun _ e => priceNear e) Ppv d n y := by
    rw [termP_add, termP_const hw, termP_const_mul]
  unfold baseCoefU failCoefU
  rw [hterm_eq]
  have hy_le : (y : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by exact_mod_cast hyx
  calc sigIdxRisk Fail L + coinRiskF K data s Ms L y + nearFutRisk K data wbar Fail s Ms L d y + (y : ℝ≥0∞) * ν
      ≤ ((signatureLimit : ℝ≥0∞) * idxRate + (signatureLimit : ℝ≥0∞) * failMass Fail) +
        cCoinDet x Lmax +
        ((x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          termP K.p data wbar s Ms L (fun _ e => priceNear e) Ppv d n y +
          ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) + (signatureLimit : ℝ≥0∞)) * failMass Fail) +
        (x : ℝ≥0∞) * ν := add_le_add (add_le_add (add_le_add hsig hcoin) hnear) (mul_le_mul_left hy_le _)
    _ = _ := by ring

/-- Non-digest ordinary step helper: proves `BellmanInv` preservation for every outcome `r` of
`ordinaryStep model qx s.known s` when `¬hnew` (not a fresh digest pair). -/
theorem bellmanInv_ordinary
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hbp : BellmanParams x s_cap B_min)
    {s : State} {F_arm : Set FIn} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {m p y : ℕ}
    (hB : BellmanInv K data x model s F_arm P Ms L d R m p (y + 1))
    (qx : HashInput) (hnew : ¬∃ (q : Pair) (call : DigestCall), qx = ForsPotential.pblk K.p data q call ∧
      s.cache (ForsPotential.pblk K.p data q firstCall) = none)
    (armNow : Bool) :
    let F_arm' := if armNow then
        (if h : ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none then insert h.choose F_arm else F_arm)
      else F_arm
    ∀ r ∈ support (ordinaryStep model qx s.known s),
      BellmanInv K data x model r.2 F_arm' P Ms L d R (m + 2) (p + 1) y := by
  intro F_arm' r hr
  have hp_le_x : p ≤ x := by have := hB.hpy; omega
  have hp1_le_x : p + 1 ≤ x := by have := hB.hpy; omega
  have hp_lt : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hp_le_x) hbp.hx1
  have hext := ordinaryStep_extends model qx s r hr
  have hblocks := same_blocks (parameter := K.p) (data := data) hext (ordinaryStep_cache_ne model qx s r hr) hnew
  obtain ⟨hP', -⟩ := same_items K.p data hext (ordinaryStep_cache_ne model qx s r hr) hnew hB.pinv
  have hdebt' : HiddenDebt.Inv K.tg K.initial r.2 (p + 1) :=
    (ordinaryStep_probe K.tg K.initial model hcompat htrunc qx s p hB.debtInv hp_lt).1 r hr
  have hF_of_noFresh : (¬∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none) →
      F_arm' = F_arm := fun hnf => by
    dsimp only [F_arm']; cases armNow
    · rfl
    · simp only [↓reduceIte, dite_eq_right hnf]
  have hstep_inv : CoreLB K r.2 F_arm' (m + 2) x ∧ JointDebtBound K r.2 F_arm' (p + 1) := by
    have hjb_mono : ∀ {st F}, JointDebtBound K st F p → JointDebtBound K st F (p + 1) :=
      fun h => jointDebtBound_mono K (Nat.le_succ p) h
    unfold ordinaryStep at hr
    cases hparse : model.parse qx with
    | none =>
        rw [hparse] at hr; simp only at hr
        have hnoF : ¬∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none := by
          rintro ⟨f, rfl, -, -⟩
          rw [hMp] at hparse
          have hs := (parse_some_iff K.p (candidateActive) (f.input K.p)
            (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨rfl, trivial⟩
          rw [hs] at hparse; cases hparse
        rw [hF_of_noFresh hnoF]
        rcases unparsedStep_cases model qx s.known s with hstep | ⟨answer, hstep⟩
        · rw [hstep] at hr
          cases hcx : s.cache qx with
          | some u =>
              rw [readOutside_cached qx s u hcx, support_pure, Set.mem_singleton_iff] at hr
              subst hr
              exact ⟨coreLB_mono_m K (by omega) hbp.hx1 hB.coreLB, hjb_mono hB.jdb⟩
          | none =>
              rw [readOutside_fresh qx s hcx, support_map] at hr
              obtain ⟨u, _, rfl⟩ := hr
              have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
              exact ⟨coreLB_mono_m K (by omega) hbp.hx1 (coreLB_store_general K u hcx hi
                  hB.jdb hp_le_x hbp.hx1 hsec hB.coreLB),
                jointDebtBound_store_any K u hcx hi hsec hB.jdb⟩
        · rw [hstep, support_pure, Set.mem_singleton_iff] at hr
          subst hr
          exact ⟨coreLB_mono_m K (by omega) hbp.hx1 hB.coreLB, hjb_mono hB.jdb⟩
    | some q =>
        rw [hparse] at hr; simp only at hr
        obtain ⟨addr, v⟩ := q
        have hrow := hcompat.row qx (addr, v) hparse
        rw [hMi] at hrow
        rw [hMp] at hparse
        obtain ⟨hx_eq, hact⟩ := (parse_some_iff K.p (candidateActive) qx (addr, v)).1 hparse
        rw [hMi] at hr
        cases hk : s.known addr.inputCoordinate with
        | none =>
            rw [hk] at hr; simp only at hr
            set s1 := s.record (addr.inputCoordinate, v) with hs1
            cases hcx : s.cache qx with
            | some u =>
                have hnoF : ¬∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none := by
                  rintro ⟨-, -, h0, -⟩; rw [hcx] at h0; cases h0
                rw [hF_of_noFresh hnoF]
                rw [readOutside_cached qx s1 u (show s1.cache qx = some u from hcx),
                  support_pure, Set.mem_singleton_iff] at hr
                subst hr
                exact ⟨coreLB_mono_m K (show m + 1 ≤ m + 2 by omega) hbp.hx1 (coreLB_record_any K x (addr.inputCoordinate, v) hB.ctxInv hk
                    (hB.jdb _) hp_le_x hbp.hx1 hB.coreLB),
                  jointDebtBound_record_any K (addr.inputCoordinate, v) hB.jdb⟩
            | none =>
                rw [readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
                obtain ⟨u, _, rfl⟩ := hr
                have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
                have hF_in : ∀ f : FIn, qx = f.input K.p → f.outC ≠ addr.inputCoordinate := fun f hf => by
                  have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
                  rw [hs] at hparse; cases hparse; simp [FIn.outC, Address.inputCoordinate]
                have hstep1 : CoreLB K s1 F_arm' (m + 1) x ∧
                    (∀ c, fleafDebts K s1 F_arm' c ⊆ fleafDebts K s F_arm c) := by
                  cases addr with
                  | chain lay tree leaf ci st =>
                      have hnoF : ¬∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none := by
                        rintro ⟨f, hf, -, -⟩
                        have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
                        rw [hs] at hparse; cases hparse
                      rw [hF_of_noFresh hnoF]
                      exact ⟨coreLB_record_any K x ((Address.chain lay tree leaf ci st).inputCoordinate, v)
                          hB.ctxInv hk (hB.jdb _) hp_le_x hbp.hx1 hB.coreLB,
                        fleafDebts_record_sub K s F_arm _⟩
                  | fleaf index κ leaf =>
                      set f0 : FIn := ⟨index, κ, leaf, v⟩
                      have hx_f0 : qx = f0.input K.p := hx_eq
                      have hFreshF : ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none :=
                        ⟨f0, hx_f0, hcx, hk⟩
                      have hF_eq : F_arm' = if armNow then insert f0 F_arm else F_arm := by
                        dsimp only [F_arm']; cases armNow
                        · rfl
                        · simp only [↓reduceIte, dite_eq_left hFreshF]
                          rw [fleaf_inj (hFreshF.choose_spec.1.symm.trans hx_f0)]
                      rw [hF_eq]
                      have hclb := coreLB_record_fleaf_fresh K f0 (hx_f0 ▸ hcx) hk
                        (hB.debtInv.bound _) hp_le_x hbp.hx1 hB.coreLB
                      have hnofr : ∀ w, ¬K.Fr s (f0.input K.p) w := fun w ⟨hc', _⟩ => by rw [← hx_f0, hcx] at hc'; cases hc'
                      cases armNow
                      · exact ⟨hclb.1, fleafDebts_record_sub K s F_arm _⟩
                      · refine ⟨hclb.2, fun c t ⟨g, hga, hgc, w, hfr, ht⟩ => ?_⟩
                        have hg : g ≠ f0 := fun e => hnofr w (e ▸ hfr)
                        refine ⟨g, ?_, hgc, w, hfr, ht⟩
                        rcases hga with (rfl | ha) | hnr
                        · exact absurd rfl hg
                        · exact Or.inl ha
                        · exact Or.inr fun hmem => hnr (List.mem_cons_of_mem _ hmem)
                have hjb1 : JointDebtBound K s1 F_arm' (p + 1) := fun c => by
                  have hsub : jointDebts K s1 F_arm' c ⊆ insert v (jointDebts K s F_arm c) := by
                    rintro t (hd | hf)
                    · rw [hs1, debts_record] at hd
                      split_ifs at hd
                      · rcases hd with rfl | hd
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl hd)
                      · exact Or.inr (Or.inl hd)
                    · exact Or.inr (Or.inr (hstep1.2 c hf))
                  calc (jointDebts K s1 F_arm' c).encard
                      ≤ (insert v (jointDebts K s F_arm c)).encard := Set.encard_le_encard hsub
                    _ ≤ (jointDebts K s F_arm c).encard + 1 := Set.encard_insert_le _ _
                    _ ≤ (p : ℕ∞) + 1 := add_le_add (hB.jdb c) le_rfl
                    _ = ((p + 1 : ℕ) : ℕ∞) := by push_cast; rfl
                exact ⟨coreLB_store_general K u (show s1.cache qx = none from hcx) hi
                    hjb1 hp1_le_x hbp.hx1 hsec hstep1.1,
                  jointDebtBound_record_store K addr v u hcx hi hsec hrow hstep1.2 hF_in hB.jdb⟩
        | some w =>
            rw [hk] at hr; simp only at hr
            have hnoF : ¬∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none := by
              rintro ⟨f, hf, -, hkf⟩
              have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
              rw [hs] at hparse
              cases hparse
              change s.known (Address.fleaf f.index f.κ f.leaf).inputCoordinate = none at hkf
              rw [hk] at hkf; cases hkf
            rw [hF_of_noFresh hnoF]
            by_cases hveq : v = w
            · rw [ite_eq_left hveq, support_map] at hr
              obtain ⟨res, hres, rfl⟩ := hr
              cases ho : s.known (model.outgoing addr) with
              | some u =>
                  rw [sampleCoordinate_known _ s u ho, support_pure, Set.mem_singleton_iff] at hres
                  subst hres
                  exact ⟨coreLB_mono_m K (by omega) hbp.hx1 hB.coreLB, hjb_mono hB.jdb⟩
              | none =>
                  rw [sampleCoordinate_unknown _ s ho, support_map] at hres
                  obtain ⟨val, _, rfl⟩ := hres
                  exact ⟨coreLB_mono_m K (by omega) hbp.hx1 (coreLB_expose K _ val ho hB.coreLB),
                    hjb_mono (jointDebtBound_expose K _ val hB.jdb)⟩
            · rw [ite_eq_right hveq] at hr
              cases hcx : s.cache qx with
              | some u =>
                  rw [readOutside_cached qx s u hcx, support_pure, Set.mem_singleton_iff] at hr
                  subst hr
                  exact ⟨coreLB_mono_m K (by omega) hbp.hx1 hB.coreLB, hjb_mono hB.jdb⟩
              | none =>
                  rw [readOutside_fresh qx s hcx, support_map] at hr
                  obtain ⟨u, _, rfl⟩ := hr
                  have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
                  exact ⟨coreLB_mono_m K (by omega) hbp.hx1 (coreLB_store_general K u hcx hi
                      hB.jdb hp_le_x hbp.hx1 hsec hB.coreLB),
                    jointDebtBound_store_any K u hcx hi hsec hB.jdb⟩
  exact ⟨hdebt', K.inv_step model hMp hMi (.inl (.inr (.inl qx))) s hB.ctxInv r hr,
    guessCached_ordinary model qx s hB.gc r hr,
    fun c hc => by
      have hne := hB.rinv c hc
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
      rw [hext.2.1 c v hv]; simp,
    hstep_inv.1, hstep_inv.2, hP', minv_blocks hblocks hB.minv, hB.dinv,
    countInvOwn_ordinary model qx hB.cinv r hr,
    liveCachedInv_ordinary K.p data x hB.lcinv (fun q => hblocks q),
    fun f hf => by
      dsimp only [F_arm'] at hf
      by_cases hfm : f ∈ F_arm
      · have hne := hB.farmCached f hfm
        obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 hne
        rw [hext.1 _ u0 hu0]; simp
      · cases harm : armNow with
        | false => rw [harm] at hf; exact absurd hf hfm
        | true =>
            rw [harm] at hf; simp only [↓reduceIte] at hf
            split_ifs at hf with hEx
            · rcases Set.mem_insert_iff.1 hf with rfl | hfm'
              · obtain ⟨hqx, hcx, hkf⟩ := hEx.choose_spec
                have hparse : model.parse qx = some (Address.fleaf hEx.choose.index hEx.choose.κ hEx.choose.leaf, hEx.choose.v) := by
                  rw [hMp]; exact (parse_some_iff K.p (candidateActive) qx _).2 ⟨hqx, trivial⟩
                unfold ordinaryStep at hr
                rw [hparse] at hr; simp only at hr; rw [hMi] at hr
                have hkf' : s.known (Address.fleaf hEx.choose.index hEx.choose.κ hEx.choose.leaf).inputCoordinate = none := hkf
                rw [hkf'] at hr; simp only at hr
                rw [readOutside_fresh qx _ (show (s.record _).cache qx = none from hcx), support_map] at hr
                obtain ⟨u, _, rfl⟩ := hr
                rw [← hqx]; simp [DebtState.store]
              · exact absurd hfm' hfm
            · exact absurd hf hfm,
    by have := hB.hpy; omega, by have := hB.hmy; omega⟩

theorem walk_single_hit_le_one {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (p : ℝ≥0∞) (st : α → LoopWalk.St) (y0 : α) :
    ∀ (A : ℕ) (r : α), walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A r ≤ 1
  | 0, _ => by simp [walk_zero]
  | A + 1, r => by
      simp only [walk]
      cases st r with
      | hit => split_ifs <;> simp
      | miss => exact walk_single_hit_le_one σ p st y0 A (σ r)
      | fresh =>
          rw [mul_zero, zero_add]
          exact mul_le_one' tsub_le_self (walk_single_hit_le_one σ p st y0 A (σ r))

theorem gv_single_hit_le_attempts {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (p : ℝ≥0∞) (st : α → LoopWalk.St) (y0 : α) :
    ∀ A : ℕ, gv σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A ≤ (A : ℝ≥0∞)
  | 0 => by unfold gv; simp [walk_zero]
  | A + 1 => by
      unfold gv; simp only [ite_self]
      have hstep : ∀ r : α,
          walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 (A + 1) r ≤
            (if r = y0 then (1 : ℝ≥0∞) else 0) +
              walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A (σ r) := fun r => by
        by_cases hr : r = y0
        · rw [ite_eq_left hr]
          exact (walk_single_hit_le_one σ p st y0 (A + 1) r).trans le_self_add
        · rw [ite_eq_right hr, zero_add]
          simp only [walk]
          cases st r with
          | hit => rw [ite_eq_right hr]; exact bot_le
          | miss => exact le_rfl
          | fresh => rw [mul_zero, zero_add]; exact mul_le_of_le_one_left' tsub_le_self
      calc ∑ r : α, walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 (A + 1) r
          ≤ ∑ r : α, ((if r = y0 then (1 : ℝ≥0∞) else 0) +
              walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A (σ r)) :=
            Finset.sum_le_sum fun r _ => hstep r
        _ = (∑ r : α, if r = y0 then (1 : ℝ≥0∞) else 0) +
              ∑ r : α, walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A (σ r) := Finset.sum_add_distrib
        _ = 1 + gv σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A := by
            rw [Finset.sum_ite_eq' Finset.univ y0, ite_eq_left (Finset.mem_univ _)]
            unfold gv; simp only [ite_self]; congr 1
            exact Equiv.sum_comp σ (fun r => walk σ p st (fun ρ => if ρ = y0 then 1 else 0) 0 0 A r)
        _ ≤ 1 + (A : ℝ≥0∞) := add_le_add le_rfl (gv_single_hit_le_attempts σ p st y0 A)
        _ = ((A + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- When `NearAny (livePV K.p data s L P) d` holds, the probability under `termP` that `NearAny`
becomes false (via `erasePair` on the witnessing pair `(m0, ρ0)`) is at most `cNearDrop = digestAttemptLimit * ν`! -/
theorem termP_notNear_le_cNearDrop (hw : wbar ≤ 1) {s : State} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {n k : ℕ}
    (hM : MInv K.p data s Ms)
    (hNear : NearAny (livePV K.p data s L P) d) :
    termP K.p data wbar s Ms L (fun P' e => if NearAny P' e then 0 else 1) (livePV K.p data s L P) d n k ≤
      cNearDrop := by
  obtain ⟨pv, hpv, hnear_pv⟩ := hNear
  set m0 := pv.1.1 with hm0
  set G0 : List PV → Multiset View → ℝ≥0∞ := fun P' e => if NearAny P' e then 0 else 1
  have hvo_le1 : ∀ n' I P' e, virtualOnce Finset.univ wbar (G0 P') n' I e ≤ 1 := fun n' I P' e => by
    have h1 : ∀ e', G0 P' e' ≤ 1 := fun e' => by dsimp only [G0]; split_ifs <;> simp
    have hconst := virtualOnce_const Finset.univ_nonempty hw (1 : ℝ≥0∞) n' I e
    rw [← hconst]
    exact virtualOnce_mono_base (fun e' => h1 e') n' I e
  have hvo_zero : ∀ n' I P' e, pv ∈ P' → d ≤ e → virtualOnce Finset.univ wbar (G0 P') n' I e = 0 := by
    intro n' I P' e hmem he
    have h0 : ∀ e', d ≤ e' → G0 P' e' = 0 := fun e' he' => by
      dsimp only [G0]
      have hna : NearAny P' e' := ⟨pv, hmem, let ⟨κ, hκ⟩ := hnear_pv; ⟨κ, fun κ' hne => treeCovered_mono he' (hκ κ' hne)⟩⟩
      rw [ite_eq_left hna]
    have hfresh0 : ∀ m e', d ≤ e' → fresh Finset.univ (G0 P') m e' = 0 := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih =>
          intro e' he'
          simp only [fresh]
          have hfun : (fun u : View => fresh Finset.univ (G0 P') m (e' + {u})) = fun _ => 0 :=
            funext fun u => ih (e' + {u}) (he'.trans le_self_add)
          rw [hfun, freshAvg_const _ Finset.univ_nonempty]
    have hslot0 : ∀ (coins : List (ℝ≥0∞ × Multiset View)) e', d ≤ e' →
        slotValue (fresh Finset.univ (G0 P') n') e' coins = 0 := by
      intro coins
      induction coins with
      | nil => exact hfresh0 n'
      | cons c rest ih =>
          intro e' he'
          simp only [slotValue, ih (e' + c.2) (he'.trans le_self_add), ih e' he', mul_zero, add_zero]
    exact hslot0 (itemCoins wbar I) e he
  have hgrpP_le_const : ∀ (m' : Message) (H : List PV → Multiset View → ℝ≥0∞) (C : ℝ≥0∞) (P' : List PV) (e : Multiset View),
      (∀ P'' e'', H P'' e'' ≤ C) → grpP K.p data s m' H P' e ≤ C := fun m' H C P' e hH =>
    (grpP_le_of_le (parameter := K.p) (data := data) s m' hH P' e).trans
      (le_of_eq (grpP_const (parameter := K.p) (data := data) s m' C P' e))
  have hgrp_le1 : ∀ (ms : List Message) (I : List View) (P' : List PV) (e : Multiset View),
      grpAllP K.p data s ms (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' e ≤ 1 := by
    intro ms I
    induction ms with
    | nil => intro P' e; exact hvo_le1 n I P' e
    | cons m' ms' ih =>
        intro P' e
        simp only [grpAllP]
        exact hgrpP_le_const m' _ 1 P' e (fun P'' e'' => ih P'' e'')
  have hcard_inv : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ν := by
    have hcard : Fintype.card Randomness = 2 ^ digestBits := by
      simp [Randomness, Digest, digestBits]
    rw [hcard, nu_eq_one_div_space, one_div]; unfold space; norm_cast
  have hgrp_bd : ∀ (ms : List Message), ms.Nodup → ∀ (I : List View) (P' : List PV) (e : Multiset View),
      pv ∈ P' → d ≤ e →
      grpAllP K.p data s ms (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' e ≤
        if m0 ∈ ms then cNearDrop else 0 := by
    intro ms hnd I
    induction ms with
    | nil =>
        intro P' e hmem he; simp only [List.not_mem_nil, ite_false]
        exact le_of_eq (hvo_zero n I P' e hmem he)
    | cons m' ms' ih =>
        obtain ⟨hm'_not, hnd'⟩ := List.nodup_cons.1 hnd
        intro P' e hmem he
        simp only [grpAllP]
        by_cases hmeq : m' = m0
        · subst hmeq
          simp only [List.mem_cons, true_or, ite_true]
          have hfresh0 : ∀ v : View, grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' (e + {v}) = 0 := fun v =>
            le_antisymm ((ih hnd' P' (e + {v}) hmem (he.trans le_self_add)).trans (by rw [ite_eq_right hm'_not])) bot_le
          have hbase0 : grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' e = 0 :=
            le_antisymm ((ih hnd' P' e hmem he).trans (by rw [ite_eq_right hm'_not])) bot_le
          have hpool_hit : ∀ ρ : Randomness, grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'')
              (erasePair P' (m0, ρ)) (e + {pview K.p data s (m0, ρ)}) ≤
              if ρ = pv.1.2 then 1 else 0 := fun ρ => by
            by_cases hρ : ρ = pv.1.2
            · rw [ite_eq_left hρ]; exact hgrp_le1 ms' I _ _
            · rw [ite_eq_right hρ]
              refine (ih hnd' (erasePair P' (m0, ρ)) (e + {pview K.p data s (m0, ρ)})
                (mem_erasePair_iff.2 ⟨hmem, fun heq => hρ (congrArg Prod.snd heq).symm⟩)
                (he.trans le_self_add)).trans ?_
              rw [ite_eq_right hm'_not]
          unfold grpP cNearDrop
          rw [hcard_inv, mul_comm]
          refine mul_le_mul_left ?_ _
          refine (gv_mono (stOf K.p data m0 s) hpool_hit (le_of_eq hbase0) ?_ digestAttemptLimit).trans
            (gv_single_hit_le_attempts nextRand landing (stOf K.p data m0 s) pv.1.2 digestAttemptLimit)
          simp_rw [hfresh0]; rw [freshAvg_const _ Finset.univ_nonempty]
        · have hmem_cons : (m0 ∈ m' :: ms') ↔ (m0 ∈ ms') := by simp [Ne.symm hmeq]
          simp only [hmem_cons]
          set C := if m0 ∈ ms' then cNearDrop else 0
          have hfr_le : ∀ v : View, grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' (e + {v}) ≤ C :=
            fun v => ih hnd' P' (e + {v}) hmem (he.trans le_self_add)
          have hpool_le : ∀ ρ'', grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'')
              (erasePair P' (m', ρ'')) (e + {pview K.p data s (m', ρ'')}) ≤ C :=
            fun ρ'' => ih hnd' (erasePair P' (m', ρ'')) (e + {pview K.p data s (m', ρ'')})
              (mem_erasePair_iff.2 ⟨hmem, fun heq => hmeq (congrArg Prod.fst heq).symm⟩) (he.trans le_self_add)
          have hbase_le : grpAllP K.p data s ms'
              (fun P'' e'' => virtualOnce Finset.univ wbar (G0 P'') n I e'') P' e ≤ C :=
            ih hnd' P' e hmem he
          have hgrpC : grpP K.p data s m' (fun _ _ => C) P' e = C :=
            grpP_const (parameter := K.p) (data := data) s m' C P' e
          rw [← hgrpC]
          unfold grpP
          refine mul_le_mul_right (gv_mono (stOf K.p data m' s) hpool_le hbase_le
            (freshAvg_mono _ fun v _ => hfr_le v) digestAttemptLimit) _
  have hC_le : (if m0 ∈ live L Ms then cNearDrop else 0) ≤ cNearDrop := by split_ifs <;> simp
  unfold termP termBaseP
  rw [← creations_const (U := (Finset.univ : Finset View)) Finset.univ_nonempty ForsPrice.landing_le_one
    cNearDrop k []]
  exact creations_mono (fun I => (hgrp_bd (live L Ms) (live_nodup L hM.nodup) I _ d hpv le_rfl).trans hC_le) k []

theorem coreWeightB_readOutside_fleaf_tracked (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn) (r : ℕ)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none)
    (hk : K.tg.kind (f.input K.p) = .none) (htrack : f ∈ F_arm ∨ ¬Ctx.Recd s f) :
    (∀ u, (K.Armed (s.store (f.input K.p) u) ↔ K.Armed s) ∧
      K.contactCount (s.store (f.input K.p) u) = K.contactCount s) ∧
    (1 - 1 / space) * coreWeightB K s F_arm (r + 1) ≤
      ∑' res, Pr{let y ← readOutside (f.input K.p) s}[y = res] * coreWeightB K res.2 F_arm r := by
  have hfacts : ∀ u, (K.Armed (s.store (f.input K.p) u) ↔ K.Armed s) ∧
      K.contactCount (s.store (f.input K.p) u) = K.contactCount s := fun u =>
    let h := wots_ua_store_fleaf K f u hx hi
    ⟨h.2.1, h.2.2.1⟩
  refine ⟨hfacts, ?_⟩
  rw [readOutside_fresh _ s hx, OracleComp.tsum_prEvent_map_mul]
  have hcc : ∀ u, ccFactor K (s.store (f.input K.p) u) r = ccFactor K s r := fun u => by
    unfold ccFactor; rw [(hfacts u).2]
  have hcc_le : ccFactor K s (r + 1) ≤ ccFactor K s r := ccFactor_anti_r K s r
  have hcw := coreWeight_readOutside_fleaf_tracked K F_arm f hx hi hk htrack
  rw [readOutside_fresh _ s hx, OracleComp.tsum_prEvent_map_mul] at hcw
  unfold coreWeightB
  calc (1 - 1 / space) * (coreWeight K s F_arm * ccFactor K s (r + 1))
      = ((1 - 1 / space) * coreWeight K s F_arm) * ccFactor K s (r + 1) := by ring
    _ ≤ (∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          coreWeight K (s.store (f.input K.p) u) F_arm) * ccFactor K s r :=
        mul_le_mul' hcw hcc_le
    _ = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (coreWeight K (s.store (f.input K.p) u) F_arm * ccFactor K (s.store (f.input K.p) u) r) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun u => by rw [hcc u]; ring

/-- Helper for unrecorded `readOutside qx s` survival in `ordinaryStep`! -/
theorem ordinary_read_noRec_survival
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hbp : BellmanParams x s_cap B_min)
    {s : St} {F_arm F_arm' : Set FIn} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {m p y : ℕ}
    (hB : BellmanInv K data x model s F_arm P Ms L d R m p (y + 1))
    (hnw : ¬K.WotsBad s)
    (qx : HashInput)
    (hFeq : F_arm' = F_arm) (hstep_eq : ordinaryStep model qx s.known s = readOutside qx s) :
    let step := ordinaryStep model qx s.known s
    let Ws := coreWeightB K s F_arm (y + 1)
    let Wm := ∑' r, Pr{let z ← step}[z = r] * coreWeightB K r.2 F_arm' y
    let Wu := ∑' r, Pr{let z ← step}[z = r] * (if K.Armed r.2 then 0 else coreWeightB K r.2 F_arm' y)
    (K.Armed s → probeFactor p * (1 - 1 / space) * Ws ≤ Wm) ∧
    (¬K.Armed s → ∀ P' e, Ws * SBellmanU s_cap B_min p (y + 1) P' e ≤
      Wm * SOnlyA (p + 1) y P' e + Wu * SDelta s_cap B_min y P' e) := by
  intro step Ws Wm Wu
  have hpy_lt : (p + y + 1 : ℝ) < spaceReal := by
    have : ((p + (y + 1) : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  have hp_le_x : p ≤ x := by have := hB.hpy; omega
  have hp1_lt : (p : ℝ) + 1 < spaceReal := by
    have : (0 : ℝ) ≤ y := Nat.cast_nonneg y; linarith
  have hp_lt : (p : ℝ) < spaceReal := by linarith
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p hp_lt
  have hpf_1sp : probeFactor p * (1 - 1 / space) ≤ 1 - 1 / space := mul_le_of_le_one_left' hpf1
  have hpf_fresh_le1 : probeFactor p * (1 - 1 / space) ≤ 1 := hpf_1sp.trans tsub_le_self
  have hA_p1 : ∀ u, bellmanA p (y + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) y u :=
    fun u => bellmanA_probe p y u hpy_lt
  have hA_p0_1 : ∀ u, bellmanA p (y + 1) u ≤ (1 - 1 / space) * bellmanA (p + 1) y u := fun u =>
    (hA_p1 u).trans (mul_le_mul_left hpf_1sp _)
  have hpf_nu : probeFactor p * (1 - 1 / space) + (1 - 1 / space) * ν ≤ 1 - 1 / space := by
    calc probeFactor p * (1 - 1 / space) + (1 - 1 / space) * ν
        = (probeFactor p + ν) * (1 - 1 / space) := by ring
      _ ≤ 1 * (1 - 1 / space) := mul_le_mul_left (probeFactor_add_nu_le_one p hp_lt) _
      _ = 1 - 1 / space := one_mul _
  have h2inv_le_one : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have h1_sub_1sp : (1 : ℝ≥0∞) - (1 - 1 / space) = ν := by
    rw [← nu_eq_one_div_space, ENNReal.sub_sub_cancel ENNReal.one_ne_top nu_le_one]
  have hua_gap : (1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * ν = uaFactor := by
    have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
    have hsp_eq : space = ENNReal.ofReal spaceReal := by
      unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnu_eq : ν = ENNReal.ofReal (1 / spaceReal) := by
      rw [nu_eq_one_div_space, hsp_eq, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_one]
    have hv_le1 : 1 / spaceReal ≤ 1 := by
      rw [div_le_one hsp]; unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    have h1sp : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
      rw [← nu_eq_one_div_space, hnu_eq, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    have hua : uaFactor = ENNReal.ofReal (1 - 1 / (2 * spaceReal)) := by
      unfold uaFactor
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hsp_eq]
    have h2i : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    rw [h1sp, hnu_eq, h2i, hua, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1; ring
  have h1_sub_ua : 1 - uaFactor ≤ ν := by
    unfold uaFactor
    have hdiv_le1 : (1 : ℝ≥0∞) / (2 * space) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top), one_mul]
      calc (1 : ℝ≥0∞) ≤ space := by unfold space; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
        _ ≤ 2 * space := le_mul_of_one_le_left bot_le (by norm_num)
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hdiv_le1]
    rw [nu_eq_one_div_space, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top)]
    calc (1 : ℝ≥0∞) = (1 / space) * space := by
          rw [one_div, ENNReal.inv_mul_cancel (by unfold space; simp) (by unfold space; simp)]
      _ ≤ (1 / space) * (2 * space) := mul_le_mul_right (le_mul_of_one_le_left bot_le (by norm_num)) _
  have hcap_of_isA : ∀ {facU gap : ℝ≥0∞}, 1 - facU ≤ 3 * ν →
      (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ gap →
      s_cap * ν + (1 - facU) * deltaCap B_min ≤ gap * B_min * ν := fun {facU gap} h1u hgap => by
    calc s_cap * ν + (1 - facU) * deltaCap B_min
        ≤ s_cap * ν + (3 * ν) * deltaCap B_min := add_le_add le_rfl (mul_le_mul_left h1u _)
      _ = (s_cap + 3 * deltaCap B_min) * ν := by ring
      _ ≤ ((2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min) * ν := mul_le_mul_left hbp.hsCap_isA _
      _ ≤ (gap * B_min) * ν := mul_le_mul_left (mul_le_mul_left hgap _) _
  have hcap_of_isB : ∀ {facU gap : ℝ≥0∞}, 1 - facU ≤ 3 * ν →
      probeFactor x * ccStep ^ x ≤ gap →
      s_cap * ν + (1 - facU) * deltaCap B_min ≤ gap * B_min * ν := fun {facU gap} h1u hgap => by
    calc s_cap * ν + (1 - facU) * deltaCap B_min
        ≤ s_cap * ν + (3 * ν) * deltaCap B_min := add_le_add le_rfl (mul_le_mul_left h1u _)
      _ = (s_cap + 3 * deltaCap B_min) * ν := by ring
      _ ≤ (probeFactor x * ccStep ^ x * B_min) * ν := mul_le_mul_left hbp.hsCap_isB _
      _ ≤ (gap * B_min) * ν := mul_le_mul_left (mul_le_mul_left hgap _) _
  have h2inv_le1 : (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ 1 - 1 / space := by
    rw [← nu_eq_one_div_space]
    calc (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ 1 * (1 - ν) * 1 :=
          mul_le_mul' (mul_le_mul_left h2inv_le_one _) (probeFactor_le_one x hbp.hx1)
      _ = 1 - ν := by ring
  have h2inv_le_half : (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc _ = (2 : ℝ≥0∞)⁻¹ * ((1 - ν) * probeFactor x) := by ring
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_right (mul_le_one' tsub_le_self (probeFactor_le_one x hbp.hx1)) _
      _ = _ := mul_one _
  have hnu_le_3nu : ν ≤ 3 * ν := (one_mul ν).symm.le.trans (mul_le_mul_left (by norm_num) ν)
  cases hcx : s.cache qx with
  | some u =>
      have hWm_ge : Ws ≤ Wm := by
        dsimp only [Ws, Wm, step]
        rw [hstep_eq, readOutside_cached qx s u hcx, OracleComp.tsum_prEvent_pure_mul, hFeq]
        exact mul_le_mul_right (ccFactor_anti_r K s y) _
      have hWu_ge : ¬K.Armed s → Ws ≤ Wu := fun hna => by
        dsimp only [Ws, Wu, step]
        rw [hstep_eq, readOutside_cached qx s u hcx, OracleComp.tsum_prEvent_pure_mul, ite_eq_right hna, hFeq]
        exact mul_le_mul_right (ccFactor_anti_r K s y) _
      refine ⟨fun _ => (mul_le_of_le_one_left' hpf_fresh_le1).trans hWm_ge, fun hna P' e => ?_⟩
      exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl)
        (by rw [one_mul]; exact hWm_ge) (by rw [one_mul]; exact hWu_ge hna) le_rfl le_rfl
        hA_p0_1 (by rw [nu_eq_one_div_space, one_mul, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)])
        (by rw [tsub_self, zero_mul, add_zero, one_mul]; exact mul_le_mul_left hbp.sCap_le_Bmin _) P' e
  | none =>
      have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
      by_cases hA : ∃ l i, Retained l ∧ K.IsA l i qx
      · obtain ⟨l, i, hl, hA⟩ := hA
        have hk := hsec qx (K.secondOrder_of_isA hA)
        obtain ⟨hfacts, hmean⟩ := coreWeightB_readOutside_isA K F_arm y hcx hi hl hA hk
        have hmean' : (if K.Armed s then (1 - 1 / space) else uaFactor) * Ws ≤ Wm := by
          dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]; exact hmean
        refine ⟨fun harm => by rw [ite_eq_left harm] at hmean'; exact (mul_le_mul_left hpf_1sp _).trans hmean',
          fun hna P' e => ?_⟩
        rw [ite_eq_right hna] at hmean'
        have hWu_ge : uaFactor * Ws ≤ Wu := by
          refine hmean'.trans (tsum_le_tsum fun r => ?_)
          by_cases hr : r ∈ support step
          · dsimp only [step] at hr; rw [hstep_eq, readOutside_fresh qx s hcx, support_map] at hr
            obtain ⟨u, _, rfl⟩ := hr
            rw [ite_eq_right (fun ha' => hna ((hfacts u).1 ha'))]
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
        exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hmean' hWu_ge tsub_le_self tsub_le_self
          hA_p0_1 (le_of_eq hua_gap) (hcap_of_isA (h1_sub_ua.trans hnu_le_3nu) h2inv_le_half) P' e
      by_cases hBcase : ∃ l i v, Retained l ∧ K.IsB l i v qx
      · obtain ⟨l, i, v, hl, hB'⟩ := hBcase
        have hk := hsec qx (K.secondOrder_of_isB hB')
        obtain ⟨hBL, hNBL⟩ := coreWeightB_readOutside_isB K F_arm y hcx hi hl hB' hk
        by_cases hbl : K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨
            ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
        · obtain ⟨hfacts, hmean⟩ := hBL hbl
          have hfac_ge : 1 - 1 / space ≤ if v ∈ K.AAns s l i then (1 - 1 / space) / uaFactor else 1 - 1 / space := by
            split_ifs
            · exact le_self_add.trans one_sub_nu_div_uaFactor_ge
            · exact le_rfl
          have hmean1 : (1 - 1 / space) * Ws ≤ Wm := by
            dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]
            exact (mul_le_mul_left hfac_ge _).trans hmean
          refine ⟨fun _ => (mul_le_mul_left hpf_1sp _).trans hmean1, fun hna P' e => ?_⟩
          have hWu_ge : (1 - 1 / space) * Ws ≤ Wu := by
            refine hmean1.trans (tsum_le_tsum fun r => ?_)
            by_cases hr : r ∈ support step
            · dsimp only [step] at hr; rw [hstep_eq, readOutside_fresh qx s hcx, support_map] at hr
              obtain ⟨u, _, rfl⟩ := hr
              rw [ite_eq_right (fun ha' => hna ((hfacts u).1 ha'))]
            · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
          exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hmean1 hWu_ge tsub_le_self tsub_le_self
            hA_p1 hpf_nu (hcap_of_isA (h1_sub_1sp.le.trans hnu_le_3nu) h2inv_le1) P' e
        · obtain ⟨hmean, hmeanU⟩ := hNBL hbl
          have hmean' : ((1 - (1 - ccStep ^ y) * ν) * (if K.contactCount s = 0 then 1 else 0) +
                (1 - 1 / space) * (if K.contactCount s = 0 then 0 else 1)) * Ws ≤ Wm := by
            dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]; exact hmean
          have hmeanU' : ¬K.Armed s → (1 - 1 / space) * Ws ≤ Wu := fun hna => by
            dsimp only [Ws, Wu, step]; rw [hstep_eq, hFeq]; exact hmeanU hna
          refine ⟨fun _ => ?_, fun hna P' e => ?_⟩
          · have hge : (1 - 1 / space) ≤ (1 - (1 - ccStep ^ y) * ν) * (if K.contactCount s = 0 then 1 else 0) +
                (1 - 1 / space) * (if K.contactCount s = 0 then 0 else 1) := by
              split_ifs
              · simp only [mul_one, mul_zero, add_zero, nu_eq_one_div_space]
                exact tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) 1
              · simp
            exact (mul_le_mul_left (hpf_1sp.trans hge) _).trans hmean'
          · have hcc0 : K.contactCount s = 0 := contactCount_eq_zero_of_not_armed K hnw hna
            simp only [hcc0, ite_true, ite_false, mul_one, mul_zero, add_zero] at hmean'
            have hcc_le : ccStep ^ x ≤ ccStep ^ y :=
              pow_le_pow_of_le_one bot_le ccStep_le_one (by have := hB.hpy; omega)
            have hgap : (1 - 1 / space) + ccStep ^ x * ν ≤ 1 - (1 - ccStep ^ y) * ν := by
              have hcc1 : ccStep ^ y ≤ 1 := pow_le_one' ccStep_le_one y
              have h1 : (1 - 1 / space) + ccStep ^ y * ν = 1 - (1 - ccStep ^ y) * ν := by
                refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self nu_le_one)) ?_
                calc (1 - 1 / space) + ccStep ^ y * ν + (1 - ccStep ^ y) * ν
                    = (1 - 1 / space) + (ccStep ^ y + (1 - ccStep ^ y)) * ν := by ring
                  _ = (1 - 1 / space) + 1 / space := by rw [add_tsub_cancel_of_le hcc1, one_mul, nu_eq_one_div_space]
                  _ = 1 := tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)
              rw [← h1]; exact add_le_add le_rfl (mul_le_mul_left hcc_le _)
            exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hmean' (hmeanU' hna) tsub_le_self tsub_le_self
              hA_p0_1 hgap (hcap_of_isB (h1_sub_1sp.le.trans hnu_le_3nu)
                (mul_le_of_le_one_left' (probeFactor_le_one x hbp.hx1))) P' e
      by_cases hE : ∃ (l : OtsKey) (msg : HashInput) (ctr : Counter), Retained l ∧ msg.length = hashBytes ∧
          qx = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr
      · obtain ⟨l, msg, ctr, hl, hm, hxE⟩ := hE
        obtain ⟨-, hmean, hmeanU⟩ := coreWeightB_readOutside_isEnc K F_arm y hcx hB.debtInv.prepared hB.debtInv.finite hl hm hxE
        have hmean' : (1 - 1 / space) * Ws ≤ Wm := by dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]; exact hmean
        have hmeanU' : ¬K.Armed s → (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * Ws ≤ Wu := fun hna => by
          dsimp only [Ws, Wu, step]; rw [hstep_eq, hFeq]; exact hmeanU hna
        refine ⟨fun _ => (mul_le_mul_left hpf_1sp _).trans hmean', fun hna P' e => ?_⟩
        exact survival_step_unarmed_enc hbp hB.hpy hmean' (hmeanU' hna) P' e
      by_cases hF : ∃ f : FIn, qx = f.input K.p
      · obtain ⟨f0, rfl⟩ := hF
        have hk := hsec _ (Or.inr ⟨f0.index, f0.κ, f0.leaf, f0.v, rfl⟩)
        have hnrec : ¬Ctx.Recd s f0 := fun hrec => by
          obtain ⟨y0, a, v0, hp0', hg0', hc0'⟩ := hB.gc (f0.inC, f0.v) hrec
          have heq := K.input_of_guess model hMp hMi hp0' hg0'.symm
          exact hc0' (heq ▸ hcx)
        obtain ⟨hfacts, hmean⟩ := coreWeightB_readOutside_fleaf_tracked K F_arm f0 y hcx hi hk (Or.inr hnrec)
        have hmean' : (1 - 1 / space) * Ws ≤ Wm := by dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]; exact hmean
        refine ⟨fun _ => (mul_le_mul_left hpf_1sp _).trans hmean', fun hna P' e => ?_⟩
        have hWu_ge : (1 - 1 / space) * Ws ≤ Wu := by
          refine hmean'.trans (tsum_le_tsum fun r => ?_)
          by_cases hr : r ∈ support step
          · dsimp only [step] at hr; rw [hstep_eq, readOutside_fresh _ s hcx, support_map] at hr
            obtain ⟨u, _, rfl⟩ := hr
            rw [ite_eq_right (fun ha' => hna ((hfacts u).1.1 ha'))]
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
        exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hmean' hWu_ge tsub_le_self tsub_le_self
          hA_p1 hpf_nu (hcap_of_isA (h1_sub_1sp.le.trans hnu_le_3nu) h2inv_le1) P' e
      · obtain ⟨hfacts, hmean⟩ := coreWeightB_readOutside_other K F_arm y hcx hB.debtInv.prepared
          (fun l hl => ⟨fun i h => hA ⟨l, i, hl, h⟩, fun i v h => hBcase ⟨l, i, v, hl, h⟩⟩)
          (fun l msg ctr hl hm h => hE ⟨l, msg, ctr, hl, hm, h⟩) (fun f h => hF ⟨f, h⟩)
        have hmean' : (1 - 1 / space) * Ws ≤ Wm := by dsimp only [Ws, Wm, step]; rw [hstep_eq, hFeq]; exact hmean
        refine ⟨fun _ => (mul_le_mul_left hpf_1sp _).trans hmean', fun hna P' e => ?_⟩
        have hWu_ge : (1 - 1 / space) * Ws ≤ Wu := by
          refine hmean'.trans (tsum_le_tsum fun r => ?_)
          by_cases hr : r ∈ support step
          · dsimp only [step] at hr; rw [hstep_eq, readOutside_fresh qx s hcx, support_map] at hr
            obtain ⟨u, _, rfl⟩ := hr
            rw [ite_eq_right (fun ha' => hna ((hfacts u).1.1 ha'))]
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
        exact survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hmean' hWu_ge tsub_le_self tsub_le_self
          hA_p1 hpf_nu (hcap_of_isA (h1_sub_1sp.le.trans hnu_le_3nu) h2inv_le1) P' e

/-- Helper for fresh `fleaf` survival in `ordinaryStep`! -/
theorem ordinary_fleaf_survival
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hbp : BellmanParams x s_cap B_min)
    {s : St} {F_arm : Set FIn} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {m p y : ℕ}
    (hB : BellmanInv K data x model s F_arm P Ms L d R m p (y + 1))
    (qx : HashInput) (f0 : FIn)
    (hx_eq : qx = f0.input K.p) (hcx : s.cache qx = none) (hk : s.known f0.inC = none)
    (hstep_q : ordinaryStep model qx s.known s = readOutside qx (s.record (f0.inC, f0.v))) :
    let Ppv := livePV K.p data s L P
    let armNow : Bool := decide (K.Armed s ∨ (¬signatureLimit < L.length ∧ NearAny Ppv d))
    let FreshF : Prop := ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none
    let F_arm' : Set FIn := if armNow then (if h : FreshF then insert h.choose F_arm else F_arm) else F_arm
    let step := ordinaryStep model qx s.known s
    let Ws := coreWeightB K s F_arm (y + 1)
    let Wm := ∑' r, Pr{let z ← step}[z = r] * coreWeightB K r.2 F_arm' y
    let Wu := ∑' r, Pr{let z ← step}[z = r] * (if K.Armed r.2 then 0 else coreWeightB K r.2 F_arm' y)
    (K.Armed s → probeFactor p * (1 - 1 / space) * Ws ≤ Wm) ∧
    (¬K.Armed s →
      (armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF →
        (∀ r ∈ support step, ¬K.Armed r.2) ∧ probeFactor p * Ws ≤ Wm) ∧
      (¬(armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF) →
        ∀ (P' : List PV) (e : Multiset View),
          Ws * SBellmanU s_cap B_min p (y + 1) P' e ≤
            Wm * SOnlyA (p + 1) y P' e + Wu * SDelta s_cap B_min y P' e +
              (if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                (s_cap + 3 * deltaCap B_min) * ν else 0))) := by
  intro Ppv armNow FreshF F_arm' step Ws Wm Wu
  have hpy_lt : (p + y + 1 : ℝ) < spaceReal := by
    have : ((p + (y + 1) : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  have hp_le_x : p ≤ x := by have := hB.hpy; omega
  have hp_lt : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hp_le_x) hbp.hx1
  have hpf_le_p : probeFactor x ≤ probeFactor p := probeFactor_anti hp_le_x hbp.hx1
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p hp_lt
  have hpf_fresh_le1 : probeFactor p * (1 - 1 / space) ≤ 1 := (mul_le_of_le_one_left' hpf1).trans tsub_le_self
  have hA_p1 : ∀ u, bellmanA p (y + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) y u :=
    fun u => bellmanA_probe p y u hpy_lt
  have h2inv_le_one : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have h1_sub_1sp : (1 : ℝ≥0∞) - (1 - 1 / space) = ν := by
    rw [← nu_eq_one_div_space, ENNReal.sub_sub_cancel ENNReal.one_ne_top nu_le_one]
  have h1_sub_pf : 1 - probeFactor p ≤ 2 * ν := one_sub_probeFactor_le hp_le_x hbp.hx
  have h1_sub_pf1sp : 1 - probeFactor p * (1 - 1 / space) ≤ 3 * ν :=
    (one_sub_mul_le_add hpf1 tsub_le_self).trans (by
      rw [h1_sub_1sp]; calc (1 - probeFactor p) + ν ≤ 2 * ν + ν := add_le_add h1_sub_pf le_rfl
        _ = 3 * ν := by ring)
  have h2inv_le_pf : (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ probeFactor p :=
    (mul_le_mul_left (mul_le_one' h2inv_le_one tsub_le_self) _).trans (by rw [one_mul]; exact hpf_le_p)
  have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
  set s1 := s.record (f0.inC, f0.v) with hs1
  have hFreshF : FreshF := ⟨f0, hx_eq, hcx, hk⟩
  have hf0_not : f0 ∉ F_arm := fun hm => hB.farmCached f0 hm (hx_eq ▸ hcx)
  have hkind : K.tg.kind (f0.input K.p) = .none := hsec _ (Or.inr ⟨f0.index, f0.κ, f0.leaf, f0.v, rfl⟩)
  have hF_eq : F_arm' = if armNow then insert f0 F_arm else F_arm := by
    dsimp only [F_arm']; cases armNow
    · rfl
    · simp only [↓reduceIte, dite_eq_left hFreshF]
      rw [fleaf_inj (hFreshF.choose_spec.1.symm.trans hx_eq)]
  have hrec := coreWeightB_record_fleaf_fresh K F_arm (y + 1) f0 (hx_eq ▸ hcx) hk
    p (hB.debtInv.bound _) hp_lt
  have hst_w : ∀ u, (K.Armed (s1.store (f0.input K.p) u) ↔ K.Armed s1) ∧
      K.contactCount (s1.store (f0.input K.p) u) = K.contactCount s1 := fun u =>
    let h := wots_ua_store_fleaf K f0 u (hx_eq ▸ hcx) (hx_eq ▸ hi)
    ⟨h.2.1, h.2.2.1⟩
  refine ⟨fun harm => ?_, fun hna => ?_⟩
  · have ha_t : armNow = true := by dsimp only [armNow]; simp [harm]
    have hF_ins : F_arm' = insert f0 F_arm := by rw [hF_eq, ha_t]; simp
    obtain ⟨-, hmean⟩ := coreWeightB_readOutside_fleaf_tracked K (s := s1) (insert f0 F_arm) f0 y
      (show s1.cache (f0.input K.p) = none from hx_eq ▸ hcx) (hx_eq ▸ hi) hkind (Or.inl (Set.mem_insert f0 F_arm))
    dsimp only [Ws, Wm, step]; rw [hF_ins, hstep_q, hx_eq]
    calc probeFactor p * (1 - 1 / space) * coreWeightB K s F_arm (y + 1)
        = (1 - 1 / space) * (probeFactor p * coreWeightB K s F_arm (y + 1)) := by ring
      _ ≤ (1 - 1 / space) * coreWeightB K s1 (insert f0 F_arm) (y + 1) := mul_le_mul_right hrec.2 _
      _ ≤ _ := hmean
  · by_cases hcond : armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF
    · refine ⟨fun _ => ?_, fun hnc => absurd hcond hnc⟩
      have hF_same : F_arm' = F_arm := by rw [hF_eq, hcond.1]; simp
      have hna_r : ∀ r ∈ support step, ¬K.Armed r.2 := fun r hr => by
        dsimp only [step] at hr
        rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
        obtain ⟨u, _, rfl⟩ := hr
        rw [hx_eq]; exact fun ha' => hna ((hst_w u).1.1 ha')
      refine ⟨hna_r, ?_⟩
      dsimp only [Ws, Wm, step]
      rw [hF_same, hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx),
        OracleComp.tsum_prEvent_map_mul]
      refine hrec.1.trans ?_
      calc coreWeightB K s1 F_arm (y + 1)
          = ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
              coreWeightB K s1 F_arm (y + 1) := by
            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
        _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (by
            rw [hx_eq]; unfold coreWeightB
            rw [coreWeight_store_fleaf_untracked K F_arm f0 u (hx_eq ▸ hcx) (hx_eq ▸ hi)
              hkind hf0_not List.mem_cons_self]
            exact mul_le_mul_right ((ccFactor_anti_r K s1 y).trans
              (by unfold ccFactor; rw [(hst_w u).2])) _) _
    · refine ⟨fun hc => absurd hc hcond, fun _ P' e => ?_⟩
      cases harm : armNow with
      | true =>
          have hN : ¬signatureLimit < L.length ∧ NearAny Ppv d := by
            dsimp only [armNow] at harm; rw [decide_eq_true_eq] at harm; exact harm.resolve_left hna
          have hF_ins : F_arm' = insert f0 F_arm := by rw [hF_eq, harm]; simp
          obtain ⟨-, hmean⟩ := coreWeightB_readOutside_fleaf_tracked K (s := s1) (insert f0 F_arm) f0 y
            (show s1.cache (f0.input K.p) = none from hx_eq ▸ hcx) (hx_eq ▸ hi) hkind (Or.inl (Set.mem_insert f0 F_arm))
          have hWm_ge : probeFactor p * (1 - 1 / space) * Ws ≤ Wm := by
            dsimp only [Ws, Wm, step]; rw [hF_ins, hstep_q, hx_eq]
            calc _ = (1 - 1 / space) * (probeFactor p * coreWeightB K s F_arm (y + 1)) := by ring
              _ ≤ (1 - 1 / space) * coreWeightB K s1 (insert f0 F_arm) (y + 1) := mul_le_mul_right hrec.2 _
              _ ≤ _ := hmean
          have hWu_eq_Wm : Wu = Wm := by
            refine tsum_congr fun r => ?_
            by_cases hr : r ∈ support step
            · dsimp only [step] at hr
              rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
              obtain ⟨u, _, rfl⟩ := hr
              rw [ite_eq_right (fun ha' => hna ((hst_w u).1.1 (hx_eq ▸ ha')))]
            · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
          have hA_part : Ws * SOnlyA p (y + 1) P' e ≤ Wm * SOnlyA (p + 1) y P' e := by
            calc Ws * SOnlyA p (y + 1) P' e
                ≤ Ws * (probeFactor p * (1 - 1 / space) * SOnlyA (p + 1) y P' e) :=
                  mul_le_mul_right (SOnlyA_probe p y hpy_lt P' e) _
              _ = (probeFactor p * (1 - 1 / space) * Ws) * SOnlyA (p + 1) y P' e := by ring
              _ ≤ Wm * SOnlyA (p + 1) y P' e := mul_le_mul_left hWm_ge _
          have hD_part : Ws * SDelta s_cap B_min (y + 1) P' e ≤
              Wu * SDelta s_cap B_min y P' e +
                (if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                  (s_cap + 3 * deltaCap B_min) * ν else 0) := by
            by_cases hN' : NearAny P' e
            · unfold SDelta; rw [ite_eq_left hN', zero_mul, mul_zero]; exact bot_le
            · rw [ite_eq_left ⟨hN.1, hN.2, hN'⟩]
              unfold SDelta; rw [ite_eq_right hN', one_mul, one_mul]
              set D0 := bellmanDelta s_cap B_min y (price e) (priceNear e)
              have hDcap : D0 ≤ deltaCap B_min :=
                bellmanDelta_le_wots_cap s_cap B_min _ _ neighborBound_succ_mul_nu_le_one y
              rw [hWu_eq_Wm]
              calc Ws * bellmanDelta s_cap B_min (y + 1) (price e) (priceNear e)
                  ≤ Ws * (D0 + s_cap * ν) := mul_le_mul_right (bellmanDelta_step_le_cap s_cap B_min y _ _) _
                _ = Ws * ((probeFactor p * (1 - 1 / space) + (1 - probeFactor p * (1 - 1 / space))) * D0 + s_cap * ν) := by
                    rw [add_tsub_cancel_of_le hpf_fresh_le1, one_mul]
                _ = (probeFactor p * (1 - 1 / space) * Ws) * D0 +
                      Ws * (s_cap * ν + (1 - probeFactor p * (1 - 1 / space)) * D0) := by ring
                _ ≤ Wm * D0 + 1 * (s_cap * ν + (3 * ν) * deltaCap B_min) :=
                    add_le_add (mul_le_mul_left hWm_ge _)
                      (mul_le_mul' (coreWeightB_le_one K s F_arm (y + 1))
                        (add_le_add le_rfl (mul_le_mul' h1_sub_pf1sp hDcap)))
                _ = Wm * D0 + (s_cap + 3 * deltaCap B_min) * ν := by ring
          unfold SBellmanU; rw [mul_add, add_assoc]
          exact add_le_add hA_part hD_part
      | false =>
          have hF_same : F_arm' = F_arm := by rw [hF_eq, harm]; simp
          have hWm_ge : probeFactor p * Ws ≤ Wm := by
            dsimp only [Ws, Wm, step]
            rw [hF_same, hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx),
              OracleComp.tsum_prEvent_map_mul]
            refine hrec.1.trans ?_
            calc coreWeightB K s1 F_arm (y + 1)
                = ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                    coreWeightB K s1 F_arm (y + 1) := by
                  rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
              _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (by
                  rw [hx_eq]; unfold coreWeightB
                  rw [coreWeight_store_fleaf_untracked K F_arm f0 u (hx_eq ▸ hcx) (hx_eq ▸ hi)
                    hkind hf0_not List.mem_cons_self]
                  exact mul_le_mul_right ((ccFactor_anti_r K s1 y).trans
                    (by unfold ccFactor; rw [(hst_w u).2])) _) _
          have hWu_ge : probeFactor p * Ws ≤ Wu := by
            refine hWm_ge.trans (tsum_le_tsum fun r => ?_)
            by_cases hr : r ∈ support step
            · dsimp only [step] at hr
              rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
              obtain ⟨u, _, rfl⟩ := hr
              rw [ite_eq_right (fun ha' => hna ((hst_w u).1.1 (hx_eq ▸ ha')))]
            · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
          refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge hWu_ge hpf1 hpf1 hA_p1
            (by rw [← mul_add, nu_eq_one_div_space, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one), mul_one])
            (by
              calc s_cap * ν + (1 - probeFactor p) * deltaCap B_min
                  ≤ s_cap * ν + (3 * ν) * deltaCap B_min :=
                    add_le_add le_rfl (mul_le_mul_left (h1_sub_pf.trans (mul_le_mul_left (by norm_num) _)) _)
                _ = (s_cap + 3 * deltaCap B_min) * ν := by ring
                _ ≤ ((2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min) * ν := mul_le_mul_left hbp.hsCap_isA _
                _ ≤ (probeFactor p * B_min) * ν := mul_le_mul_left (mul_le_mul_left h2inv_le_pf _) _) P' e).trans le_self_add

/-- Full survival theorem for `ordinaryStep` in Case 2 (non-digest / cached query)! -/
theorem ordinary_survival_step
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hbp : BellmanParams x s_cap B_min)
    {s : St} {F_arm : Set FIn} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {m p y : ℕ}
    (hB : BellmanInv K data x model s F_arm P Ms L d R m p (y + 1))
    (hnw : ¬K.WotsBad s)
    (qx : HashInput) :
    let Ppv := livePV K.p data s L P
    let armNow : Bool := decide (K.Armed s ∨ (¬signatureLimit < L.length ∧ NearAny Ppv d))
    let FreshF : Prop := ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none
    let F_arm' : Set FIn := if armNow then (if h : FreshF then insert h.choose F_arm else F_arm) else F_arm
    let step := ordinaryStep model qx s.known s
    let Ws := coreWeightB K s F_arm (y + 1)
    let Wm := ∑' r, Pr{let z ← step}[z = r] * coreWeightB K r.2 F_arm' y
    let Wu := ∑' r, Pr{let z ← step}[z = r] * (if K.Armed r.2 then 0 else coreWeightB K r.2 F_arm' y)
    (K.Armed s → probeFactor p * (1 - 1 / space) * Ws ≤ Wm) ∧
    (¬K.Armed s →
      (armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF →
        (∀ r ∈ support step, ¬K.Armed r.2) ∧ probeFactor p * Ws ≤ Wm) ∧
      (¬(armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF) →
        ∀ (P' : List PV) (e : Multiset View),
          Ws * SBellmanU s_cap B_min p (y + 1) P' e ≤
            Wm * SOnlyA (p + 1) y P' e + Wu * SDelta s_cap B_min y P' e +
              (if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                (s_cap + 3 * deltaCap B_min) * ν else 0))) := by
  intro Ppv armNow FreshF F_arm' step Ws Wm Wu
  have hpy_lt : (p + y + 1 : ℝ) < spaceReal := by
    have : ((p + (y + 1) : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  have hp_le_x : p ≤ x := by have := hB.hpy; omega
  have hp_lt : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hp_le_x) hbp.hx1
  have hpf_le_p : probeFactor x ≤ probeFactor p := probeFactor_anti hp_le_x hbp.hx1
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p hp_lt
  have hpf_1sp : probeFactor p * (1 - 1 / space) ≤ 1 - 1 / space := mul_le_of_le_one_left' hpf1
  have hpf_fresh_le1 : probeFactor p * (1 - 1 / space) ≤ 1 := hpf_1sp.trans tsub_le_self
  have hA_p1 : ∀ u, bellmanA p (y + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) y u :=
    fun u => bellmanA_probe p y u hpy_lt
  have hA_p0_1 : ∀ u, bellmanA p (y + 1) u ≤ (1 - 1 / space) * bellmanA (p + 1) y u := fun u =>
    (hA_p1 u).trans (mul_le_mul_left hpf_1sp _)
  have h2inv_le_one : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have h1_sub_1sp : (1 : ℝ≥0∞) - (1 - 1 / space) = ν := by
    rw [← nu_eq_one_div_space, ENNReal.sub_sub_cancel ENNReal.one_ne_top nu_le_one]
  have h1_sub_pf : 1 - probeFactor p ≤ 2 * ν := one_sub_probeFactor_le hp_le_x hbp.hx
  have h1_sub_pf1sp : 1 - probeFactor p * (1 - 1 / space) ≤ 3 * ν :=
    (one_sub_mul_le_add hpf1 tsub_le_self).trans (by
      rw [h1_sub_1sp]; calc (1 - probeFactor p) + ν ≤ 2 * ν + ν := add_le_add h1_sub_pf le_rfl
        _ = 3 * ν := by ring)
  have hua_gap : (1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * ν = uaFactor := by
    have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
    have hsp_eq : space = ENNReal.ofReal spaceReal := by
      unfold space spaceReal; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnu_eq : ν = ENNReal.ofReal (1 / spaceReal) := by
      rw [nu_eq_one_div_space, hsp_eq, ENNReal.ofReal_div_of_pos hsp, ENNReal.ofReal_one]
    have hv_le1 : 1 / spaceReal ≤ 1 := by
      rw [div_le_one hsp]; unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    have h1sp : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
      rw [← nu_eq_one_div_space, hnu_eq, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    have hua : uaFactor = ENNReal.ofReal (1 - 1 / (2 * spaceReal)) := by
      unfold uaFactor
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hsp_eq]
    have h2i : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    rw [h1sp, hnu_eq, h2i, hua, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1; ring
  have h1_sub_ua : 1 - uaFactor ≤ ν := by
    unfold uaFactor
    have hdiv_le1 : (1 : ℝ≥0∞) / (2 * space) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top), one_mul]
      calc (1 : ℝ≥0∞) ≤ space := by unfold space; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
        _ ≤ 2 * space := le_mul_of_one_le_left bot_le (by norm_num)
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hdiv_le1]
    rw [nu_eq_one_div_space, ENNReal.div_le_iff_le_mul (Or.inl (by unfold space; simp)) (Or.inl two_mul_space_ne_top)]
    calc (1 : ℝ≥0∞) = (1 / space) * space := by
          rw [one_div, ENNReal.inv_mul_cancel (by unfold space; simp) (by unfold space; simp)]
      _ ≤ (1 / space) * (2 * space) := mul_le_mul_right (le_mul_of_one_le_left bot_le (by norm_num)) _
  have hcap_of_isA : ∀ {facU gap : ℝ≥0∞}, 1 - facU ≤ 3 * ν →
      (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ gap →
      s_cap * ν + (1 - facU) * deltaCap B_min ≤ gap * B_min * ν := fun {facU gap} h1u hgap => by
    calc s_cap * ν + (1 - facU) * deltaCap B_min
        ≤ s_cap * ν + (3 * ν) * deltaCap B_min := add_le_add le_rfl (mul_le_mul_left h1u _)
      _ = (s_cap + 3 * deltaCap B_min) * ν := by ring
      _ ≤ ((2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min) * ν := mul_le_mul_left hbp.hsCap_isA _
      _ ≤ (gap * B_min) * ν := mul_le_mul_left (mul_le_mul_left hgap _) _
  have hcap_of_isB : ∀ {facU gap : ℝ≥0∞}, 1 - facU ≤ 3 * ν →
      probeFactor x * ccStep ^ x ≤ gap →
      s_cap * ν + (1 - facU) * deltaCap B_min ≤ gap * B_min * ν := fun {facU gap} h1u hgap => by
    calc s_cap * ν + (1 - facU) * deltaCap B_min
        ≤ s_cap * ν + (3 * ν) * deltaCap B_min := add_le_add le_rfl (mul_le_mul_left h1u _)
      _ = (s_cap + 3 * deltaCap B_min) * ν := by ring
      _ ≤ (probeFactor x * ccStep ^ x * B_min) * ν := mul_le_mul_left hbp.hsCap_isB _
      _ ≤ (gap * B_min) * ν := mul_le_mul_left (mul_le_mul_left hgap _) _
  have h2inv_le_pf : (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x ≤ probeFactor p :=
    (mul_le_mul_left (mul_le_one' h2inv_le_one tsub_le_self) _).trans (by rw [one_mul]; exact hpf_le_p)
  have hFeq_of_not_fresh : ¬FreshF → F_arm' = F_arm := fun hnoF => by
    dsimp only [F_arm']; cases armNow
    · rfl
    · simp only [↓reduceIte, dite_eq_right hnoF]
  cases hparse : model.parse qx with
  | none =>
      have hnoF : ¬FreshF := by
        rintro ⟨f, rfl, -, -⟩; rw [hMp] at hparse
        have hs := (parse_some_iff K.p (candidateActive) (f.input K.p)
          (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨rfl, trivial⟩
        rw [hs] at hparse; cases hparse
      rcases unparsedStep_cases model qx s.known s with hstep | ⟨answer, hstep⟩
      · have hstep_eq : ordinaryStep model qx s.known s = readOutside qx s := by
          rw [ordinaryStep, hparse]; exact hstep
        obtain ⟨h1, h2⟩ := ordinary_read_noRec_survival K data x s_cap B_min model hMp hMi hsec hbp hB hnw qx (hFeq_of_not_fresh hnoF) hstep_eq
        exact ⟨h1, fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => (h2 hna P' e).trans le_self_add⟩⟩
      · have hstep_eq : ordinaryStep model qx s.known s = pure (answer, s) := by
          rw [ordinaryStep, hparse]; exact hstep
        have hFeq : F_arm' = F_arm := hFeq_of_not_fresh hnoF
        have hWm_ge : Ws ≤ Wm := by
          dsimp only [Ws, Wm, step]
          rw [hstep_eq, OracleComp.tsum_prEvent_pure_mul, hFeq]
          exact mul_le_mul_right (ccFactor_anti_r K s y) _
        have hWu_ge : ¬K.Armed s → Ws ≤ Wu := fun hna => by
          dsimp only [Ws, Wu, step]
          rw [hstep_eq, OracleComp.tsum_prEvent_pure_mul, ite_eq_right hna, hFeq]
          exact mul_le_mul_right (ccFactor_anti_r K s y) _
        refine ⟨fun _ => (mul_le_of_le_one_left' hpf_fresh_le1).trans hWm_ge, fun hna =>
          ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl)
            (by rw [one_mul]; exact hWm_ge) (by rw [one_mul]; exact hWu_ge hna) le_rfl le_rfl
            hA_p0_1 (by rw [nu_eq_one_div_space, one_mul, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)])
            (by rw [tsub_self, zero_mul, add_zero, one_mul]; exact mul_le_mul_left hbp.sCap_le_Bmin _) P' e).trans le_self_add⟩⟩
  | some q =>
      obtain ⟨addr, v⟩ := q
      have hparse0 : model.parse qx = some (addr, v) := hparse
      rw [hMp] at hparse
      obtain ⟨hx_eq, hact⟩ := (parse_some_iff K.p (candidateActive) qx (addr, v)).1 hparse
      cases hk : s.known addr.inputCoordinate with
      | some w =>
          have hnoF : ¬FreshF := by
            rintro ⟨f, hf, -, hkf⟩
            have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
            rw [hs] at hparse; cases hparse
            change s.known (Address.fleaf f.index f.κ f.leaf).inputCoordinate = none at hkf
            rw [hk] at hkf; cases hkf
          have hFeq : F_arm' = F_arm := hFeq_of_not_fresh hnoF
          by_cases hveq : v = w
          · have hstep_q : step = (fun res => (model.combine addr res.1, res.2)) <$>
                sampleCoordinate (model.outgoing addr) s := by
              dsimp only [step]; rw [ordinaryStep, hparse0]; simp only
              rw [hMi, hk]; simp only [hveq, ite_true]
            have hWm_ge : Ws ≤ Wm := by
              dsimp only [Ws, Wm]; rw [hstep_q, OracleComp.tsum_prEvent_map_mul, hFeq]
              exact (mul_le_mul_right (ccFactor_anti_r K s y) _).trans
                (le_of_eq (coreWeightB_sample_mean K s F_arm y (model.outgoing addr)).symm)
            have hWu_ge : ¬K.Armed s → Ws ≤ Wu := fun hna => by
              dsimp only [Ws, Wu]; rw [hstep_q, OracleComp.tsum_prEvent_map_mul, hFeq]
              refine (mul_le_mul_right (ccFactor_anti_r K s y) _).trans ?_
              change coreWeightB K s F_arm y ≤ _
              rw [← coreWeightB_sample_mean K s F_arm y (model.outgoing addr)]
              refine tsum_le_tsum fun res => ?_
              by_cases hres : res ∈ support (sampleCoordinate (model.outgoing addr) s)
              · cases ho : s.known (model.outgoing addr) with
                | some u0 =>
                    rw [sampleCoordinate_known _ s u0 ho, support_pure, Set.mem_singleton_iff] at hres
                    rw [hres, ite_eq_right hna]
                | none =>
                    rw [sampleCoordinate_unknown _ s ho, support_map] at hres
                    obtain ⟨val, _, rfl⟩ := hres
                    rw [ite_eq_right (show ¬K.Armed (s.expose _ val) from hna)]
              · rw [prEvent_eq_zero_of_not_mem_support _ hres, zero_mul, zero_mul]
            refine ⟨fun _ => (mul_le_of_le_one_left' hpf_fresh_le1).trans hWm_ge,
              fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
            refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl)
              (by rw [one_mul]; exact hWm_ge) (by rw [one_mul]; exact hWu_ge hna) le_rfl le_rfl
              hA_p0_1 (by rw [nu_eq_one_div_space, one_mul, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)])
              (by rw [tsub_self, zero_mul, add_zero, one_mul]; exact mul_le_mul_left hbp.sCap_le_Bmin _) P' e).trans le_self_add
          · have hstep_q : ordinaryStep model qx s.known s = readOutside qx s := by
              rw [ordinaryStep, hparse0]; simp only; rw [hMi, hk]; simp only [hveq, ite_false]
            obtain ⟨h1, h2⟩ := ordinary_read_noRec_survival K data x s_cap B_min model hMp hMi hsec hbp hB hnw qx hFeq hstep_q
            exact ⟨h1, fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => (h2 hna P' e).trans le_self_add⟩⟩
      | none =>
          set s1 := s.record (addr.inputCoordinate, v) with hs1
          have hstep_q : step = readOutside qx s1 := by
            dsimp only [step]; rw [ordinaryStep, hparse0]; simp only; rw [hMi, hk]
          cases hcx : s.cache qx with
          | some u =>
              have hnoF : ¬FreshF := by rintro ⟨-, -, h0, -⟩; rw [hcx] at h0; cases h0
              have hFeq : F_arm' = F_arm := hFeq_of_not_fresh hnoF
              have hWm_ge : probeFactor p * Ws ≤ Wm := by
                dsimp only [Ws, Wm]
                rw [hstep_q, readOutside_cached qx s1 u (show s1.cache qx = some u from hcx),
                  OracleComp.tsum_prEvent_pure_mul, hFeq]
                exact (coreWeightB_record_any K F_arm _ (y + 1) hk p (hB.jdb _) hp_lt).trans
                  (mul_le_mul_right (ccFactor_anti_r K s1 y) _)
              have hWu_ge : ¬K.Armed s → probeFactor p * Ws ≤ Wu := fun hna => by
                dsimp only [Ws, Wu]
                rw [hstep_q, readOutside_cached qx s1 u (show s1.cache qx = some u from hcx),
                  OracleComp.tsum_prEvent_pure_mul, ite_eq_right (show ¬K.Armed s1 from hna), hFeq]
                exact (coreWeightB_record_any K F_arm _ (y + 1) hk p (hB.jdb _) hp_lt).trans
                  (mul_le_mul_right (ccFactor_anti_r K s1 y) _)
              refine ⟨fun _ => (mul_le_mul_left (mul_le_of_le_one_right' tsub_le_self) _).trans hWm_ge,
                fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
              refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge (hWu_ge hna) hpf1 hpf1 hA_p1
                (by rw [← mul_add, nu_eq_one_div_space, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one), mul_one])
                (hcap_of_isA (h1_sub_pf.trans (mul_le_mul_left (by norm_num) _)) h2inv_le_pf) P' e).trans le_self_add
          | none =>
              have hi := initial_none_of_fresh K.initial s hB.debtInv.prepared qx hcx
              cases addr with
              | chain lay tree leaf ci st =>
                  have hnoF : ¬FreshF := by
                    rintro ⟨f, hf, -, -⟩
                    have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
                    rw [hs] at hparse; cases hparse
                  have hFeq : F_arm' = F_arm := hFeq_of_not_fresh hnoF
                  have hl : Retained (lay, tree, leaf) := hact
                  have hnot : ¬(K.w (lay, tree, leaf) ci).val ≤ st.val := by
                    intro hle
                    have hanc : K.Anchor (Address.chain lay tree leaf ci st).inputCoordinate := ⟨hl, hle⟩
                    rw [hB.ctxInv.anchored _ hanc] at hk; cases hk
                  have hkind : K.tg.kind qx = .none := hsec qx (Or.inl ⟨lay, tree, leaf, ci, st, v, hx_eq, fun h0 => hnot h0.2⟩)
                  have hrec_ge : probeFactor p * Ws ≤ coreWeightB K s1 F_arm (y + 1) :=
                    coreWeightB_record_any K F_arm _ (y + 1) hk p (hB.jdb _) hp_lt
                  by_cases h1 : st.val + 1 = (K.w (lay, tree, leaf) ci).val
                  · -- `IsB`
                    have hB' : K.IsB (lay, tree, leaf) ci v qx := ⟨st, h1, hx_eq⟩
                    obtain ⟨hBL, hNBL⟩ := coreWeightB_readOutside_isB K F_arm y (show s1.cache qx = none from hcx) hi hl hB' hkind
                    by_cases hbl : K.BadLeaf s1 (lay, tree, leaf) ∨ v ∈ K.AAns s1 (lay, tree, leaf) ci ∨
                        K.Marker s1 (lay, tree, leaf) ci ∨ ∃ i', i' ≠ ci ∧ (K.ContactB s1 (lay, tree, leaf) i').Nonempty
                    · obtain ⟨hfacts, hmean⟩ := hBL hbl
                      have hmean' : (if v ∈ K.AAns s1 (lay, tree, leaf) ci then (1 - 1 / space) / uaFactor else 1 - 1 / space) *
                            coreWeightB K s1 F_arm (y + 1) ≤ Wm := by
                        dsimp only [Wm]; rw [hstep_q, hFeq]; exact hmean
                      refine ⟨fun _ => ?_, fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
                      · have hfac_ge : 1 - 1 / space ≤ if v ∈ K.AAns s1 (lay, tree, leaf) ci then (1 - 1 / space) / uaFactor else 1 - 1 / space := by
                          split_ifs
                          · exact le_self_add.trans one_sub_nu_div_uaFactor_ge
                          · exact le_rfl
                        calc probeFactor p * (1 - 1 / space) * Ws
                            = (1 - 1 / space) * (probeFactor p * Ws) := by ring
                          _ ≤ (if v ∈ K.AAns s1 (lay, tree, leaf) ci then (1 - 1 / space) / uaFactor else 1 - 1 / space) *
                                coreWeightB K s1 F_arm (y + 1) := mul_le_mul' hfac_ge hrec_ge
                          _ ≤ Wm := hmean'
                      · have hvA : v ∈ K.AAns s1 (lay, tree, leaf) ci :=
                          isB_of_not_armed_not_wotsBad K hl hna hnw hbl
                        rw [ite_eq_left hvA] at hmean'
                        set facW := probeFactor p * ((1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ν)
                        have hWm_ge : facW * Ws ≤ Wm := by
                          calc facW * Ws = ((1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ν) * (probeFactor p * Ws) := by ring
                            _ ≤ ((1 - 1 / space) / uaFactor) * coreWeightB K s1 F_arm (y + 1) :=
                                mul_le_mul' one_sub_nu_div_uaFactor_ge hrec_ge
                            _ ≤ Wm := hmean'
                        have hWu_ge : probeFactor p * (1 - 1 / space) * Ws ≤ Wu := by
                          refine ((mul_le_mul_left (mul_le_mul_right le_self_add _) _).trans hWm_ge).trans (tsum_le_tsum fun r => ?_)
                          by_cases hr : r ∈ support step
                          · rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
                            obtain ⟨u, _, rfl⟩ := hr
                            rw [ite_eq_right (fun ha' => hna ((hfacts u).1 ha'))]
                          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
                        have hfacW1 : facW ≤ 1 := mul_le_one' hpf1 (by
                          calc (1 - 1 / space) + (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ν
                              ≤ (1 - 1 / space) + 1 * ν := add_le_add le_rfl (mul_le_mul_left (mul_le_one' h2inv_le_one tsub_le_self) _)
                            _ = 1 := by rw [one_mul, nu_eq_one_div_space, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)])
                        refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge hWu_ge
                          hfacW1 hpf_fresh_le1 hA_p1 (gap := probeFactor p * (2 : ℝ≥0∞)⁻¹ * (1 - ν))
                          (le_of_eq (by dsimp only [facW]; ring))
                          (hcap_of_isA h1_sub_pf1sp (by
                            calc (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x
                                ≤ (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor p := mul_le_mul_right hpf_le_p _
                              _ = probeFactor p * (2 : ℝ≥0∞)⁻¹ * (1 - ν) := by ring)) P' e).trans le_self_add
                    · obtain ⟨hmean, hmeanU⟩ := hNBL hbl
                      have hmean' : ((1 - (1 - ccStep ^ y) * ν) * (if K.contactCount s1 = 0 then 1 else 0) +
                            (1 - 1 / space) * (if K.contactCount s1 = 0 then 0 else 1)) *
                            coreWeightB K s1 F_arm (y + 1) ≤ Wm := by
                        dsimp only [Wm]; rw [hstep_q, hFeq]; exact hmean
                      have hmeanU' : ¬K.Armed s1 → (1 - 1 / space) * coreWeightB K s1 F_arm (y + 1) ≤ Wu := fun hna => by
                        dsimp only [Wu]; rw [hstep_q, hFeq]; exact hmeanU hna
                      refine ⟨fun _ => ?_, fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
                      · have hge : (1 - 1 / space) ≤ (1 - (1 - ccStep ^ y) * ν) * (if K.contactCount s1 = 0 then 1 else 0) +
                            (1 - 1 / space) * (if K.contactCount s1 = 0 then 0 else 1) := by
                          split_ifs
                          · simp only [mul_one, mul_zero, add_zero, nu_eq_one_div_space]
                            exact tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) 1
                          · simp
                        calc probeFactor p * (1 - 1 / space) * Ws = (1 - 1 / space) * (probeFactor p * Ws) := by ring
                          _ ≤ _ := mul_le_mul' hge hrec_ge
                          _ ≤ Wm := hmean'
                      · have hcc0 : K.contactCount s1 = 0 := contactCount_eq_zero_of_not_armed K hnw hna
                        simp only [hcc0, ite_true, ite_false, mul_one, mul_zero, add_zero] at hmean'
                        have hWm_ge : probeFactor p * (1 - (1 - ccStep ^ y) * ν) * Ws ≤ Wm := by
                          calc _ = (1 - (1 - ccStep ^ y) * ν) * (probeFactor p * Ws) := by ring
                            _ ≤ (1 - (1 - ccStep ^ y) * ν) * coreWeightB K s1 F_arm (y + 1) := mul_le_mul_right hrec_ge _
                            _ ≤ Wm := hmean'
                        have hWu_ge : probeFactor p * (1 - 1 / space) * Ws ≤ Wu := by
                          calc _ = (1 - 1 / space) * (probeFactor p * Ws) := by ring
                            _ ≤ (1 - 1 / space) * coreWeightB K s1 F_arm (y + 1) := mul_le_mul_right hrec_ge _
                            _ ≤ Wu := hmeanU' hna
                        have hcc_le : ccStep ^ x ≤ ccStep ^ y :=
                          pow_le_pow_of_le_one bot_le ccStep_le_one (by have := hB.hpy; omega)
                        have hgap : probeFactor p * (1 - 1 / space) + (probeFactor p * ccStep ^ x) * ν ≤
                            probeFactor p * (1 - (1 - ccStep ^ y) * ν) := by
                          have hcc1 : ccStep ^ y ≤ 1 := pow_le_one' ccStep_le_one y
                          have h1 : (1 - 1 / space) + ccStep ^ y * ν = 1 - (1 - ccStep ^ y) * ν := by
                            refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self nu_le_one)) ?_
                            calc (1 - 1 / space) + ccStep ^ y * ν + (1 - ccStep ^ y) * ν
                                = (1 - 1 / space) + (ccStep ^ y + (1 - ccStep ^ y)) * ν := by ring
                              _ = (1 - 1 / space) + 1 / space := by rw [add_tsub_cancel_of_le hcc1, one_mul, nu_eq_one_div_space]
                              _ = 1 := tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one)
                          calc _ = probeFactor p * ((1 - 1 / space) + ccStep ^ x * ν) := by ring
                            _ ≤ probeFactor p * ((1 - 1 / space) + ccStep ^ y * ν) :=
                                mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hcc_le _)) _
                            _ = _ := by rw [h1]
                        refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge hWu_ge
                          (mul_le_one' hpf1 tsub_le_self) hpf_fresh_le1 hA_p1 hgap
                          (hcap_of_isB h1_sub_pf1sp (mul_le_mul_left hpf_le_p _)) P' e).trans le_self_add
                  by_cases h2 : st.val + 2 = (K.w (lay, tree, leaf) ci).val
                  · -- `IsA`
                    have hA' : K.IsA (lay, tree, leaf) ci qx := ⟨st, v, h2, hx_eq⟩
                    obtain ⟨hfacts, hmean⟩ := coreWeightB_readOutside_isA K F_arm y (show s1.cache qx = none from hcx) hi hl hA' hkind
                    have hmean' : (if K.Armed s1 then (1 - 1 / space) else uaFactor) *
                          coreWeightB K s1 F_arm (y + 1) ≤ Wm := by
                      dsimp only [Wm]; rw [hstep_q, hFeq]; exact hmean
                    refine ⟨fun harm => ?_, fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
                    · rw [ite_eq_left (show K.Armed s1 from harm)] at hmean'
                      calc probeFactor p * (1 - 1 / space) * Ws = (1 - 1 / space) * (probeFactor p * Ws) := by ring
                        _ ≤ (1 - 1 / space) * coreWeightB K s1 F_arm (y + 1) := mul_le_mul_right hrec_ge _
                        _ ≤ Wm := hmean'
                    · rw [ite_eq_right (show ¬K.Armed s1 from hna)] at hmean'
                      have hWm_ge : probeFactor p * uaFactor * Ws ≤ Wm := by
                        calc _ = uaFactor * (probeFactor p * Ws) := by ring
                          _ ≤ uaFactor * coreWeightB K s1 F_arm (y + 1) := mul_le_mul_right hrec_ge _
                          _ ≤ Wm := hmean'
                      have hWu_ge : probeFactor p * uaFactor * Ws ≤ Wu := by
                        refine hWm_ge.trans (tsum_le_tsum fun r => ?_)
                        by_cases hr : r ∈ support step
                        · rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx), support_map] at hr
                          obtain ⟨u, _, rfl⟩ := hr
                          rw [ite_eq_right (fun ha' => hna ((hfacts u).1 ha'))]
                        · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
                      have h1u : 1 - probeFactor p * uaFactor ≤ 3 * ν :=
                        (one_sub_mul_le_add hpf1 tsub_le_self).trans (by
                          calc (1 - probeFactor p) + (1 - uaFactor) ≤ 2 * ν + ν := add_le_add h1_sub_pf h1_sub_ua
                            _ = 3 * ν := by ring)
                      refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge hWu_ge
                        (mul_le_one' hpf1 tsub_le_self) (mul_le_one' hpf1 tsub_le_self) hA_p1
                        (gap := (2 : ℝ≥0∞)⁻¹ * probeFactor p)
                        (by rw [← hua_gap]; ring_nf; exact le_rfl)
                        (hcap_of_isA h1u (by
                          calc (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x
                              ≤ (2 : ℝ≥0∞)⁻¹ * 1 * probeFactor p := mul_le_mul' (mul_le_mul_right tsub_le_self _) hpf_le_p
                            _ = (2 : ℝ≥0∞)⁻¹ * probeFactor p := by rw [mul_one])) P' e).trans le_self_add
                  · -- `chain`, `step + 2 < w` (`other` with `tg.kind = .none`, NO `readOutside` drop!)
                    have hq_ch : qx = chainInput K.p (lay, tree, leaf) ci st v := hx_eq
                    have hAB : ∀ l', Retained l' → (∀ i', ¬K.IsA l' i' qx) ∧ ∀ i' v', ¬K.IsB l' i' v' qx :=
                      fun l' _ => ⟨fun i' ⟨st', pay', hst', heq⟩ => by
                        obtain ⟨hll, hii, hss, -⟩ := chainInput_inj (hq_ch.symm.trans heq)
                        rw [← hll, ← hii, ← hss] at hst'; exact h2 hst',
                        fun i' v' ⟨st', hst', heq⟩ => by
                        obtain ⟨hll, hii, hss, -⟩ := chainInput_inj (hq_ch.symm.trans heq)
                        rw [← hll, ← hii, ← hss] at hst'; exact h1 hst'⟩
                    have hE : ∀ l' (msg : HashInput) ctr, Retained l' → msg.length = hashBytes →
                        qx ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr :=
                      fun l' msg ctr _ _ h => chainInput_ne_enc (hq_ch.symm.trans h)
                    have hF : ∀ f : FIn, qx ≠ f.input K.p := fun f hf => by
                      have hs := (parse_some_iff K.p (candidateActive) qx (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨hf, trivial⟩
                      rw [hs] at hparse; cases hparse
                    have hpt : ∀ u, (K.Armed (s1.store qx u) ↔ K.Armed s1) ∧
                        coreWeightB K s1 F_arm (y + 1) ≤ coreWeightB K (s1.store qx u) F_arm y := fun u =>
                      coreWeightB_store_other_untargeted K F_arm y u (show s1.cache qx = none from hcx) hi hkind hAB hE hF
                    have hWm_ge : probeFactor p * Ws ≤ Wm := by
                      dsimp only [Ws, Wm]
                      rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx),
                        OracleComp.tsum_prEvent_map_mul, hFeq]
                      refine hrec_ge.trans ?_
                      calc coreWeightB K s1 F_arm (y + 1)
                          = ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                              coreWeightB K s1 F_arm (y + 1) := by
                            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
                        _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (hpt u).2 _
                    have hWu_ge : ¬K.Armed s → probeFactor p * Ws ≤ Wu := fun hna => by
                      dsimp only [Ws, Wu]
                      rw [hstep_q, readOutside_fresh qx s1 (show s1.cache qx = none from hcx),
                        OracleComp.tsum_prEvent_map_mul, hFeq]
                      refine hrec_ge.trans ?_
                      calc coreWeightB K s1 F_arm (y + 1)
                          = ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                              coreWeightB K s1 F_arm (y + 1) := by
                            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
                        _ ≤ _ := tsum_le_tsum fun u => mul_le_mul_right (by
                            rw [ite_eq_right (fun ha' => hna ((hpt u).1.1 ha'))]; exact (hpt u).2) _
                    refine ⟨fun _ => (mul_le_mul_left (mul_le_of_le_one_right' tsub_le_self) _).trans hWm_ge,
                      fun hna => ⟨fun hc => absurd hc.2.2 hnoF, fun _ P' e => ?_⟩⟩
                    refine (survival_step_unarmed_cap hbp hB.hpy (Or.inl rfl) hWm_ge (hWu_ge hna) hpf1 hpf1 hA_p1
                      (by rw [← mul_add, nu_eq_one_div_space, tsub_add_cancel_of_le (by rw [← nu_eq_one_div_space]; exact nu_le_one), mul_one])
                      (hcap_of_isA (h1_sub_pf.trans (mul_le_mul_left (by norm_num) _)) h2inv_le_pf) P' e).trans le_self_add
              | fleaf index κ leaf =>
                  exact ordinary_fleaf_survival K data x s_cap B_min model hsec hbp hB qx
                    ⟨index, κ, leaf, v⟩ hx_eq hcx hk hstep_q

/-- Case 2 of `goodBellman_ordinary` (a non-digest or cached ordinary query), once the induction hypothesis is
applied to every outcome of `ordinaryStep`. -/
theorem goodBellman_ordinary_cached
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hbp : BellmanParams x s_cap B_min)
    {L : QueryLog SigningSpec} {qx : HashInput} {y : ℕ} {s : State} {F_arm : Set FIn} {P : List Pair}
    {Ms : List Message} {d : Multiset View} {R : List Coordinate} {m p : ℕ}
    (hB : BellmanInv K data x model s F_arm P Ms L d R m p (y + 1)) (hw : wbar ≤ 1)
    (hpy_lt : (p + y + 1 : ℝ) < spaceReal)
    (hprice_props : MonoFin price) (hgNew_props : MonoFin (gNew B_min))
    (hExtra_props : MonoFin (hExtraRate x Lmax s_cap B_min covCap))
    (hlen : (livePairs L P).length ≤ Lmax)
    (hfail_sc : ¬(¬signatureLimit < L.length ∧ HasFailPV Fail (livePV K.p data s L P)))
    (hW_ge_min : wMinOf x ≤ coreWeight K s F_arm) (hnw : ¬K.WotsBad s)
    (hnew : ¬∃ (q : Pair) (call : DigestCall), qx = ForsPotential.pblk K.p data q call ∧
      s.cache (ForsPotential.pblk K.p data q firstCall) = none) :
    ∑' r, Pr{let z ← ordinaryStep model qx s.known s}[z = r] *
        potBellman K data wbar Fail x Lmax s_cap B_min covCap r.2
          (if decide (K.Armed s ∨ (¬signatureLimit < L.length ∧ NearAny (livePV K.p data s L P) d)) then
            (if h : ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none then insert h.choose F_arm
              else F_arm)
          else F_arm) P Ms L d R (p + 1) y ≤
      potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p (y + 1) := by
  set ℓ := (livePairs L P).length with hℓ
  set Ppv := livePV K.p data s L P with hPpv
  set n := signatureLimit - L.length with hn
  set armNow : Bool := decide (K.Armed s ∨ (¬signatureLimit < L.length ∧ NearAny Ppv d)) with harmNow
  set F_arm' : Set FIn := if armNow then
      (if h : ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none then insert h.choose F_arm else F_arm)
    else F_arm with hF_arm'
  -- State congruence on digest blocks for every `r ∈ support (ordinaryStep ...)`
  have hblocks_r : ∀ r ∈ support (ordinaryStep model qx s.known s),
      (∀ q : Pair, r.2.cache (blk K.p data q.1 q.2) = s.cache (blk K.p data q.1 q.2)) ∧
      (∀ q : Pair, LandedIn K.p data s q → ∀ call,
        r.2.cache (ForsPotential.pblk K.p data q call) = s.cache (ForsPotential.pblk K.p data q call)) ∧
      livePV K.p data r.2 L P = Ppv ∧ allPV K data r.2 P = allPV K data s P := by
    intro r hr
    have hext := ordinaryStep_extends model qx s r hr
    have hbl := same_blocks (parameter := K.p) (data := data) hext (ordinaryStep_cache_ne model qx s r hr) hnew
    have hcalls : ∀ q : Pair, LandedIn K.p data s q → ∀ call,
        r.2.cache (ForsPotential.pblk K.p data q call) = s.cache (ForsPotential.pblk K.p data q call) := fun q hq call => by
      obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (hB.pinv.all q hq call)
      rw [hw']; exact hext.1 _ w hw'
    have hpv_eq : ∀ q ∈ P, pview K.p data r.2 q = pview K.p data s q := fun q hq =>
      pview_congr K.p data fun call => hcalls q ((hB.pinv.mem q).1 hq) call
    refine ⟨hbl, hcalls, ?_, ?_⟩
    · unfold livePV; exact List.map_congr_left fun q hq => by rw [hpv_eq q (List.mem_filter.1 hq).1]
    · unfold allPV; exact List.map_congr_left fun q hq => by rw [hpv_eq q hq]
  -- Helper: Survival inequality on `ordinaryStep` for ANY `(P', e)` (with `NearAny Ppv d → NearAny P' e` if `¬sig`)!
  set step := ordinaryStep model qx s.known s with hstep
  set Ws := coreWeightB K s F_arm (y + 1) with hWs
  set Wm := ∑' r, Pr{let z ← step}[z = r] * coreWeightB K r.2 F_arm' y with hWm
  set Wu := ∑' r, Pr{let z ← step}[z = r] * (if K.Armed r.2 then 0 else coreWeightB K r.2 F_arm' y) with hWu
  have hWu_le_Wm : Wu ≤ Wm := tsum_le_tsum fun r => mul_le_mul_right (by split_ifs <;> simp) _
  -- Key survival theorem for BOTH armed (`SOnlyA`) and unarmed (`SBellmanU`)!
  set FreshF : Prop := ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none with hFreshF
  have hcore_surv := ordinary_survival_step K data x s_cap B_min model hMp hMi hsec hbp hB hnw qx
  -- Now combine everything for Case 2 (`signatureLimit < L.length` vs `¬signatureLimit < L.length`)!
  unfold potBellman
  have hlam_const : ∀ _r : HashOutput × State, lam Lmax (livePairs L P).length y ≤ lam Lmax ℓ (y + 1) := fun _ =>
    lam_mono le_rfl (Nat.le_succ y)
  by_cases hsig : signatureLimit < L.length
  · simp only [ite_eq_left hsig]
    simp_rw [mul_add]; rw [tsum_add]
    refine add_le_add ?_ (by
      calc _ ≤ ∑' r, Pr{let z ← step}[z = r] * lam Lmax ℓ (y + 1) :=
            tsum_le_tsum fun r => mul_le_mul_right (hlam_const r) _
        _ = lam Lmax ℓ (y + 1) := by rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul])
    have hS1_r : ∀ r : HashOutput × State, coreWeightB K r.2 F_arm' y *
        (if K.Armed r.2 then SOnlyA (p + 1) y [] 0 else SBellmanU s_cap B_min (p + 1) y [] 0) ≤ 1 := fun r =>
      mul_le_one' (coreWeightB_le_one K r.2 F_arm' y) (by
        split_ifs
        · unfold SOnlyA
          split_ifs
          · simp
          · rw [one_mul]; exact bellmanA_le_one (p + 1) y _ (by push_cast; linarith)
        · exact SBellmanU_le_one s_cap B_min (p + 1) y (by push_cast; linarith) [] 0)
    rw [tsum_one_sub step _ hS1_r]
    refine tsub_le_tsub_left ?_ 1
    by_cases harm : K.Armed s
    · rw [ite_eq_left harm]
      have hS_le : ∀ r : HashOutput × State, coreWeightB K r.2 F_arm' y * SOnlyA (p + 1) y [] 0 ≤
          coreWeightB K r.2 F_arm' y *
            (if K.Armed r.2 then SOnlyA (p + 1) y [] 0 else SBellmanU s_cap B_min (p + 1) y [] 0) := fun r =>
        mul_le_mul_right (by
          split_ifs
          · exact le_rfl
          · exact le_self_add) _
      calc Ws * SOnlyA p (y + 1) [] 0
          ≤ Ws * (probeFactor p * (1 - 1 / space) * SOnlyA (p + 1) y [] 0) :=
            mul_le_mul_right (by unfold SOnlyA; simp only [CoverAny, List.not_mem_nil, false_and, exists_false, ite_false, one_mul]; exact bellmanA_probe p y _ hpy_lt) _
        _ = (probeFactor p * (1 - 1 / space) * Ws) * SOnlyA (p + 1) y [] 0 := by ring
        _ ≤ Wm * SOnlyA (p + 1) y [] 0 := mul_le_mul_left (hcore_surv.1 harm) _
        _ = ∑' r, Pr{let z ← step}[z = r] * (coreWeightB K r.2 F_arm' y * SOnlyA (p + 1) y [] 0) := by
            rw [hWm, ← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
        _ ≤ _ := tsum_le_tsum fun r => mul_le_mul_right (hS_le r) _
    · rw [ite_eq_right harm]
      have hnc : ¬(armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF) := fun hc => hc.2.1 hsig
      have hstep_s := (hcore_surv.2 harm).2 hnc [] 0
      rw [ite_eq_right (c := ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny [] 0) (fun h => h.1 hsig), add_zero] at hstep_s
      refine hstep_s.trans ?_
      rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
      refine tsum_le_tsum fun r => ?_
      by_cases ha' : K.Armed r.2
      · rw [ite_eq_left ha', ite_eq_left ha', hstep, hF_arm']; simp only [zero_mul, add_zero]; exact le_of_eq (by ring)
      · rw [ite_eq_right ha', ite_eq_right ha', hstep, hF_arm']; unfold SBellmanU; exact le_of_eq (by ring)
  -- Now `¬signatureLimit < L.length` AND `¬HasFailPV Fail Ppv`!
  have hnf : ¬HasFailPV Fail Ppv := fun hf => hfail_sc ⟨hsig, hf⟩
  simp only [ite_eq_right hsig, ite_eq_right hnf]
  -- Rewrite all state-invariant terms for `r ∈ support step`
  have hterm_inv : ∀ r ∈ support step,
      livePV K.p data r.2 L P = Ppv ∧ allPV K data r.2 P = allPV K data s P ∧
      termP K.p data wbar r.2 Ms L (FOnlyA (p + 1) y) Ppv d n y = termP K.p data wbar s Ms L (FOnlyA (p + 1) y) Ppv d n y ∧
      termP K.p data wbar r.2 Ms L (FBellmanU s_cap B_min (p + 1) y) Ppv d n y =
        termP K.p data wbar s Ms L (FBellmanU s_cap B_min (p + 1) y) Ppv d n y ∧
      termP K.p data wbar r.2 Ms L (FCov y) Ppv d n y = termP K.p data wbar s Ms L (FCov y) Ppv d n y ∧
      termO K.p data wbar r.2 Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y =
        termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y ∧
      termO K.p data wbar r.2 Ms L (fun _ => False) (gNew B_min) d n y =
        termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n y ∧
      termO K.p data wbar r.2 Ms L (fun _ => False) price d n y =
        termO K.p data wbar s Ms L (fun _ => False) price d n y := by
    intro r hr
    obtain ⟨hbl, hcalls, hlpv, hapv⟩ := hblocks_r r hr
    exact ⟨hlpv, hapv,
      termP_congr_state hbl hcalls Ms L _ Ppv d n y,
      termP_congr_state hbl hcalls Ms L _ Ppv d n y,
      termP_congr_state hbl hcalls Ms L _ Ppv d n y,
      termO_blocks wbar hbl hcalls Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y,
      termO_blocks wbar hbl hcalls Ms L (fun _ => False) (gNew B_min) d n y,
      termO_blocks wbar hbl hcalls Ms L (fun _ => False) price d n y⟩
  -- Replace `r.2` by `s` in all digest-only terms using support congruence
  set T_A1 := termP K.p data wbar s Ms L (FOnlyA (p + 1) y) Ppv d n y
  set T_U1 := termP K.p data wbar s Ms L (FBellmanU s_cap B_min (p + 1) y) Ppv d n y
  set T_Cov0 := termP K.p data wbar s Ms L (FCov y) Ppv d n y
  set T_Ext0 := termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y
  set T_gN0 := termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n y
  set T_pr0 := termO K.p data wbar s Ms L (fun _ => False) price d n y
  have hT_Cov_le : T_Cov0 ≤ termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1) :=
    (termP_le_of_le s Ms L (FCov_h1 y) Ppv d n y).trans (termP_mono_k hw (FCov_monoP (y + 1)) s Ms L Ppv d n (Nat.le_succ y))
  have hT_Ext_le : T_Ext0 ≤ termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1) :=
    termO_mono hw hExtra_props s Ms L (fun _ => False) d n (Nat.le_succ y)
  have hT_gN_le : T_gN0 ≤ termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) :=
    termO_mono hw hgNew_props s Ms L (fun _ => False) d n (Nat.le_succ y)
  have hT_pr_le : T_pr0 ≤ termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1) :=
    termO_mono hw hprice_props s Ms L (fun _ => False) d n (Nat.le_succ y)
  -- Rewrite the expectation as `E[1 - W_r * S_r] + E[psiU r] + const_terms`
  have hrew_sum : ∑' r, Pr{let z ← step}[z = r] *
        (((if HasFailPV Fail (livePV K.p data r.2 L P) then (1 : ℝ≥0∞)
           else 1 - coreWeightB K r.2 F_arm' y *
             (1 - termP K.p data wbar r.2 Ms L
               (if K.Armed r.2 then FOnlyA (p + 1) y else FBellmanU s_cap B_min (p + 1) y)
               (livePV K.p data r.2 L P) d n y)) +
          psiU K data wbar Fail r.2 F_arm' (allPV K data r.2 P) Ms L d R y +
          (y : ℝ≥0∞) * (ν * termO K.p data wbar r.2 Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y) +
          (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar r.2 Ms L (FCov y) (livePV K.p data r.2 L P) d n y) +
          (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar r.2 Ms L (fun _ => False) (gNew B_min) d n y) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar r.2 Ms L (fun _ => False) price d n y) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν)) +
         lam Lmax (livePairs L P).length y) =
      (1 - ∑' r, Pr{let z ← step}[z = r] *
          (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1))) +
      (∑' r, Pr{let z ← step}[z = r] * psiU K data wbar Fail r.2 F_arm' (allPV K data s P) Ms L d R y) +
      (y : ℝ≥0∞) * (ν * T_Ext0) + (y : ℝ≥0∞) * (ν * covCap * T_Cov0) +
      (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
      (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
      ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
      (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
      ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
      (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
      lam Lmax ℓ y := by
    have hcongr : ∀ r, Pr{let z ← step}[z = r] *
          (((if HasFailPV Fail (livePV K.p data r.2 L P) then (1 : ℝ≥0∞)
             else 1 - coreWeightB K r.2 F_arm' y *
               (1 - termP K.p data wbar r.2 Ms L
                 (if K.Armed r.2 then FOnlyA (p + 1) y else FBellmanU s_cap B_min (p + 1) y)
                 (livePV K.p data r.2 L P) d n y)) +
            psiU K data wbar Fail r.2 F_arm' (allPV K data r.2 P) Ms L d R y +
            (y : ℝ≥0∞) * (ν * termO K.p data wbar r.2 Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y) +
            (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar r.2 Ms L (FCov y) (livePV K.p data r.2 L P) d n y) +
            (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar r.2 Ms L (fun _ => False) (gNew B_min) d n y) +
            (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar r.2 Ms L (fun _ => False) price d n y) +
            ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
            (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
            ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
            (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν)) +
           lam Lmax (livePairs L P).length y) =
        Pr{let z ← step}[z = r] * (1 - coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1)) +
        Pr{let z ← step}[z = r] * psiU K data wbar Fail r.2 F_arm' (allPV K data s P) Ms L d R y +
        Pr{let z ← step}[z = r] *
          ((y : ℝ≥0∞) * (ν * T_Ext0) + (y : ℝ≥0∞) * (ν * covCap * T_Cov0) +
           (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
           (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
           ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
           (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
           ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
           (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
           lam Lmax ℓ y) := fun r => by
      by_cases hr : r ∈ support step
      · obtain ⟨hlpv, hapv, hA1e, hU1e, hCe, hEe, hGe, hPe⟩ := hterm_inv r hr
        rw [hlpv, hapv, ite_eq_right hnf, hCe, hEe, hGe, hPe]
        have hT_ite : termP K.p data wbar r.2 Ms L
            (if K.Armed r.2 then FOnlyA (p + 1) y else FBellmanU s_cap B_min (p + 1) y) Ppv d n y =
            if K.Armed r.2 then T_A1 else T_U1 := by
          split_ifs
          · exact hA1e
          · exact hU1e
        rw [hT_ite]; ring
      · rw [prEvent_eq_zero_of_not_mem_support _ hr]; simp
    simp_rw [hcongr]
    rw [tsum_add, tsum_add, tsum_one_sub step _ (fun r => mul_le_one' (coreWeightB_le_one K r.2 F_arm' y) tsub_le_self),
      ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
    ring
  rw [hrew_sum]
  -- Apply `psiU_ordinary`!
  have hpsi : ∑' r, Pr{let z ← step}[z = r] * psiU K data wbar Fail r.2 F_arm' (allPV K data s P) Ms L d R y ≤
      psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
        (if armNow = false ∧ FreshF then ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) else 0) :=
    psiU_ordinary K data wbar Fail model hMp hMi hw hB.ctxInv hB.gc hB.rinv
      (by rw [allPV_map_fst]; exact hB.pinv) qx hnew armNow (fun ha _ => by
        rw [unsignedPV_allPV]; rw [harmNow, decide_eq_false_iff_not] at ha
        intro hn; exact ha (Or.inr ⟨hsig, hn⟩))
  have h1_T_A1 : 1 - T_A1 = termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y :=
    one_sub_termP_FOnlyA K data wbar hw s Ms L Ppv d n y (p + 1) y (by push_cast; linarith)
  have h1_T_U1 : 1 - T_U1 = termP K.p data wbar s Ms L (SBellmanU s_cap B_min (p + 1) y) Ppv d n y :=
    one_sub_termP_FBellmanU K data wbar s_cap B_min hw s Ms L Ppv d n y (p + 1) y (by push_cast; linarith)
  -- Main comparison: `1 - E[W_r * (1 - T_r)] + (if armNow = false ∧ FreshF then ... else 0)` vs `1 - Ws * (1 - T_prev) + extra`
  have hmain : (1 - ∑' r, Pr{let z ← step}[z = r] *
          (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1))) +
        (if armNow = false ∧ FreshF then ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) else 0) ≤
      (1 - Ws * (1 - termP K.p data wbar s Ms L
          (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
        (ν * T_Ext0 + ν * covCap * T_Cov0 + ν * failCoefU x * failMass Fail +
          cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) := by
    have ha1 : Ws * (1 - termP K.p data wbar s Ms L
          (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1)) ≤ 1 :=
      mul_le_one' (coreWeightB_le_one K s F_arm (y + 1)) tsub_le_self
    have hb1 : ∑' r, Pr{let z ← step}[z = r] *
          (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1)) ≤ 1 := by
      calc _ ≤ ∑' r, Pr{let z ← step}[z = r] * 1 :=
            tsum_le_tsum fun r => mul_le_mul_right (mul_le_one' (coreWeightB_le_one K r.2 F_arm' y) tsub_le_self) _
        _ = 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_eq_one _
    refine one_sub_add_le' ha1 hb1 ?_
    by_cases harm : K.Armed s
    · have ha_t : armNow = true := by rw [harmNow]; simp [harm]
      simp only [harm, ha_t, Bool.true_eq_false, false_and, ite_true, ite_false, add_zero]
      rw [one_sub_termP_FOnlyA K data wbar hw s Ms L Ppv d n (y + 1) p (y + 1) (by push_cast; linarith)]
      have hS_le : ∀ r : HashOutput × State, coreWeightB K r.2 F_arm' y * (1 - T_A1) ≤
          coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1) := fun r =>
        mul_le_mul_right (by
          split_ifs
          · exact le_rfl
          · exact tsub_le_tsub_left (termP_le_of_le s Ms L (FBellmanU_le_FOnlyA s_cap B_min (p + 1) y) Ppv d n y) 1) _
      have hterm_mono : termP K.p data wbar s Ms L (SOnlyA p (y + 1)) Ppv d n (y + 1) ≤
          probeFactor p * (1 - 1 / space) * termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y := by
        have h1 : termP K.p data wbar s Ms L (SOnlyA p (y + 1)) Ppv d n (y + 1) ≤
            termP K.p data wbar s Ms L (SOnlyA p (y + 1)) Ppv d n y := by
          rw [← one_sub_termP_FOnlyA K data wbar hw s Ms L Ppv d n (y + 1) p (y + 1) (by push_cast; linarith),
            ← one_sub_termP_FOnlyA K data wbar hw s Ms L Ppv d n y p (y + 1) (by push_cast; linarith)]
          exact tsub_le_tsub_left (termP_mono_k hw (FOnlyA_monoP p (y + 1)) s Ms L Ppv d n (Nat.le_succ y)) 1
        refine h1.trans ?_
        rw [← termP_const_mul]
        exact termP_le_of_le s Ms L (fun P' e => SOnlyA_probe p y hpy_lt P' e) Ppv d n y
      refine le_trans ?_ le_self_add
      calc Ws * termP K.p data wbar s Ms L (SOnlyA p (y + 1)) Ppv d n (y + 1)
          ≤ Ws * (probeFactor p * (1 - 1 / space) * termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y) :=
            mul_le_mul_right hterm_mono _
        _ = (probeFactor p * (1 - 1 / space) * Ws) * (1 - T_A1) := by rw [h1_T_A1]; ring
        _ ≤ Wm * (1 - T_A1) := mul_le_mul_left (hcore_surv.1 harm) _
        _ = ∑' r, Pr{let z ← step}[z = r] * (coreWeightB K r.2 F_arm' y * (1 - T_A1)) := by
            rw [hWm, ← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
        _ ≤ _ := tsum_le_tsum fun r => mul_le_mul_right (hS_le r) _
    · rw [ite_eq_right harm, one_sub_termP_FBellmanU K data wbar s_cap B_min hw s Ms L Ppv d n (y + 1) p (y + 1) (by push_cast; linarith)]
      have hterm_anti : termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1) ≤
          termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n y := by
        rw [← one_sub_termP_FBellmanU K data wbar s_cap B_min hw s Ms L Ppv d n (y + 1) p (y + 1) (by push_cast; linarith),
          ← one_sub_termP_FBellmanU K data wbar s_cap B_min hw s Ms L Ppv d n y p (y + 1) (by push_cast; linarith)]
        exact tsub_le_tsub_left (termP_mono_k hw (FBellmanU_monoP s_cap B_min p (y + 1)) s Ms L Ppv d n (Nat.le_succ y)) 1
      -- Express `∑' r, Pr[r] * (W_r * (1 - if Armed r then T_A1 else T_U1))` as `Wm * termP SOnlyA + Wu * termP SDelta`!
      have hE_split : Wm * termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y +
            Wu * termP K.p data wbar s Ms L (SDelta s_cap B_min y) Ppv d n y =
          ∑' r, Pr{let z ← step}[z = r] *
            (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1)) := by
        rw [hWm, hWu, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
        refine tsum_congr fun r => ?_
        by_cases ha' : K.Armed r.2
        · rw [ite_eq_left ha', ite_eq_left ha', h1_T_A1]; ring
        · rw [ite_eq_right ha', ite_eq_right ha', h1_T_U1]
          have hsum_U : termP K.p data wbar s Ms L (SBellmanU s_cap B_min (p + 1) y) Ppv d n y =
              termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y +
              termP K.p data wbar s Ms L (SDelta s_cap B_min y) Ppv d n y := by
            unfold SBellmanU; rw [termP_add]
          rw [hsum_U]; ring
      by_cases hcond : armNow = false ∧ FreshF
      · -- Unarmed fresh `IsFleafIn` with `¬NearAny Ppv d`!
        rw [ite_eq_left hcond]
        obtain ⟨hna_r, hWm_ge⟩ := (hcore_surv.2 harm).1 ⟨hcond.1, hsig, hcond.2⟩
        have hWu_eq_Wm : Wu = Wm := by
          refine tsum_congr fun r => ?_
          by_cases hr : r ∈ support step
          · rw [ite_eq_right (hna_r r hr)]
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
        have hWs_ge_min : wMinOf x ≤ Ws := by
          rw [hWs]; unfold coreWeightB ccFactor
          rw [contactCount_eq_zero_of_not_armed K hnw harm]; simp [hW_ge_min]
        have hbase_bd : baseCoefU K data wbar Fail s Ms L d y ≤
            termP K.p data wbar s Ms L (fun _ e => (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
              (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e) Ppv d n y +
            failCoefU x * failMass Fail :=
          baseCoefU_le_termP K data wbar Fail x Lmax hw hsig hB.pinv hB.minv
            (by have hlc := hB.lcinv; unfold LiveCachedInv at hlc ⊢; omega) hlen (by have := hB.hpy; omega)
        have hpt_fleaf : ∀ P' e,
            Ws * SBellmanU s_cap B_min p (y + 1) P' e +
              ν * ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
                (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e) ≤
            Wm * SBellmanU s_cap B_min (p + 1) y P' e +
              ν * hExtraRate x Lmax s_cap B_min covCap e + ν * covCap * FCov y P' e := fun P' e =>
          survival_step_unarmed_fleaf hbp hB.hpy (coreWeightB_le_one K s F_arm (y + 1)) hWs_ge_min hWm_ge P' e
        rw [← hE_split, hWu_eq_Wm, ← mul_add, ← termP_add]
        change Ws * termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1) +
            ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) ≤
          Wm * termP K.p data wbar s Ms L (SBellmanU s_cap B_min (p + 1) y) Ppv d n y +
            (ν * T_Ext0 + ν * covCap * T_Cov0 + ν * failCoefU x * failMass Fail +
              cNearDrop * (s_cap + 3 * deltaCap B_min) * ν)
        calc Ws * termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1) +
              ν * min 1 (baseCoefU K data wbar Fail s Ms L d y)
            ≤ Ws * termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n y +
              ν * (termP K.p data wbar s Ms L (fun _ e => (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax +
                  (x : ℝ≥0∞) * ν + (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e) Ppv d n y +
                failCoefU x * failMass Fail) :=
              add_le_add (mul_le_mul_right hterm_anti _) (mul_le_mul_right ((min_le_right _ _).trans hbase_bd) _)
          _ = termP K.p data wbar s Ms L (fun P' e => Ws * SBellmanU s_cap B_min p (y + 1) P' e +
                ν * ((signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x Lmax + (x : ℝ≥0∞) * ν +
                  (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear e)) Ppv d n y +
              ν * failCoefU x * failMass Fail := by
              rw [termP_add (F := fun P' e => Ws * SBellmanU s_cap B_min p (y + 1) P' e),
                termP_const_mul, termP_const_mul]; ring
          _ ≤ termP K.p data wbar s Ms L (fun P' e => Wm * SBellmanU s_cap B_min (p + 1) y P' e +
                ν * hExtraRate x Lmax s_cap B_min covCap e + ν * covCap * FCov y P' e) Ppv d n y +
              ν * failCoefU x * failMass Fail :=
              add_le_add (termP_le_of_le s Ms L hpt_fleaf Ppv d n y) le_rfl
          _ = Wm * termP K.p data wbar s Ms L (SBellmanU s_cap B_min (p + 1) y) Ppv d n y +
              (ν * T_Ext0 + ν * covCap * T_Cov0 + ν * failCoefU x * failMass Fail) := by
              rw [termP_add, termP_add, termP_const_mul, termP_const_mul, termP_const_mul,
                termP_of_indep s Ms L (hExtraRate x Lmax s_cap B_min covCap) Ppv d n y]; ring
          _ ≤ _ := add_le_add le_rfl le_self_add
      · -- All other unarmed classes: zero extra `psiU` payment!
        rw [ite_eq_right hcond, add_zero, ← hE_split]
        have hnc : ¬(armNow = false ∧ ¬signatureLimit < L.length ∧ FreshF) := fun hc => hcond ⟨hc.1, hc.2.2⟩
        have hpt := (hcore_surv.2 harm).2 hnc
        have herr_le : termP K.p data wbar s Ms L
              (fun P' e => if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                (s_cap + 3 * deltaCap B_min) * ν else 0) Ppv d n y ≤
            cNearDrop * (s_cap + 3 * deltaCap B_min) * ν := by
          by_cases hNear : NearAny Ppv d
          · have hrew : (fun P' e => if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                  (s_cap + 3 * deltaCap B_min) * ν else (0 : ℝ≥0∞)) =
                fun P' e => ((s_cap + 3 * deltaCap B_min) * ν) * (if NearAny P' e then 0 else 1) :=
              funext fun P' => funext fun e => by by_cases h1 : NearAny P' e <;> simp [hsig, hNear, h1]
            rw [hrew, termP_const_mul]
            calc ((s_cap + 3 * deltaCap B_min) * ν) *
                  termP K.p data wbar s Ms L (fun P' e => if NearAny P' e then 0 else 1) Ppv d n y
                ≤ ((s_cap + 3 * deltaCap B_min) * ν) * cNearDrop :=
                  mul_le_mul_right (termP_notNear_le_cNearDrop K data wbar hw hB.minv hNear) _
              _ = cNearDrop * (s_cap + 3 * deltaCap B_min) * ν := by ring
          · have hrew : (fun P' e => if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                  (s_cap + 3 * deltaCap B_min) * ν else (0 : ℝ≥0∞)) = fun _ _ => 0 :=
              funext fun P' => funext fun e => by simp [hNear]
            rw [hrew, termP_const hw]; exact bot_le
        calc Ws * termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1)
            ≤ Ws * termP K.p data wbar s Ms L (SBellmanU s_cap B_min p (y + 1)) Ppv d n y :=
              mul_le_mul_right hterm_anti _
          _ = termP K.p data wbar s Ms L (fun P' e => Ws * SBellmanU s_cap B_min p (y + 1) P' e) Ppv d n y :=
              (termP_const_mul s Ms L _ _ Ppv d n y).symm
          _ ≤ termP K.p data wbar s Ms L (fun P' e => Wm * SOnlyA (p + 1) y P' e +
                Wu * SDelta s_cap B_min y P' e +
                (if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                  (s_cap + 3 * deltaCap B_min) * ν else 0)) Ppv d n y :=
              termP_le_of_le s Ms L hpt Ppv d n y
          _ = (Wm * termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y +
                Wu * termP K.p data wbar s Ms L (SDelta s_cap B_min y) Ppv d n y) +
              termP K.p data wbar s Ms L
                (fun P' e => if ¬signatureLimit < L.length ∧ NearAny Ppv d ∧ ¬NearAny P' e then
                  (s_cap + 3 * deltaCap B_min) * ν else 0) Ppv d n y := by
              rw [termP_add, termP_add, termP_const_mul, termP_const_mul]
          _ ≤ (Wm * termP K.p data wbar s Ms L (SOnlyA (p + 1) y) Ppv d n y +
                Wu * termP K.p data wbar s Ms L (SDelta s_cap B_min y) Ppv d n y) +
              (ν * T_Ext0 + ν * covCap * T_Cov0 + ν * failCoefU x * failMass Fail +
                cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) :=
              add_le_add le_rfl (herr_le.trans le_add_self)
  -- Final assembly of all 11 terms for Case 2!
  rw [← hPpv, ite_eq_right hnf]
  have hys : (y : ℝ≥0∞) ≤ ((y + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ y
  have hyn : ((y + n : ℕ) : ℝ≥0∞) ≤ (((y + 1) + n : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : y + n ≤ (y + 1) + n)
  calc _ ≤ (1 - ∑' r, Pr{let z ← step}[z = r] *
              (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1))) +
          (psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
            (if armNow = false ∧ FreshF then ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) else 0)) +
          (y : ℝ≥0∞) * (ν * T_Ext0) + (y : ℝ≥0∞) * (ν * covCap * T_Cov0) +
          (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam Lmax ℓ (y + 1) := by
            gcongr
            exact lam_mono le_rfl (Nat.le_succ y)
    _ = ((1 - ∑' r, Pr{let z ← step}[z = r] *
              (coreWeightB K r.2 F_arm' y * (1 - if K.Armed r.2 then T_A1 else T_U1))) +
            (if armNow = false ∧ FreshF then ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) else 0)) +
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
          (y : ℝ≥0∞) * (ν * T_Ext0) + (y : ℝ≥0∞) * (ν * covCap * T_Cov0) +
          (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam Lmax ℓ (y + 1) := by ring
    _ ≤ ((1 - Ws * (1 - termP K.p data wbar s Ms L
              (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
            (ν * T_Ext0 + ν * covCap * T_Cov0 + ν * failCoefU x * failMass Fail +
              cNearDrop * (s_cap + 3 * deltaCap B_min) * ν)) +
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
          (y : ℝ≥0∞) * (ν * T_Ext0) + (y : ℝ≥0∞) * (ν * covCap * T_Cov0) +
          (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam Lmax ℓ (y + 1) := by gcongr
    _ = (1 - Ws * (1 - termP K.p data wbar s Ms L
            (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * T_Ext0) +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * covCap * T_Cov0) +
          (y : ℝ≥0∞) * (landing * wbar * T_gN0) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * T_pr0) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          ((y + 1 : ℕ) : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam Lmax ℓ (y + 1) := by push_cast; ring
    _ ≤ _ := by gcongr

/-- Unified ordinary query step for `GoodBellman` (covers both fresh digest pairs and all 6 non-digest classes!). -/
theorem goodBellman_ordinary
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hparseD : ∀ q call, model.Plain (ForsPotential.pblk K.p data q call))
    (hkindD : ∀ q call, K.tg.kind (ForsPotential.pblk K.p data q call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : x + digestAttemptLimit ≤ Cmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1)
    (L : QueryLog SigningSpec) (qx : HashInput)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ v, GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (next v) y) :
    GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L
      (liftM (CostSpec.query (.inl (.inr (.inl qx)))) >>= next) (y + 1) := by
  intro budget s F_arm P Ms d R m p hB
  have hw : wbar ≤ 1 := hfair.le_one
  have hpy_lt : (p + y + 1 : ℝ) < spaceReal := by
    have : ((p + (y + 1) : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  have hpy0_lt : (p + y : ℝ) < spaceReal := by linarith
  have hp_le_x : p ≤ x := by have := hB.hpy; omega
  have hp_lt : (p : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hp_le_x) hbp.hx1
  have hBmin_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hbp.Bmin_le_one
  have hsCap_nt : s_cap ≠ ⊤ := ne_top_of_le_ne_top hBmin_nt hbp.sCap_le_Bmin
  have hprice_props : MonoFin price := ⟨price_mono, fun e => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((price_le_landing e).trans ForsPrice.landing_le_one)⟩
  have hgNew_props : MonoFin (gNew B_min) := gNew_monoFin hBmin_nt
  have hExtra_props : MonoFin (hExtraRate x Lmax s_cap B_min covCap) := hExtraRate_monoFin x Lmax covCap hsCap_nt hBmin_nt
  -- Short-circuit if budget = 0
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul]
    refine (finalBellman_le_split K data R F_arm (y + 1) ((none, [], [], []), s)).trans ?_
    have hfv : finalValue K.p data K.tg K.initial R ((none, [], [], []), s) = 0 := rfl
    have ha4 : finalA4Unarmed K data.root F_arm none R s = 0 := rfl
    dsimp only
    rw [hfv, mul_zero, mul_zero, add_zero, List.append_nil, ha4, add_zero]
    unfold potBellman
    refine le_trans ?_ le_self_add
    by_cases hsig : signatureLimit < L.length
    · rw [ite_eq_left hsig]
      refine tsub_le_tsub_left (mul_le_of_le_one_right' ?_) 1
      by_cases ha : K.Armed s
      · rw [ite_eq_left ha]
        unfold SOnlyA
        rw [ite_eq_right (by rintro ⟨_, h, _⟩; cases h), one_mul]
        exact bellmanA_le_one p (y + 1) _ (by push_cast; linarith)
      · rw [ite_eq_right ha]
        exact SBellmanU_le_one s_cap B_min p (y + 1) (by push_cast; linarith) [] 0
    · rw [ite_eq_right hsig]
      refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))))
      by_cases hf : HasFailPV Fail (livePV K.p data s L P)
      · rw [ite_eq_left hf]; exact tsub_le_self
      · rw [ite_eq_right hf]; exact tsub_le_tsub_left (mul_le_of_le_one_right' tsub_le_self) 1
  -- Helper: LHS is always ≤ 1
  have hLHS_le1 : ∑' out, Pr{let z ← (interp K.tg K.initial model
        (liftM (CostSpec.query (.inl (.inr (.inl qx)))) >>= next) budget s)}[z = out] *
        (cHit * finalBellman K data R out) ≤ 1 := by
    calc _ ≤ ∑' out, Pr{let z ← (interp K.tg K.initial model
          (liftM (CostSpec.query (.inl (.inr (.inl qx)))) >>= next) budget s)}[z = out] * 1 :=
          tsum_le_tsum fun out => mul_le_mul_right (mul_le_one' cHit_le_one (finalBellman_le_one K data R out)) _
      _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
  -- Short-circuit if `lam ≥ 1`
  set ℓ := (livePairs L P).length with hℓ
  by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
  · exact hLHS_le1.trans (one_le_potBellman_of_lam K data wbar Fail x Lmax s_cap B_min covCap hcap)
  have hlen : ℓ ≤ Lmax := by by_contra hlt; exact hcap (one_le_lam (by omega) (y + 1))
  -- Short-circuit if `coreWeight = 0`
  by_cases hcw0 : coreWeight K s F_arm = 0
  · exact hLHS_le1.trans (one_le_potBellman_of_cw_zero K data wbar Fail x Lmax s_cap B_min covCap hcw0)
  -- Short-circuit if `¬signatureLimit < L.length ∧ HasFailPV Fail (livePV K.p data s L P)`
  by_cases hfail_sc : ¬signatureLimit < L.length ∧ HasFailPV Fail (livePV K.p data s L P)
  · exact hLHS_le1.trans (one_le_potBellman_of_hasFail K data wbar Fail x Lmax s_cap B_min covCap hfail_sc.1 hfail_sc.2)
  have hW_ge_min : wMinOf x ≤ coreWeight K s F_arm := by
    rcases coreLB_or K hB.coreLB with h0 | hlb
    · exact absurd h0 hcw0
    · exact (pow_le_pow_of_le_one bot_le (probeFactor_le_one x hbp.hx1) (by have := hB.hmy; omega)).trans hlb
  have hnw : ¬K.WotsBad s := fun hw0 => hcw0 (by unfold coreWeight; rw [ite_eq_left hw0]; simp)
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  by_cases hnew : ∃ (q : Pair) (call : DigestCall), qx = ForsPotential.pblk K.p data q call ∧
      s.cache (ForsPotential.pblk K.p data q firstCall) = none
  · -- ========================================================================
    -- CASE 1: Fresh digest block! Presample whole pair `q`; `coreWeight`, `Armed`, `m`, `p`, `F_arm` unchanged!
    -- ========================================================================
    obtain ⟨q, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (ForsPotential.pblk K.p data q call) = none := hB.pinv.first q hp0
    have hrate : MsgLive L q.1 → Rate K.p data wbar s q.1 := fun hlive =>
      rate_of_fair hfair s q.1 (by have := countInvOwn_live hB.cinv q.1 hlive; omega)
        (le_trans (landedCount_le hB.pinv L hlive) hlen)
    rw [ordinaryStep_plain _ _ _ _ (hparseD q c)]
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul]
    have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
        pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := fun F => by
      unfold pairE; rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hpre : ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
          ∑' out, Pr{let z ← (interp K.tg K.initial model (next v) (budget - 1)
            (s.store (ForsPotential.pblk K.p data q c) v))}[z = out] * (cHit * finalBellman K data R out) ≤
        pairE (fun u => ∑' out, Pr{let z ← (interp K.tg K.initial model (next (u c)) (budget - 1)
            (withPair K.p data s q u))}[z = out] * (cHit * finalBellman K data R out)) := by
      rw [hpairE]
      exact interp_presample_newF K.tg K.initial model (ForsPotential.pblk K.p data q)
        (pblk_call_injective K.p data q) (hkindD q) c next (budget - 1) s hfresh _
        (fun out i v hc => mul_le_mul_right (finalBellman_store_digest K data R out _ v hc
          (initial_none_of_fresh K.initial s hB.debtInv.prepared _ (hfresh i))
          (msgInput_digestInput K.p data.root q.1 q.2 i) (hkindD q i)) cHit)
    -- `BellmanInv` preservation for `withPair K.p data s q u` (keeping `m`, `p`, `F_arm` unchanged!)
    have hwp_facts : ∀ u : DigestCall → HashOutput,
        (K.Armed (withPair K.p data s q u) ↔ K.Armed s) ∧
        K.contactCount (withPair K.p data s q u) = K.contactCount s ∧
        coreWeight K (withPair K.p data s q u) F_arm = coreWeight K s F_arm ∧
        BellmanInv K data x model (withPair K.p data s q u) F_arm (addPair P q u) (addMsg Ms q.1) L d R m p y := by
      intro u
      have hgen : ∀ {k : ℕ} (xs : Fin k → HashInput) (us : Fin k → HashOutput) (st : State),
          (∀ i, IsMsgInput (xs i)) → (∀ i, model.Plain (xs i)) → (∀ i, K.tg.kind (xs i) = .none) → (∀ i, st.cache (xs i) = none) →
          Function.Injective xs →
          HiddenDebt.Inv K.tg K.initial st p → K.Inv st → GuessCached model st →
          CoreLB K st F_arm m x → JointDebtBound K st F_arm p →
          (K.Armed (storeAll xs us st) ↔ K.Armed st) ∧
          K.contactCount (storeAll xs us st) = K.contactCount st ∧
          coreWeight K (storeAll xs us st) F_arm = coreWeight K st F_arm ∧
          HiddenDebt.Inv K.tg K.initial (storeAll xs us st) p ∧
          K.Inv (storeAll xs us st) ∧
          GuessCached model (storeAll xs us st) ∧ CoreLB K (storeAll xs us st) F_arm m x ∧
          JointDebtBound K (storeAll xs us st) F_arm p := by
        intro k
        induction k with
        | zero =>
            intro xs us st _ _ _ _ _ hd hk hgc hlb hjb
            exact ⟨Iff.rfl, rfl, rfl, hd, hk, hgc, hlb, hjb⟩
        | succ k ih =>
            intro xs us st hm hpl hk0 hfr hinj hd hki hgc hlb hjb
            rw [storeAll_succ]
            have hi0 := initial_none_of_fresh K.initial st hd.prepared (xs 0) (hfr 0)
            have hw0 := wots_store_digest K (us 0) (hfr 0) hi0 (hm 0)
            have hd1 : HiddenDebt.Inv K.tg K.initial (st.store (xs 0) (us 0)) p :=
              hd.same K.tg K.initial (fun c => debts_store_untargeted K.tg K.initial st (xs 0) (us 0) (hk0 0) c)
                (fun y v hy => (extends_store st (xs 0) (us 0) (hfr 0)).1 y v (hd.prepared y v hy))
            have hki1 : K.Inv (st.store (xs 0) (us 0)) := by
              refine K.inv_step model hMp hMi (.inl (.inr (.inl (xs 0)))) st hki (us 0, st.store (xs 0) (us 0)) ?_
              rw [costStep_ordinary, ordinaryStep_plain _ _ _ _ (hpl 0), readOutside_fresh _ st (hfr 0), support_map]
              exact ⟨us 0, by simp, rfl⟩
            have hgc1 : GuessCached model (st.store (xs 0) (us 0)) := by
              intro g hg
              obtain ⟨y0, a, v, hp0', hg0', hc0'⟩ := hgc g hg
              exact ⟨y0, a, v, hp0', hg0', fun hnone => by
                have := (extends_store st (xs 0) (us 0) (hfr 0)).1 y0
                cases hy0 : st.cache y0 with
                | none => exact hc0' hy0
                | some w0 => rw [this w0 hy0] at hnone; cases hnone⟩
            have hlb1 := coreLB_store_digest K (us 0) (hfr 0) hi0 (hm 0) (hk0 0) hlb
            have hjb1 := jointDebtBound_store_digest K (us 0) (hm 0) (hk0 0) hjb
            have hfr1 : ∀ i : Fin k, (st.store (xs 0) (us 0)).cache (Fin.tail xs i) = none := fun i => by
              rw [store_cache_ne st (xs 0) (Fin.tail xs i) (fun e => Fin.succ_ne_zero i (hinj e))]
              exact hfr i.succ
            obtain ⟨hA', hC', hW', hd', hki', hgc', hlb', hjb'⟩ :=
              ih (Fin.tail xs) (Fin.tail us) (st.store (xs 0) (us 0))
                (fun i => hm i.succ) (fun i => hpl i.succ) (fun i => hk0 i.succ) hfr1
                (fun i j hij => Fin.succ_inj.1 (hinj hij)) hd1 hki1 hgc1 hlb1 hjb1
            exact ⟨hA'.trans hw0.2.1, hC'.trans hw0.2.2,
              hW'.trans (coreWeight_store_digest K (us 0) F_arm (hfr 0) hi0 (hm 0) (hk0 0)),
              hd', hki', hgc', hlb', hjb'⟩
      obtain ⟨hA', hC', hW', hd', hki', hgc', hlb', hjb'⟩ :=
        hgen (ForsPotential.pblk K.p data q) u s
          (fun i => msgInput_digestInput K.p data.root q.1 q.2 i) (hparseD q) (hkindD q) hfresh
          (pblk_call_injective K.p data q) hB.debtInv hB.ctxInv hB.gc hB.coreLB hB.jdb
      refine ⟨hA', hC', hW', hd', hki', hgc',
        fun c hc => by
          have hne := hB.rinv c hc; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
          rw [(extends_withPair hB.pinv hp0 u).2.1 c v hv]; simp,
        hlb', hjb', pinv_withPair hB.pinv hp0 u, minv_withPair hB.minv q u, hB.dinv,
        countInvOwn_withPair hB.cinv q u, liveCachedInv_withPair K.p data x hB.minv hB.lcinv q u,
        fun f hf => by
          have hne := hB.farmCached f hf; obtain ⟨v0, hv0⟩ := Option.ne_none_iff_exists'.1 hne
          rw [(extends_withPair hB.pinv hp0 u).1 _ v0 hv0]; simp,
        by have := hB.hpy; omega, by have := hB.hmy; omega⟩
    have hone : ∀ u, ∑' out, Pr{let z ← (interp K.tg K.initial model (next (u c)) (budget - 1)
          (withPair K.p data s q u))}[z = out] * (cHit * finalBellman K data R out) ≤
        potBellman K data wbar Fail x Lmax s_cap B_min covCap (withPair K.p data s q u) F_arm
          (addPair P q u) (addMsg Ms q.1) L d R p y := fun u =>
      h (u c) (budget - 1) (withPair K.p data s q u) F_arm (addPair P q u) (addMsg Ms q.1) d R m p
        (hwp_facts u).2.2.2
    refine le_trans (hpre.trans (pairE_mono hone)) ?_
    have hcwB_le : ∀ u, coreWeightB K s F_arm (y + 1) ≤ coreWeightB K (withPair K.p data s q u) F_arm y := fun u => by
      unfold coreWeightB
      rw [(hwp_facts u).2.2.1]
      exact mul_le_mul_right ((ccFactor_anti_r K s y).trans (by unfold ccFactor; rw [(hwp_facts u).2.1])) _
    have hlam : pairE (fun u => lam Lmax (livePairs L (addPair P q u)).length y) ≤ lam Lmax ℓ (y + 1) := by
      by_cases hlive : MsgLive L q.1
      · have hl : ∀ u : DigestCall → HashOutput,
            lam Lmax (livePairs L (addPair P q u)).length y =
            if Landed (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) y else lam Lmax ℓ y := fun u => by
          unfold addPair livePairs
          split_ifs with hl
          · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]; rfl
          · rfl
        simp only [hl]; exact le_of_eq (lam_newPair Lmax ℓ y)
      · have hl : ∀ u : DigestCall → HashOutput,
            lam Lmax (livePairs L (addPair P q u)).length y = lam Lmax ℓ y := fun u => by
          unfold addPair livePairs
          split_ifs with hl
          · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]; rfl
          · rfl
        simp only [hl, pairE_const]; exact lam_mono le_rfl (Nat.le_succ y)
    unfold potBellman
    rw [pairE_add]
    refine add_le_add ?_ hlam
    by_cases hsig : signatureLimit < L.length
    · simp only [ite_eq_left hsig]
      refine (pairE_mono fun u => ?_).trans (le_of_eq (pairE_const _))
      simp only [(hwp_facts u).1]
      refine tsub_le_tsub_left (mul_le_mul' (hcwB_le u) ?_) 1
      split_ifs
      · unfold SOnlyA; simp only [CoverAny, List.not_mem_nil, false_and, exists_false, ite_false, one_mul]
        exact bellmanA_anti_r p tsub_le_self hpy_lt
      · exact (SBellmanU_step_digest s_cap B_min p y hpy_lt [] 0).trans
          (add_le_add (mul_le_of_le_one_left' tsub_le_self) (mul_le_of_le_one_left' tsub_le_self))
    simp only [ite_eq_right hsig]
    set Ppv := livePV K.p data s L P with hPpv
    set n := signatureLimit - L.length with hn
    have hfail0 : ¬HasFailPV Fail Ppv := fun hf => hfail_sc ⟨hsig, hf⟩
    rw [ite_eq_right hfail0]
    -- Bound each of the 9 terms under `pairE`!
    set Ws := coreWeightB K s F_arm (y + 1) with hWs
    have hWs1 : Ws ≤ 1 := coreWeightB_le_one K s F_arm (y + 1)
    have htermO_extra : pairE (fun u => termO K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L
          (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n y) ≤
        termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1) :=
      termO_newPair hw hExtra_props hB.minv q hp0 L (fun _ => False) hrate d n y
    have htermO_gNew : pairE (fun u => termO K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L
          (fun _ => False) (gNew B_min) d n y) ≤
        termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) :=
      termO_newPair hw hgNew_props hB.minv q hp0 L (fun _ => False) hrate d n y
    have htermO_price : pairE (fun u => termO K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L
          (fun _ => False) price d n y) ≤
        termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1) :=
      termO_newPair hw hprice_props hB.minv q hp0 L (fun _ => False) hrate d n y
    have hpsiU : pairE (fun u => psiU K data wbar Fail (withPair K.p data s q u) F_arm
          (allPV K data (withPair K.p data s q u) (addPair P q u)) (addMsg Ms q.1) L d R y) ≤
        psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) := by
      simp_rw [allPV_addPair_fresh K data hB.pinv hp0]
      exact psiU_newPair K data wbar Fail hfair
        (by rw [allPV_map_fst]; exact hB.pinv) hB.minv q hp0 hB.debtInv.prepared hrate
    -- Split `pairE` over the 10 summands
    repeat rw [pairE_add]
    repeat rw [pairE_const_mul]
    repeat rw [pairE_const]
    have hqNotP : ∀ a ∈ Ppv, a.1 ≠ q := fun a ha heq => by
      obtain ⟨u0, h0, _⟩ := (hB.pinv.mem a.1).1 (mem_livePV.1 ha).1
      rw [heq, hp0] at h0; cases h0
    -- Term 1 + Term 4 (`FOnlyA`/`FBellmanU` and `FCov`)
    have hF_step : pairE (fun u => if HasFailPV Fail (livePV K.p data (withPair K.p data s q u) L (addPair P q u))
          then (1 : ℝ≥0∞)
          else 1 - coreWeightB K (withPair K.p data s q u) F_arm y *
            (1 - termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L
              (if K.Armed (withPair K.p data s q u) then FOnlyA p y else FBellmanU s_cap B_min p y)
              (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y)) ≤
        (1 - Ws * (1 - termP K.p data wbar s Ms L
            (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
          landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) +
          failMass Fail := by
      set F0 := if K.Armed s then FOnlyA p y else FBellmanU s_cap B_min p y with hF0
      set F1 := if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1) with hF1
      have hF0_m : MonoP F0 := by
        rw [hF0]; split_ifs
        · exact FOnlyA_monoP p y
        · exact FBellmanU_monoP s_cap B_min p y
      have hF1_m : MonoP F1 := by
        rw [hF1]; split_ifs
        · exact FOnlyA_monoP p (y + 1)
        · exact FBellmanU_monoP s_cap B_min p (y + 1)
      have hH1 : ∀ P' e, F0 P' e ≤ F1 P' e := fun P' e => by
        rw [hF0, hF1]; split_ifs
        · exact FOnlyA_h1 p y hpy_lt P' e
        · exact FBellmanU_h1 s_cap B_min p y hpy_lt P' e
      have hH2 : ∀ P' e, landing * (freshAvg Finset.univ fun v => F0 ((q, v) :: P') e) + (1 - landing) * F0 P' e ≤
          F1 P' e := fun P' e => by
        rw [hF0, hF1]; split_ifs
        · exact FOnlyA_h2 p y hpy_lt q P' e
        · exact FBellmanU_h2 s_cap B_min p y hpy_lt q P' e
      have hH3 : ∀ P' e, landing * ((freshAvg Finset.univ fun v => F0 ((q, v) :: P') e) - F0 P' e) ≤
          gNew B_min e := fun P' e => by
        rw [hF0]; split_ifs
        · exact (FOnlyA_h3 p y hpy0_lt q P' e).trans le_self_add
        · exact FBellmanU_h3 s_cap B_min p y hpy0_lt q P' e
      have hsplit_W : ∀ T : ℝ≥0∞, T ≤ 1 → 1 - Ws * (1 - T) = (1 - Ws) + Ws * T := fun T hT1 => by
        refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hWs1 tsub_le_self)) ?_).symm
        calc (1 - Ws) + Ws * T + Ws * (1 - T) = (1 - Ws) + Ws * (T + (1 - T)) := by ring
          _ = (1 - Ws) + Ws := by rw [add_tsub_cancel_of_le hT1, mul_one]
          _ = 1 := tsub_add_cancel_of_le hWs1
      have htp_le : pairE (fun u => termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L F0
            (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y) ≤
          termP K.p data wbar s Ms L F1 Ppv d n (y + 1) +
            landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) := by
        by_cases huq : Unsigned L q
        · simp_rw [livePV_addPair_fresh hB.pinv hp0 huq]
          refine (termP_newPair hw hB.minv q hp0 hqNotP hF0_m hF1_m (gNew B_min) hH1 hH2 hH3 L hrate d n y).trans ?_
          exact add_le_add le_rfl (mul_le_mul_right
            (termO_mono hw hgNew_props s Ms L (fun _ => False) d n (Nat.le_succ y)) _)
        · have hnotLive : ¬MsgLive L q.1 := fun hml => huq fun e he sig _ hEq => hml e he hEq.1
          have hlive_eq : ∀ u, livePV K.p data (withPair K.p data s q u) L (addPair P q u) = Ppv := fun u => by
            have hq_not : q ∉ P := fun h0 => by
              obtain ⟨u0, h0', _⟩ := (hB.pinv.mem q).1 h0; rw [hp0] at h0'; cases h0'
            unfold livePV addPair
            by_cases hl : Landed (blockIndex (u firstCall))
            · rw [ite_eq_left hl, List.filter_cons, ite_eq_right (by simpa using huq)]
              exact List.map_congr_left fun r hr =>
                Prod.ext rfl (pview_withPair_other s q r (fun heq => hq_not (heq ▸ (List.mem_filter.1 hr).1)) u)
            · rw [ite_eq_right hl]
              exact List.map_congr_left fun r hr =>
                Prod.ext rfl (pview_withPair_other s q r (fun heq => hq_not (heq ▸ (List.mem_filter.1 hr).1)) u)
          have hnotM : q.1 ∉ live L (addMsg Ms q.1) := fun hm => hnotLive (mem_live.1 hm).2
          have hterm_eq : ∀ u, termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L F0 Ppv d n y =
              termP K.p data wbar s Ms L F0 Ppv d n y := fun u => by
            rw [← termP_addMsg hB.minv L q.1]
            unfold termP termBaseP; congr 1; funext I
            exact grpAllP_withPair_other s q u _ (live L (addMsg Ms q.1)) hnotM Ppv d
          simp_rw [hlive_eq, hterm_eq]
          rw [pairE_const]
          exact ((termP_le_of_le s Ms L hH1 Ppv d n y).trans
            (termP_mono_k hw hF1_m s Ms L Ppv d n (Nat.le_succ y))).trans le_self_add
      have hpt_u : ∀ u, (if HasFailPV Fail (livePV K.p data (withPair K.p data s q u) L (addPair P q u))
            then (1 : ℝ≥0∞)
            else 1 - coreWeightB K (withPair K.p data s q u) F_arm y *
              (1 - termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L
                (if K.Armed (withPair K.p data s q u) then FOnlyA p y else FBellmanU s_cap B_min p y)
                (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y)) ≤
          (if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) +
          ((1 - Ws) + Ws * termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L F0
            (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y) := fun u => by
        simp only [(hwp_facts u).1]
        by_cases hf : HasFailPV Fail (livePV K.p data (withPair K.p data s q u) L (addPair P q u))
        · rw [ite_eq_left hf]
          have hlu : Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail := by
            obtain ⟨pv, hpv, hfv⟩ := hf
            obtain ⟨hmem_add, huns, hpveq⟩ := mem_livePV.1 hpv
            unfold addPair at hmem_add
            split_ifs at hmem_add with hl
            · rcases List.mem_cons.1 hmem_add with rfl | hmemP
              · rw [pview_withPair_self] at hpveq; rw [hpveq] at hfv; exact ⟨hl, hfv⟩
              · exfalso; apply hfail0
                have hq_not : q ∉ P := fun h0 => by
                  obtain ⟨u0, h0', _⟩ := (hB.pinv.mem q).1 h0; rw [hp0] at h0'; cases h0'
                rw [pview_withPair_other s q pv.1 (fun heq => hq_not (heq ▸ hmemP)) u] at hpveq
                exact ⟨pv, mem_livePV.2 ⟨hmemP, huns, hpveq⟩, hfv⟩
            · exfalso; apply hfail0
              have hq_not : q ∉ P := fun h0 => by
                obtain ⟨u0, h0', _⟩ := (hB.pinv.mem q).1 h0; rw [hp0] at h0'; cases h0'
              rw [pview_withPair_other s q pv.1 (fun heq => hq_not (heq ▸ hmem_add)) u] at hpveq
              exact ⟨pv, mem_livePV.2 ⟨hmem_add, huns, hpveq⟩, hfv⟩
          rw [ite_eq_left hlu]; exact le_self_add
        · rw [ite_eq_right hf]
          refine le_trans ?_ le_add_self
          have hT1 := termP_le_one (parameter := K.p) (data := data) (F := F0) hw (withPair K.p data s q u)
            (addMsg Ms q.1) L (fun _ _ => hF0_m.le_one _ _)
            (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y
          rw [← hsplit_W _ hT1]
          exact tsub_le_tsub_left (mul_le_mul_left (hcwB_le u) _) 1
      have hfail_e : pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) ≤
          failMass Fail := by
        have hrew : (fun u : DigestCall → HashOutput =>
            if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) =
            fun u => if Landed (blockIndex (u firstCall)) then (if (viewOf u).1 ∈ Fail then 1 else 0) else 0 :=
          funext fun u => by by_cases h1 : Landed (blockIndex (u firstCall)) <;> simp [h1]
        rw [hrew, pairE_landed (fun v => if v.1 ∈ Fail then 1 else 0) 0, mul_zero, add_zero]
        exact mul_le_of_le_one_left' ForsPrice.landing_le_one
      have hT1_prev : termP K.p data wbar s Ms L F1 Ppv d n (y + 1) ≤ 1 :=
        termP_le_one hw s Ms L (fun _ _ => hF1_m.le_one _ _) Ppv d n (y + 1)
      calc _ ≤ pairE (fun u => (if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) +
            ((1 - Ws) + Ws * termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L F0
              (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y)) := pairE_mono hpt_u
        _ = pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) +
            ((1 - Ws) + Ws * pairE (fun u => termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L F0
              (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y)) := by
            rw [pairE_add, pairE_add, pairE_const, pairE_const_mul]
        _ ≤ failMass Fail + ((1 - Ws) + Ws * (termP K.p data wbar s Ms L F1 Ppv d n (y + 1) +
              landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1))) :=
            add_le_add hfail_e (add_le_add le_rfl (mul_le_mul_right htp_le _))
        _ ≤ failMass Fail + ((1 - Ws) + Ws * termP K.p data wbar s Ms L F1 Ppv d n (y + 1) +
              1 * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1))) := by
            rw [mul_add, ← add_assoc (1 - Ws)]
            gcongr
        _ = (1 - Ws * (1 - termP K.p data wbar s Ms L F1 Ppv d n (y + 1))) +
              landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) +
              failMass Fail := by rw [one_mul, ← hsplit_W _ hT1_prev]; ring
    have hFCov_step : pairE (fun u => termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L (FCov y)
          (livePV K.p data (withPair K.p data s q u) L (addPair P q u)) d n y) ≤
        termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1) +
          landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1) := by
      by_cases huq : Unsigned L q
      · simp_rw [livePV_addPair_fresh hB.pinv hp0 huq]
        refine (termP_newPair hw hB.minv q hp0 hqNotP (FCov_monoP y) (FCov_monoP (y + 1)) price
          (FCov_h1 y) (FCov_h2 y q) (FCov_h3 y q) L hrate d n y).trans ?_
        exact add_le_add le_rfl (mul_le_mul_right
          (termO_mono hw hprice_props s Ms L (fun _ => False) d n (Nat.le_succ y)) _)
      · have hnotLive : ¬MsgLive L q.1 := fun hml => huq fun e he sig _ hEq => hml e he hEq.1
        have hlive_eq : ∀ u, livePV K.p data (withPair K.p data s q u) L (addPair P q u) = Ppv := fun u => by
          have hq_not : q ∉ P := fun h0 => by
            obtain ⟨u0, h0', _⟩ := (hB.pinv.mem q).1 h0; rw [hp0] at h0'; cases h0'
          unfold livePV addPair
          by_cases hl : Landed (blockIndex (u firstCall))
          · rw [ite_eq_left hl, List.filter_cons, ite_eq_right (by simpa using huq)]
            exact List.map_congr_left fun r hr =>
              Prod.ext rfl (pview_withPair_other s q r (fun heq => hq_not (heq ▸ (List.mem_filter.1 hr).1)) u)
          · rw [ite_eq_right hl]
            exact List.map_congr_left fun r hr =>
              Prod.ext rfl (pview_withPair_other s q r (fun heq => hq_not (heq ▸ (List.mem_filter.1 hr).1)) u)
        have hnotM : q.1 ∉ live L (addMsg Ms q.1) := fun hm => hnotLive (mem_live.1 hm).2
        have hterm_eq : ∀ u, termP K.p data wbar (withPair K.p data s q u) (addMsg Ms q.1) L (FCov y) Ppv d n y =
            termP K.p data wbar s Ms L (FCov y) Ppv d n y := fun u => by
          rw [← termP_addMsg hB.minv L q.1]
          unfold termP termBaseP; congr 1; funext I
          exact grpAllP_withPair_other s q u _ (live L (addMsg Ms q.1)) hnotM Ppv d
        simp_rw [hlive_eq, hterm_eq]
        rw [pairE_const]
        exact ((termP_le_of_le s Ms L (FCov_h1 y) Ppv d n y).trans
          (termP_mono_k hw (FCov_monoP (y + 1)) s Ms L Ppv d n (Nat.le_succ y))).trans le_self_add
    have hyx : (y : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by exact_mod_cast (by have := hB.hpy; omega : y ≤ x)
    have hys : (y : ℝ≥0∞) ≤ ((y + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ y
    calc _ ≤ ((1 - Ws * (1 - termP K.p data wbar s Ms L
              (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
            landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1) +
            failMass Fail) +
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
          (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1)) +
          (y : ℝ≥0∞) * (ν * covCap * (termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1) +
            landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) +
          (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d n (y + 1)) +
          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar *
            termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1)) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) := by
            gcongr
      _ ≤ (1 - Ws * (1 - termP K.p data wbar s Ms L
              (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
          psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False)
            (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1)) +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1)) +
          ((y + 1 : ℕ) : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False)
            (gNew B_min) d n (y + 1)) +
          ((y + 1 : ℕ) : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar *
            termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1)) +
          (((y + 1) + n : ℕ) : ℝ≥0∞) * failMass Fail +
          ((y + 1 : ℕ) : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
          ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
          ((y + 1 : ℕ) : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) := by
            have h1 : (y : ℝ≥0∞) * (ν * covCap * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) ≤
                (x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1) := by
              calc _ = covCap * ((y : ℝ≥0∞) * (ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) := by ring
                _ ≤ 1 * ((x : ℝ≥0∞) * (ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) :=
                  mul_le_mul' hcov (mul_le_mul_left hyx _)
                _ = _ := by ring
            have h2 : (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False)
                  (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1)) ≤
                ((y + 1 : ℕ) : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False)
                  (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1)) := mul_le_mul_left hys _
            have h3 : (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1)) ≤
                ((y + 1 : ℕ) : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1)) :=
              mul_le_mul_left hys _
            have h4 : (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) ≤
                ((y + 1 : ℕ) : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) := mul_le_mul_left hys _
            have h5 : (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) ≤
                ((y + 1 : ℕ) : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) := mul_le_mul_left hys _
            calc _ = (1 - Ws * (1 - termP K.p data wbar s Ms L
                      (if K.Armed s then FOnlyA p (y + 1) else FBellmanU s_cap B_min p (y + 1)) Ppv d n (y + 1))) +
                    psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R (y + 1) +
                    (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False)
                      (hExtraRate x Lmax s_cap B_min covCap) d n (y + 1)) +
                    (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov (y + 1)) Ppv d n (y + 1)) +
                    ((y + 1 : ℕ) : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False)
                      (gNew B_min) d n (y + 1)) +
                    ((y : ℝ≥0∞) * (ν * covCap * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) +
                      (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar *
                        termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1))) +
                    (((y + 1) + n : ℕ) : ℝ≥0∞) * failMass Fail +
                    (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
                    ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
                    (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) := by push_cast; ring
              _ ≤ _ := by
                    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
                      (add_le_add le_rfl le_rfl) h2) h3) le_rfl) ?_) le_rfl) h4) le_rfl) h5
                    calc _ ≤ (x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1) +
                          (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar *
                            termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1)) := add_le_add h1 le_rfl
                      _ = ((y + 1 : ℕ) : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar *
                            termO K.p data wbar s Ms L (fun _ => False) price d n (y + 1)) := by push_cast; ring
  · -- ========================================================================
    -- CASE 2: Non-digest (or cached) ordinary query! `P, Ms, d, livePV, allPV, lam` unchanged!
    -- ========================================================================
    set Ppv := livePV K.p data s L P with hPpv
    set n := signatureLimit - L.length with hn
    set armNow : Bool := decide (K.Armed s ∨ (¬signatureLimit < L.length ∧ NearAny Ppv d)) with harmNow
    set F_arm' : Set FIn := if armNow then
        (if h : ∃ f : FIn, qx = f.input K.p ∧ s.cache qx = none ∧ s.known f.inC = none then insert h.choose F_arm else F_arm)
      else F_arm with hF_arm'
    have hinv_r : ∀ r ∈ support (ordinaryStep model qx s.known s),
        BellmanInv K data x model r.2 F_arm' P Ms L d R (m + 2) (p + 1) y :=
      bellmanInv_ordinary K data x s_cap B_min model hcompat htrunc hMp hMi hsec hbp hB qx hnew armNow
    -- Apply IH to every `r ∈ support`
    have hIH_r : ∀ r ∈ support (ordinaryStep model qx s.known s),
        ∑' out, Pr{let z ← interp K.tg K.initial model (next r.1) (budget - 1) r.2}[z = out] *
            (cHit * finalBellman K data R out) ≤
          potBellman K data wbar Fail x Lmax s_cap B_min covCap r.2 F_arm' P Ms L d R (p + 1) y := fun r hr =>
      h r.1 (budget - 1) r.2 F_arm' P Ms d R (m + 2) (p + 1) (hinv_r r hr)
    -- Step 1: Bound `∑' r, Pr[r] * potBellman r.2 ...`
    refine le_trans (b := ∑' r, Pr{let z ← ordinaryStep model qx s.known s}[z = r] *
        potBellman K data wbar Fail x Lmax s_cap B_min covCap r.2 F_arm' P Ms L d R (p + 1) y)
      (tsum_le_tsum fun r => ?_) ?_
    · by_cases hr : r ∈ support (ordinaryStep model qx s.known s)
      · exact mul_le_mul_right (hIH_r r hr) _
      · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
    exact goodBellman_ordinary_cached K data wbar Fail x Lmax s_cap B_min covCap model hMp hMi hsec hbp hB hw hpy_lt
      hprice_props hgNew_props hExtra_props hlen hfail_sc hW_ge_min hnw hnew

theorem goodBellman_liftHash
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hparseD : ∀ q call, model.Plain (ForsPotential.pblk K.p data q call))
    (hkindD : ∀ q call, K.tg.kind (ForsPotential.pblk K.p data q call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : x + digestAttemptLimit ≤ Cmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1)
    (L : QueryLog SigningSpec) {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome)
    (h : ∀ a y, GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (next a) y) :
    ∀ n y, HashBound computation n → n ≤ y →
      GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L
        ((liftM computation : OracleComp CostSpec α) >>= next) y := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n y _ _
      simpa only [liftM_pure, pure_bind] using h value y
  | query_bind query rest ih =>
      intro n y hn hy
      rw [hashBound_query_bind] at hn
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [liftM_bind, bind_assoc]
      exact goodBellman_ordinary K data wbar Fail x Lmax s_cap B_min covCap model hcompat htrunc hMp hMi hsec
        hparseD hkindD hfair hQ hbp hcov L query _ y' fun v => ih v (n - 1) y' (hn.2 v) (by omega)

/-- Signing query step for `GoodBellman`! -/
theorem goodBellman_sign
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate)
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (hw : wbar ≤ 1) (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1)
    (msg : Message) (L : QueryLog SigningSpec) (hm : MsgLive L msg)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ r, GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model (L ++ [⟨msg, r⟩]) (next r) y) :
    GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (signCostSource K.p data msg >>= next) y := by
  intro budget s F_arm P Ms d R m p hB
  set sign := signCostSource K.p data msg with hsign
  set ℓ := (livePairs L P).length with hℓ
  set Ppv := livePV K.p data s L P with hPpv
  have hpy_lt : (p + y : ℝ) < spaceReal := by
    have : ((p + y : ℕ) : ℝ) ≤ x := by exact_mod_cast hB.hpy
    push_cast at this; linarith [hbp.hx1]
  have hparseD : ∀ q call, model.Plain (ForsPotential.pblk K.p data q call) := fun q call =>
    hparse _ (msgInput_digestInput K.p data.root q.1 q.2 call)
  have hkindD : ∀ q call, K.tg.kind (ForsPotential.pblk K.p data q call) = .none := fun q call =>
    hmsg _ (msgInput_digestInput K.p data.root q.1 q.2 call)
  have hBmin_nt : B_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hbp.Bmin_le_one
  have hsCap_nt : s_cap ≠ ⊤ := ne_top_of_le_ne_top hBmin_nt hbp.sCap_le_Bmin
  have hprice_props : MonoFin price := ⟨price_mono, fun e => ne_top_of_le_ne_top ENNReal.one_ne_top
    ((price_le_landing e).trans ForsPrice.landing_le_one)⟩
  have hgNew_props : MonoFin (gNew B_min) := gNew_monoFin hBmin_nt
  have hExtra_props : MonoFin (hExtraRate x Lmax s_cap B_min covCap) := hExtraRate_monoFin x Lmax covCap hsCap_nt hBmin_nt
  -- Short-circuit if `¬signatureLimit < L.length ∧ HasFailPV Fail Ppv` (since LHS ≤ 1 ≤ potBellman)!
  by_cases hfail_sc : ¬signatureLimit < L.length ∧ HasFailPV Fail Ppv
  · have hLHS1 : ∑' out, Pr{let z ← interp K.tg K.initial model (sign >>= next) budget s}[z = out] *
        (cHit * finalBellman K data R out) ≤ 1 := by
      calc _ ≤ ∑' out, Pr{let z ← interp K.tg K.initial model (sign >>= next) budget s}[z = out] * 1 :=
            tsum_le_tsum fun out => mul_le_mul_right (mul_le_one' cHit_le_one (finalBellman_le_one K data R out)) _
        _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
    refine hLHS1.trans ?_
    unfold potBellman
    rw [ite_eq_right hfail_sc.1, ← hPpv, ite_eq_left hfail_sc.2]
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))))
  -- Calmness of `signCostSource`: preserves `K.Armed`, `Prepared`, `debts`, `guesses`, `CoreLB`, `JointDebtBound`, and exact `coreWeightB` martingale!
  obtain ⟨hcalm_sup, hW_mart⟩ :=
    calmB_signCostSource K data model hparse hmsg hsearch msg (F_arm := F_arm) (m := m) (p := p) (x := x) (r := y)
      budget s hB.debtInv.prepared
  set W : State → ℝ≥0∞ := fun st => coreWeightB K st F_arm y with hW
  have hW_le1 : ∀ st, W st ≤ 1 := fun st => coreWeightB_le_one K st F_arm y
  have hW_compl : ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * (1 - W o1.2) = 1 - W s := by
    rw [tsum_one_sub (interp K.tg K.initial model sign budget s) (fun o1 => W o1.2) (fun o1 => hW_le1 o1.2), hW_mart]
  -- `BellmanInv` after `sign` for every `o1 ∈ support` with `o1.1.1 = some r`!
  have hB_out : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s), ∀ r, o1.1.1 = some r →
      BellmanInv K data x model o1.2 F_arm (newPairs K.p data msg s o1.2 ++ P) (addMsg Ms msg)
        (L ++ [⟨msg, r⟩]) (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) m p y := by
    intro o1 ho1 r hres
    obtain ⟨_, hprep', hdebts, hguesses, hlb, hjdb⟩ := hcalm_sup o1 ho1
    have hext := interp_extends K.tg K.initial model sign budget s o1 ho1
    have hki' : K.Inv o1.2 := inv_interp K model hMp hMi K.tg K.initial sign budget s hB.ctxInv o1 ho1
    have hgc' : GuessCached model o1.2 := fun g hg => by
      rw [hguesses] at hg
      obtain ⟨y0, a, v, hp0, hg0, hc0⟩ := hB.gc g hg
      exact ⟨y0, a, v, hp0, hg0, fun hnone => by
        obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 hc0
        rw [hext.1 y0 u0 hu0] at hnone; cases hnone⟩
    have hrinv' : ∀ c ∈ R ++ o1.1.2.1, o1.2.known c ≠ none := fun c hc => by
      rcases List.mem_append.1 hc with hR | hrev
      · obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 (hB.rinv c hR)
        rw [hext.2.1 c u0 hu0]; simp
      · exact interp_revealed_known K model sign budget s o1 ho1 c hrev
    obtain ⟨_, hP', hM', hD', hC', _⟩ := sign_paramsS_own K.tg K.initial model Fail x hparseD (hfail msg)
      budget y s P Ms d R hB.debtInv.prepared hB.pinv hB.minv hB.dinv L hm hB.cinv o1 ho1 r hres
    exact ⟨hB.debtInv.same K.tg K.initial hdebts hprep', hki', hgc', hrinv', hlb hB.coreLB, hjdb hB.jdb,
      hP', hM', hD', hC', liveCachedInv_sign K.tg K.initial model K.p data x hB.lcinv msg budget o1 ho1 r,
      fun f hf => by
        obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 (hB.farmCached f hf)
        rw [hext.1 _ u0 hu0]; simp,
      hB.hpy, hB.hmy⟩
  -- `lam` shrinks after signing `msg`
  have hlam_out : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s), ∀ r,
      lam Lmax (livePairs (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)).length y ≤ lam Lmax ℓ y := by
    intro o1 _ r
    refine lam_mono ?_ le_rfl
    unfold livePairs
    rw [List.filter_append]
    have hnew : (newPairs K.p data msg s o1.2).filter (fun q => decide (MsgLive (L ++ [⟨msg, r⟩]) q.1)) = [] := by
      refine List.filter_eq_nil_iff.2 fun q hq => ?_
      obtain ⟨hqm, _, _⟩ := (mem_newPairs K.p data msg s).1 hq
      simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
      exact fun _ => hqm
    rw [hnew, List.nil_append]
    refine List.Sublist.length_le (List.monotone_filter_right _ fun q hq => ?_)
    simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
    exact hq.1
  -- Pointwise IH application for every `o1 ∈ support`
  have hpoint : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s),
      ∑' out, Pr{let z ← interpThen K.tg K.initial model next budget o1}[z = out] *
          (cHit * finalBellman K data R out) ≤
        o1.1.1.elim (1 - W o1.2) (fun r =>
          potBellman K data wbar Fail x Lmax s_cap B_min covCap o1.2 F_arm
            (newPairs K.p data msg s o1.2 ++ P) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
            (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) p y) := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none K.tg K.initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        refine (finalBellman_le_split K data R F_arm y ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2)).trans ?_
        have hfv : finalValue K.p data K.tg K.initial R ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        have ha4 : finalA4Unarmed K data.root F_arm none (R ++ o1.1.2.1) o1.2 = 0 := rfl
        dsimp only; rw [hfv, mul_zero, mul_zero, add_zero, ha4, add_zero]; exact le_rfl
    | some r =>
        rw [interpThen_some K.tg K.initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalBellman K data R ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1,
              o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
            finalBellman K data (R ++ o1.1.2.1) o2 := fun o2 => by
          unfold finalBellman; simp only [List.append_assoc]
        simp only [heq]
        exact h r (budget - traceCost o1.1.2.2.1) o1.2 F_arm (newPairs K.p data msg s o1.2 ++ P) (addMsg Ms msg)
          (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) m p (hB_out o1 ho1 r hres)
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  -- Case A: `signatureLimit ≤ L.length` (post-sign `L ++ [⟨msg, r⟩]` has `signatureLimit < length`)
  by_cases hsig : signatureLimit ≤ L.length
  · set S0 : ℝ≥0∞ := if K.Armed s then SOnlyA p y [] 0 else SBellmanU s_cap B_min p y [] 0 with hS0
    have hS0_le1 : S0 ≤ 1 := by
      rw [hS0]; split_ifs
      · unfold SOnlyA
        split_ifs
        · simp
        · rw [one_mul]; exact bellmanA_le_one p y _ hpy_lt
      · exact SBellmanU_le_one s_cap B_min p y hpy_lt [] 0
    have hpt_A : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s),
        o1.1.1.elim (1 - W o1.2) (fun r =>
          potBellman K data wbar Fail x Lmax s_cap B_min covCap o1.2 F_arm
            (newPairs K.p data msg s o1.2 ++ P) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
            (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) p y) ≤
        (1 - W o1.2 * S0) + lam Lmax ℓ y := fun o1 ho1 => by
      cases hres : o1.1.1 with
      | none =>
          simp only [Option.elim]
          exact (tsub_le_tsub_left (mul_le_of_le_one_right' hS0_le1) 1).trans le_self_add
      | some r =>
          simp only [Option.elim]
          unfold potBellman
          rw [ite_eq_left (by simp; omega), (hcalm_sup o1 ho1).1]
          exact add_le_add le_rfl (hlam_out o1 ho1 r)
    have hsum_A : ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          ((1 - W o1.2 * S0) + lam Lmax ℓ y) = (1 - W s * S0) + lam Lmax ℓ y := by
      simp_rw [mul_add]; rw [tsum_add,
        tsum_one_sub (interp K.tg K.initial model sign budget s)
          (fun o1 : Run HashInput Coordinate (Option Signature) × State => W o1.2 * S0)
          (fun o1 => mul_le_one' (hW_le1 o1.2) hS0_le1),
        ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
      congr 1; congr 1
      have hpull : (∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * (W o1.2 * S0)) =
          (∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * W o1.2) * S0 := by
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
      rw [hpull, hW_mart]
    calc _ ≤ ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * ((1 - W o1.2 * S0) + lam Lmax ℓ y) := by
          refine tsum_le_tsum fun o1 => ?_
          by_cases ho1 : o1 ∈ support (interp K.tg K.initial model sign budget s)
          · exact mul_le_mul_right ((hpoint o1 ho1).trans (hpt_A o1 ho1)) _
          · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
      _ = (1 - W s * S0) + lam Lmax ℓ y := hsum_A
      _ ≤ potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y := by
          unfold potBellman
          refine add_le_add ?_ le_rfl
          by_cases hgt : signatureLimit < L.length
          · rw [ite_eq_left hgt]
          · have hnf : ¬HasFailPV Fail Ppv := fun hf => hfail_sc ⟨hgt, hf⟩
            rw [ite_eq_right hgt, ← hPpv, ite_eq_right hnf]
            refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
              (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))))
            refine tsub_le_tsub_left (mul_le_mul_right ?_ _) 1
            by_cases harm : K.Armed s
            · rw [ite_eq_left harm, hS0, ite_eq_left harm,
                one_sub_termP_FOnlyA K data wbar hw s Ms L Ppv d (signatureLimit - L.length) y p y hpy_lt]
              have hle : ∀ P' e, SOnlyA p y P' e ≤ SOnlyA p y [] 0 := fun P' e => by
                have hm := (FOnlyA_monoP p y).monoP (P₁ := []) (P₂ := P') (fun _ h => by cases h) 0
                have hd := (FOnlyA_monoP p y).monoD P' 0 e bot_le
                have hF := hm.trans hd
                have h1 : SOnlyA p y P' e = 1 - FOnlyA p y P' e :=
                  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top ((FOnlyA_monoP p y).le_one _ _))
                    (by rw [add_comm]; exact FOnlyA_add_SOnlyA p y P' e hpy_lt)
                have h0 : SOnlyA p y [] 0 = 1 - FOnlyA p y [] 0 :=
                  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top ((FOnlyA_monoP p y).le_one _ _))
                    (by rw [add_comm]; exact FOnlyA_add_SOnlyA p y [] 0 hpy_lt)
                rw [h1, h0]; exact tsub_le_tsub_left hF 1
              exact (termP_le_of_le s Ms L hle Ppv d _ y).trans (le_of_eq (termP_const hw s Ms L _ Ppv d _ y))
            · rw [ite_eq_right harm, hS0, ite_eq_right harm,
                one_sub_termP_FBellmanU K data wbar s_cap B_min hw s Ms L Ppv d (signatureLimit - L.length) y p y hpy_lt]
              have hle : ∀ P' e, SBellmanU s_cap B_min p y P' e ≤ SBellmanU s_cap B_min p y [] 0 := fun P' e => by
                have hm := (FBellmanU_monoP s_cap B_min p y).monoP (P₁ := []) (P₂ := P') (fun _ h => by cases h) 0
                have hd := (FBellmanU_monoP s_cap B_min p y).monoD P' 0 e bot_le
                have hF := hm.trans hd
                have h1 : SBellmanU s_cap B_min p y P' e = 1 - FBellmanU s_cap B_min p y P' e :=
                  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top ((FBellmanU_monoP s_cap B_min p y).le_one _ _))
                    (by rw [add_comm]; exact FBellmanU_add_SBellmanU s_cap B_min p y hpy_lt P' e)
                have h0 : SBellmanU s_cap B_min p y [] 0 = 1 - FBellmanU s_cap B_min p y [] 0 :=
                  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top ((FBellmanU_monoP s_cap B_min p y).le_one _ _))
                    (by rw [add_comm]; exact FBellmanU_add_SBellmanU s_cap B_min p y hpy_lt [] 0)
                rw [h1, h0]; exact tsub_le_tsub_left hF 1
              exact (termP_le_of_le s Ms L hle Ppv d _ y).trans (le_of_eq (termP_const hw s Ms L _ Ppv d _ y))
  -- Case B: `L.length < signatureLimit` and `¬HasFailPV Fail Ppv`!
  have hlen : L.length < signatureLimit := Nat.lt_of_not_le hsig
  have hnot_gt : ¬signatureLimit < L.length := by omega
  have hnf : ¬HasFailPV Fail Ppv := fun hf => hfail_sc ⟨hnot_gt, hf⟩
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  set F0 := if K.Armed s then FOnlyA p y else FBellmanU s_cap B_min p y with hF0
  have hF0_m : MonoP F0 := by
    rw [hF0]; split_ifs
    · exact FOnlyA_monoP p y
    · exact FBellmanU_monoP s_cap B_min p y
  have hsplit_W : ∀ (w' T : ℝ≥0∞), w' ≤ 1 → T ≤ 1 → 1 - w' * (1 - T) = (1 - w') + w' * T := fun w' T hw1 hT1 => by
    refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hw1 tsub_le_self)) ?_).symm
    calc (1 - w') + w' * T + w' * (1 - T) = (1 - w') + w' * (T + (1 - T)) := by ring
      _ = (1 - w') + w' := by rw [add_tsub_cancel_of_le hT1, mul_one]
      _ = 1 := tsub_add_cancel_of_le hw1
  -- Term-by-term expectation bounds over `signCostSource`:
  -- 1. Main `W * F0` term via `sign_expectP_W`:
  have hW_store : ∀ (st : State) (ρ : Randomness) (call : DigestCall) (u : HashOutput),
      W (st.store (GraphView.pblk K.p data msg ρ call) u) = W st := fun st ρ call u =>
    coreWeightB_store_digest_any K u F_arm y (msgInput_digestInput K.p data.root msg ρ call)
      (hmsg _ (msgInput_digestInput K.p data.root msg ρ call))
  have hW_fin : ∀ (ρ : Randomness) (b : ℕ) (st : State), Prepared K.initial st →
      ∑' out, Pr{let z ← interp K.tg K.initial model (finishCostSource K.p data msg ρ) b st}[z = out] * W out.2 ≤
        W st := fun ρ b st hprep =>
    (calmB_finishCostSource K data model hparse hmsg hsearch msg ρ (F_arm := F_arm) (m := m) (p := p) (x := x) (r := y)
      b st hprep).2.le
  have hF0_sign := sign_expectP_W K.tg K.initial model K.p data msg W Fail hw hparseD hkindD (hfail msg)
    hW_store hW_fin hF0_m s P Ms L d hB.debtInv.prepared hB.pinv hB.minv hm hnf n y budget
  -- 2. `FCov y` term via `sign_expectP_W` with `W := fun _ => 1`:
  have hFCov_sign := sign_expectP_W K.tg K.initial model K.p data msg (fun _ => 1) Fail hw hparseD hkindD (hfail msg)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _)
    (FCov_monoP y) s P Ms L d hB.debtInv.prepared hB.pinv hB.minv hm hnf n y budget
  simp only [one_mul] at hFCov_sign
  -- 3. `termO` helper for `hExtraRate`, `gNew`, `price`:
  have htermO_sign : ∀ (g : Multiset View → ℝ≥0∞), MonoFin g →
      ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (fun _ => False) g
            (discAfter K.p data msg s d o1) n y) ≤
        termO K.p data wbar s Ms L (fun _ => False) g d (n + 1) y := fun g hg => by
    have hpt_g : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s),
        o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (fun _ => False) g
          (discAfter K.p data msg s d o1) n y) ≤
        creations Finset.univ landing (fun J => upperO K.p data wbar msg s n d g (restMsgs msg L Ms)
          (fun _ => False) o1 J) y [] := fun o1 ho1 => by
      cases hres : o1.1.1 with
      | none => exact bot_le
      | some r =>
          simp only [Option.elim]
          exact post_term_leO K.tg K.initial model K.p data wbar Fail msg hw hg hparseD (hfail msg)
            budget s Ms L d hB.debtInv.prepared o1 ho1 r hres (fun _ => False) (fun _ _ _ h => h) n le_rfl
    calc _ ≤ ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          creations Finset.univ landing (fun J => upperO K.p data wbar msg s n d g (restMsgs msg L Ms)
            (fun _ => False) o1 J) y [] := by
          refine tsum_le_tsum fun o1 => ?_
          by_cases ho1 : o1 ∈ support (interp K.tg K.initial model sign budget s)
          · exact mul_le_mul_right (hpt_g o1 ho1) _
          · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
      _ ≤ creations Finset.univ landing (fun J => grpAll K.p data s (fun _ => False) (msg :: restMsgs msg L Ms)
            (virtualOnce Finset.univ wbar g (n + 1) J) d) y [] :=
          term_expectO K.tg K.initial model (fun ρ call => hparseD (msg, ρ) call)
            (fun ρ call => hkindD (msg, ρ) call) (pairInv_of_pinv hB.pinv msg) hg _ _ budget y
      _ = _ := by rw [← termO_eq_cons hm hB.minv]
  -- 4. `psiU` via `psiU_sign`:
  have hpsi_sign : ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
        (match o1.1.1 with
         | none => 0
         | some r => psiU K data wbar Fail o1.2 F_arm
             (allPV K data o1.2 (newPairs K.p data msg s o1.2 ++ P)) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
             (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y) ≤
      psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y := by
    have hcongr : ∀ o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          (match o1.1.1 with
           | none => (0 : ℝ≥0∞)
           | some r => psiU K data wbar Fail o1.2 F_arm
               (allPV K data o1.2 (newPairs K.p data msg s o1.2 ++ P)) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
               (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y) =
        Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          (match o1.1.1 with
           | none => 0
           | some r => psiU K data wbar Fail o1.2 F_arm
               (newPairsPV K.p data msg s o1.2 ++ allPV K data s P) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
               (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y) := fun o1 => by
      by_cases ho1 : o1 ∈ support (interp K.tg K.initial model sign budget s)
      · rw [allPV_sign K data hB.pinv (interp_extends K.tg K.initial model sign budget s o1 ho1)]
      · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
    simp_rw [hcongr]
    exact psiU_sign K data wbar Fail model hMp hMi hMo hparseD hmsg hfail hw hB.debtInv.prepared
      (by rw [allPV_map_fst]; exact hB.pinv) hB.minv msg hm
  -- Pointwise decomposition of `potBellman` for every `o1 ∈ support`:
  have hpt_B : ∀ o1 ∈ support (interp K.tg K.initial model sign budget s),
      o1.1.1.elim (1 - W o1.2) (fun r =>
        potBellman K data wbar Fail x Lmax s_cap B_min covCap o1.2 F_arm
          (newPairs K.p data msg s o1.2 ++ P) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
          (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) p y) ≤
      (1 - W o1.2) +
      W o1.2 * o1.1.1.elim 0 (fun r =>
        if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
        else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) F0
          (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
          (discAfter K.p data msg s d o1) n y) +
      (match o1.1.1 with
       | none => 0
       | some r => psiU K data wbar Fail o1.2 F_arm
           (allPV K data o1.2 (newPairs K.p data msg s o1.2 ++ P)) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
           (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y) +
      (y : ℝ≥0∞) * (ν * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
        (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) (discAfter K.p data msg s d o1) n y)) +
      (y : ℝ≥0∞) * (ν * covCap * o1.1.1.elim 0 (fun r =>
        if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
        else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (FCov y)
          (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
          (discAfter K.p data msg s d o1) n y)) +
      (y : ℝ≥0∞) * (landing * wbar * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
        (fun _ => False) (gNew B_min) (discAfter K.p data msg s d o1) n y)) +
      (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg)
        (L ++ [⟨msg, r⟩]) (fun _ => False) price (discAfter K.p data msg s d o1) n y)) +
      (((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
       (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
       ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
       (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
       lam Lmax ℓ y) := fun o1 ho1 => by
    cases hres : o1.1.1 with
    | none =>
        simp only [Option.elim, mul_zero, add_zero]
        exact le_self_add
    | some r =>
        simp only [Option.elim]
        unfold potBellman
        have hLn : ¬signatureLimit < (L ++ [(⟨msg, r⟩ : (_ : Message) × Option Signature)]).length := by simp; omega
        have hsub : signatureLimit - (L ++ [(⟨msg, r⟩ : (_ : Message) × Option Signature)]).length = n := by simp [hn]
        rw [ite_eq_right hLn, hsub]
        have h1 : (if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then (1 : ℝ≥0∞)
            else 1 - W o1.2 * (1 - termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
              (if K.Armed o1.2 then FOnlyA p y else FBellmanU s_cap B_min p y)
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y)) =
          (1 - W o1.2) + W o1.2 * (if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
            else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) F0
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y) := by
          rw [(hcalm_sup o1 ho1).1]
          by_cases hfl' : HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
          · rw [ite_eq_left hfl', ite_eq_left hfl', mul_one, tsub_add_cancel_of_le (hW_le1 o1.2)]
          · rw [ite_eq_right hfl', ite_eq_right hfl']
            exact hsplit_W _ _ (hW_le1 o1.2) (termP_le_one hw _ _ _ (fun _ _ => hF0_m.le_one _ _) _ _ _ _)
        have h2 : termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (FCov y)
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y ≤
            if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
            else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (FCov y)
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y := by
          split_ifs
          · exact termP_le_one hw _ _ _ (fun _ _ => (FCov_monoP y).le_one _ _) _ _ _ _
          · exact le_rfl
        have h3 := hlam_out o1 ho1 r
        dsimp only [W] at h1
        rw [h1]
        have hrew : ∀ a b c d1 e f g h1' h2' h3' h4' l : ℝ≥0∞,
            ((a + b + c + d1 + e + f + g + h1' + h2' + h3' + h4') + l) =
            a + b + c + d1 + e + f + g + (h1' + h2' + h3' + h4' + l) := fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
        rw [hrew]
        gcongr
  -- Sum over `o1` and assemble all 11 terms!
  set Tail : ℝ≥0∞ := ((y + n : ℕ) : ℝ≥0∞) * failMass Fail +
    (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
    ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail +
    (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
    lam Lmax ℓ y with hTail
  have hyx : (y : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by exact_mod_cast (by have := hB.hpy; omega : y ≤ x)
  calc _ ≤ ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
        ((1 - W o1.2) +
         W o1.2 * o1.1.1.elim 0 (fun r =>
           if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
           else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) F0
             (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
             (discAfter K.p data msg s d o1) n y) +
         (match o1.1.1 with
          | none => 0
          | some r => psiU K data wbar Fail o1.2 F_arm
              (allPV K data o1.2 (newPairs K.p data msg s o1.2 ++ P)) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
              (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y) +
         (y : ℝ≥0∞) * (ν * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
           (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) (discAfter K.p data msg s d o1) n y)) +
         (y : ℝ≥0∞) * (ν * covCap * o1.1.1.elim 0 (fun r =>
           if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
           else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (FCov y)
             (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
             (discAfter K.p data msg s d o1) n y)) +
         (y : ℝ≥0∞) * (landing * wbar * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
           (fun _ => False) (gNew B_min) (discAfter K.p data msg s d o1) n y)) +
         (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg)
           (L ++ [⟨msg, r⟩]) (fun _ => False) price (discAfter K.p data msg s d o1) n y)) +
         Tail) := by
          refine tsum_le_tsum fun o1 => ?_
          by_cases ho1 : o1 ∈ support (interp K.tg K.initial model sign budget s)
          · exact mul_le_mul_right ((hpoint o1 ho1).trans (hpt_B o1 ho1)) _
          · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
    _ = (∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * (1 - W o1.2)) +
        (∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          (W o1.2 * o1.1.1.elim 0 (fun r =>
            if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
            else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) F0
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y))) +
        (∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          (match o1.1.1 with
           | none => 0
           | some r => psiU K data wbar Fail o1.2 F_arm
               (allPV K data o1.2 (newPairs K.p data msg s o1.2 ++ P)) (addMsg Ms msg) (L ++ [⟨msg, r⟩])
               (discAfter K.p data msg s d o1) (R ++ o1.1.2.1) y)) +
        (y : ℝ≥0∞) * (ν * ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
            (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) (discAfter K.p data msg s d o1) n y)) +
        (y : ℝ≥0∞) * (ν * covCap * ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          o1.1.1.elim 0 (fun r =>
            if HasFailPV Fail (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P)) then 1
            else termP K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩]) (FCov y)
              (livePV K.p data o1.2 (L ++ [⟨msg, r⟩]) (newPairs K.p data msg s o1.2 ++ P))
              (discAfter K.p data msg s d o1) n y)) +
        (y : ℝ≥0∞) * (landing * wbar * ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
            (fun _ => False) (gNew B_min) (discAfter K.p data msg s d o1) n y)) +
        (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] *
          o1.1.1.elim 0 (fun r => termO K.p data wbar o1.2 (addMsg Ms msg) (L ++ [⟨msg, r⟩])
            (fun _ => False) price (discAfter K.p data msg s d o1) n y)) +
        Tail := by
          have hpull : ∀ (c : ℝ≥0∞) (f : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞),
              ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * (c * f o1) =
              c * ∑' o1, Pr{let z ← interp K.tg K.initial model sign budget s}[z = o1] * f o1 := fun c f => by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
          simp_rw [mul_add, tsum_add]
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
          simp_rw [hpull]
    _ ≤ (1 - W s) +
        W s * (termP K.p data wbar s Ms L F0 Ppv d (n + 1) y + failMass Fail) +
        psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y +
        (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d (n + 1) y) +
        (y : ℝ≥0∞) * (ν * covCap * (termP K.p data wbar s Ms L (FCov y) Ppv d (n + 1) y + failMass Fail)) +
        (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d (n + 1) y) +
        (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d (n + 1) y) +
        Tail := by
          rw [hW_compl]
          have hE := htermO_sign (hExtraRate x Lmax s_cap B_min covCap) hExtra_props
          have hG := htermO_sign (gNew B_min) hgNew_props
          have hP := htermO_sign price hprice_props
          gcongr
    _ ≤ potBellman K data wbar Fail x Lmax s_cap B_min covCap s F_arm P Ms L d R p y := by
          unfold potBellman
          rw [ite_eq_right hnot_gt, ← hPpv, ite_eq_right hnf, hn1, hTail]
          have hT1 := termP_le_one (parameter := K.p) (data := data) (F := F0) hw s Ms L
            (fun _ _ => hF0_m.le_one _ _) Ppv d (n + 1) y
          have hW_fail : W s * failMass Fail ≤ failMass Fail := mul_le_of_le_one_left' (hW_le1 s)
          have hyn_fail : (y : ℝ≥0∞) * (ν * covCap * failMass Fail) ≤ ((x : ℝ≥0∞) * ν) * failMass Fail := by
            calc (y : ℝ≥0∞) * (ν * covCap * failMass Fail) = covCap * ((y : ℝ≥0∞) * ν * failMass Fail) := by ring
              _ ≤ 1 * ((x : ℝ≥0∞) * ν * failMass Fail) := mul_le_mul' hcov (mul_le_mul_left (mul_le_mul_left hyx _) _)
              _ = _ := by ring
          calc _ = ((1 - W s) + W s * termP K.p data wbar s Ms L F0 Ppv d (n + 1) y) +
                psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y +
                (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d (n + 1) y) +
                (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov y) Ppv d (n + 1) y) +
                (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d (n + 1) y) +
                (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d (n + 1) y) +
                (W s * failMass Fail + ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) +
                (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
                ((y : ℝ≥0∞) * (ν * covCap * failMass Fail) + ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail) +
                (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
                lam Lmax ℓ y := by ring
            _ ≤ (1 - W s * (1 - termP K.p data wbar s Ms L F0 Ppv d (n + 1) y)) +
                psiU K data wbar Fail s F_arm (allPV K data s P) Ms L d R y +
                (y : ℝ≥0∞) * (ν * termO K.p data wbar s Ms L (fun _ => False) (hExtraRate x Lmax s_cap B_min covCap) d (n + 1) y) +
                (y : ℝ≥0∞) * (ν * covCap * termP K.p data wbar s Ms L (FCov y) Ppv d (n + 1) y) +
                (y : ℝ≥0∞) * (landing * wbar * termO K.p data wbar s Ms L (fun _ => False) (gNew B_min) d (n + 1) y) +
                (y : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * termO K.p data wbar s Ms L (fun _ => False) price d (n + 1) y) +
                (failMass Fail + ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) +
                (y : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
                (((x : ℝ≥0∞) * ν) * failMass Fail + ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail) +
                (y : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
                lam Lmax ℓ y := by
                  rw [← hsplit_W _ _ (hW_le1 s) hT1]
                  gcongr
            _ = _ := by
                  have h1 : (failMass Fail + ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) =
                      ((y + (n + 1) : ℕ) : ℝ≥0∞) * failMass Fail := by push_cast; ring
                  have h2 : (((x : ℝ≥0∞) * ν) * failMass Fail + ((x : ℝ≥0∞) * ν) * (n : ℝ≥0∞) * failMass Fail) =
                      ((x : ℝ≥0∞) * ν) * ((n + 1 : ℕ) : ℝ≥0∞) * failMass Fail := by push_cast; ring
                  rw [h1, h2]

theorem goodBellman_finish
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hparseD : ∀ q call, model.Plain (ForsPotential.pblk K.p data q call))
    (hkindD : ∀ q call, K.tg.kind (ForsPotential.pblk K.p data q call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : x + digestAttemptLimit ≤ Cmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1)
    (L : QueryLog SigningSpec) (forgery : SignedMessage) (vh y : ℕ)
    (hverify : HashBound (Concrete.verify (⟨data.root, K.p⟩ : PublicKey) forgery.message forgery.signature) vh)
    (hy : vh ≤ y) :
    GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (finishGame K.p data L forgery) y := by
  unfold finishGame
  exact goodBellman_liftHash K data wbar Fail x Lmax s_cap B_min covCap model hcompat htrunc hMp hMi hsec
    hparseD hkindD hfair hQ hbp hcov L _ _
    (fun v y' => goodBellman_pure K data wbar Fail x Lmax s_cap B_min covCap model hfair.le_one hbp L forgery v y')
    vh y hverify hy

theorem goodBellman_advProg
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : x + digestAttemptLimit ≤ Cmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1) (vh : ℕ)
    (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, K.p⟩ : PublicKey)
      forgery.message forgery.signature) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      NoRepeat M (L.map Sigma.fst) → OwnBound M a → a + vh ≤ y →
        GoodBellman K data wbar Fail x Lmax s_cap B_min covCap model L (advProg K.p data M L) y := by
  have hparseD : ∀ q call, model.Plain (ForsPotential.pblk K.p data q call) := fun q call =>
    hparse _ (msgInput_digestInput K.p data.root q.1 q.2 call)
  have hkindD : ∀ q call, K.tg.kind (ForsPotential.pblk K.p data q call) = .none := fun q call =>
    hmsg _ (msgInput_digestInput K.p data.root q.1 q.2 call)
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ _ hy
      rw [advProg_pure]
      exact goodBellman_finish K data wbar Fail x Lmax s_cap B_min covCap model hcompat htrunc hMp hMi hsec
        hparseD hkindD hfair hQ hbp hcov L forgery vh y (hverify forgery) (by omega)
  | query_bind input next ih =>
      intro L a y hnr hown hy
      rcases input with (draw | bytes) | message
      · rw [advProg_draw]
        exact goodBellman_draw K data wbar Fail x Lmax s_cap B_min covCap model L draw _ y
          fun v => ih v L a y (hnr v) ((ownBound_draw draw next a).1 hown v) hy
      · rw [advProg_hash]
        obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        exact goodBellman_ordinary K data wbar Fail x Lmax s_cap B_min covCap model hcompat htrunc hMp hMi hsec
          hparseD hkindD hfair hQ hbp hcov L bytes _ y' fun v => ih v L (a - 1) y' (hnr v) (hrest v) (by omega)
      · rw [advProg_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := fun entry he heq => hnot (heq ▸ List.mem_map_of_mem he)
        refine goodBellman_sign K data wbar Fail x Lmax s_cap B_min covCap model hMp hMi hMo hparse hmsg hfail hsearch
          hfair.le_one hbp hcov message L hm _ y fun r => ih r _ a y ?_ ((ownBound_sign message next a).1 hown r) hy
        rw [List.map_append]; exact hrest r

end GoodBellman

/-! ### Section 5: Start-state evaluation, `rest_boundBellman`, `sample_boundBellman`, and `small_seedFree_boundBellman` -/

section ChainBellman

theorem not_armed_start (K : Ctx) (known : Knowledge Coordinate) :
    ¬K.Armed (DebtState.start K.initial known) := by
  rintro ⟨l, _, _, ⟨i, ⟨v, y, u, _, hfr, _⟩⟩ | ⟨i, msg, ctr, u, _, hfr, _⟩⟩
  · exact fr_start K known _ u hfr
  · exact fr_start K known _ u hfr

theorem rest_boundBellman (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hcompat : Compatible K.tg model)
    (htrunc : UniformTruncation (R := HashOutput) K.tg)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate)
    (hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none)
    (hparse : ∀ q, IsMsgInput q → model.Plain q)
    (hmsg : ∀ q, IsMsgInput q → K.tg.kind q = .none)
    (hclean : ∀ q, IsMsgInput q → K.initial q = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay))
    (x Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞)
    (hfair : FairS wbar (x + digestAttemptLimit) Lmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M [])
    (a : ℕ) (hown : OwnBound M a) (ha : a + verifierHashCalls ≤ x) (Q : ℕ)
    (known : Knowledge Coordinate) (hKinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let z ← (interp K.tg K.initial model (advProg K.p data M []) Q
          (DebtState.start K.initial known))}[z = out] * (cHit * finalBellman K data [] out) ≤
      startVal wbar (bellmanUFn s_cap B_min x) x +
      (x : ℝ≥0∞) * (ν * startVal wbar (hExtraRate x Lmax s_cap B_min covCap) x) +
      (x : ℝ≥0∞) * (ν * covCap * startVal wbar (covFn x) x) +
      (x : ℝ≥0∞) * (landing * wbar * startVal wbar (gNew B_min) x) +
      (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * startVal wbar price x) +
      ((x + signatureLimit : ℕ) : ℝ≥0∞) * failMass Fail +
      (x : ℝ≥0∞) * (ν * failCoefU x * failMass Fail) +
      ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) * failMass Fail +
      (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
      lam Lmax 0 x := by
  set start := DebtState.start K.initial known (D := HashInput) (R := HashOutput) (ι := Coordinate) with hstart
  have hcleanD : ∀ q call, K.initial (ForsPotential.pblk K.p data q call) = none := fun q call =>
    hclean _ (msgInput_digestInput K.p data.root q.1 q.2 call)
  have hna0 : ¬K.Armed start := not_armed_start K known
  have hcwB0 : coreWeightB K start ∅ x = 1 := coreWeightB_start K known x
  have hB0 : BellmanInv K data x model start ∅ [] [] [] 0 [] 0 0 x :=
    { debtInv := HiddenDebt.inv_start K.tg K.initial known
      ctxInv := hKinv
      gc := fun _ h => by cases h
      rinv := fun _ h => by cases h
      coreLB := fun _ => by rw [coreWeight_start K known, pow_zero]
      jdb := jointDebtBound_start K known
      pinv := start_pinv K.p data K.initial hcleanD known
      minv := start_minv K.p data K.initial hcleanD known
      dinv := fun _ _ _ h => by cases h
      cinv := countInvOwn_start K.initial hcleanD known x
      lcinv := by unfold LiveCachedInv live; simp
      farmCached := fun _ h => by cases h
      hpy := by omega
      hmy := by omega }
  have hgood := goodBellman_advProg K data wbar Fail x Lmax s_cap B_min covCap model hcompat htrunc hMp hMi hMo
    hsec hparse hmsg hfail hsearch hfair le_rfl hbp hcov verifierHashCalls
    (fun forgery => verify_hashBound _ _ _) M [] a x hnr hown ha Q start ∅ [] [] 0 [] 0 0 hB0
  refine hgood.trans (le_of_eq ?_)
  unfold potBellman
  have hlt : ¬signatureLimit < ([] : QueryLog SigningSpec).length := by simp
  have hnf : ¬HasFailPV Fail (livePV K.p data start [] []) := by
    rintro ⟨pv, hpv, _⟩; simp [livePV] at hpv
  have hpsi0 : psiU K data wbar Fail start ∅ (allPV K data start []) [] [] 0 [] x = 0 := by
    unfold psiU wsumU Ctx.wsum
    rw [ite_eq_right hlt]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hnrec : ¬Ctx.Recd start f := fun h => by cases h
    rw [ite_eq_right hnrec]
  have hF0 : FBellmanU s_cap B_min 0 x [] = bellmanUFn s_cap B_min x := funext fun e => by
    unfold FBellmanU SBellmanU SOnlyA SDelta bellmanUFn CoverAny NearAny; simp
  have hFC0 : FCov x [] = covFn x := funext fun e => by
    unfold FCov SCov covFn CoverAny; simp
  have hlp : livePV K.p data start [] [] = [] := rfl
  have hlp_len : (livePairs ([] : QueryLog SigningSpec) []).length = 0 := rfl
  rw [ite_eq_right hlt, ite_eq_right hnf, ite_eq_right hna0, hcwB0, one_mul, hpsi0, add_zero, hlp, hlp_len]
  simp only [List.length_nil, Nat.sub_zero]
  rw [termP_start, hF0, termP_start, hFC0]
  have hT1 : startVal wbar (bellmanUFn s_cap B_min x) x ≤ 1 := by
    have h0 := termP_le_one (parameter := K.p) (data := data) (F := FBellmanU s_cap B_min 0 x) hfair.le_one
      start [] [] (fun _ _ => tsub_le_self) [] 0 signatureLimit x
    rw [termP_start, hF0] at h0; exact h0
  have h11 : 1 - (1 - startVal wbar (bellmanUFn s_cap B_min x) x) = startVal wbar (bellmanUFn s_cap B_min x) x :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hT1
  rw [show creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (bellmanUFn s_cap B_min x)
      signatureLimit I 0) x [] = startVal wbar (bellmanUFn s_cap B_min x) x from rfl, h11]; rfl

/-! ### Full `sample_boundBellman` and `small_seedFree_boundBellman` -/

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

section SampleBellman

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
/-- Exact sample-level unified Bellman bound at the adversary's own query count `x`! -/
theorem sample_boundBellman (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate) (hk : known ∈ support (exposeR (aboveList prepared.1) (knownOf fixed)))
    (wbar : ℝ≥0∞) (Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞)
    (hfair : FairS wbar (x + digestAttemptLimit) Lmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1) :
    cHit * Pr{let r ← (HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining)))) known prepared.2)}[(HiddenReveal.StopOr RichWin) r] ≤
      (startVal wbar (bellmanUFn s_cap B_min x) x +
       (x : ℝ≥0∞) * (ν * startVal wbar (hExtraRate x Lmax s_cap B_min covCap) x) +
       (x : ℝ≥0∞) * (ν * covCap * startVal wbar (covFn x) x) +
       (x : ℝ≥0∞) * (landing * wbar * startVal wbar (gNew B_min) x) +
       (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * startVal wbar price x) +
       (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
       lam Lmax 0 x + (x : ℝ≥0∞) * ν * ν) +
      (((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
        ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)) * failMass (failSet prepared.1) := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining with hdata
  set model := sampleModel keyOutput highs remaining with hmodel
  set tgA := targetingA keyOutput fixed highs remaining prepared.1 with htgA
  set start : State := DebtState.start prepared.2 known with hstart
  set run := interp tgA prepared.2 model (costGameX param data (internalize adversary)) Q start with hrun
  set K := ctxA keyOutput fixed highs remaining prepared known 0 with hK
  set Fset := failSet prepared.1 with hFset
  set M := (internalize adversary).main ⟨data.root, param⟩ with hM
  have hMp : model.parse = HiddenGraph.parse K.p (candidateActive) :=
    sampleModel_parse keyOutput highs (remaining := remaining)
  have hMi : model.incoming = Address.inputCoordinate :=
    sampleModel_incoming keyOutput highs (remaining := remaining)
  have hMo : model.outgoing = Address.outputCoordinate :=
    sampleModel_outgoing keyOutput highs (remaining := remaining)
  have hsec : ∀ y, SecondOrderInput K.p K.R y → K.tg.kind y = .none :=
    ctxA_sec keyOutput fixed highs remaining prepared known 0
  have hmsg : ∀ y, IsMsgInput y → K.tg.kind y = .none := fun y h =>
    targetingA_msgF keyOutput fixed highs remaining prepared.1 y h
  have hparse : ∀ q, IsMsgInput q → model.Plain q := fun q hq =>
    plain_msg keyOutput highs q hq
  have hcompat : Compatible K.tg model :=
    { row := fun bytes query hq => by
        show (if SecondOrderInput (truncateHash keyOutput) prepared.1 bytes then .none
          else sampleKind keyOutput fixed highs remaining prepared.1 bytes) ≠ _
        split_ifs
        · intro h; cases h
        · exact (sampleTargeting_compatible keyOutput fixed highs remaining prepared.1).row bytes query hq
      digestKind := hmsg
      digestPlain := hparse }
  have htrunc : UniformTruncation (R := HashOutput) K.tg := uniformTruncation_of_trunc K.tg rfl
  have hclean : ∀ q, IsMsgInput q → K.initial q = none := fun q hq =>
    prepared_clean keyOutput fixed highs remaining prepared hprepared q hq
  have hfail : ∀ m ρ' digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ' digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fset :=
    fun m ρ' digest budget s1 hprep out hout hnone => finishRest_fail keyOutput fixed highs remaining
      prepared hprepared tgA m ρ' digest budget s1 hprep out hout hnone
  have hsearch : ∀ index lay, Keeps K.tg K.initial model (layerCostSearch K.p data index lay) := fun index lay =>
    layerCostSearch_keeps keyOutput fixed highs remaining prepared hprepared tgA index lay
  -- Pointwise domination via `small_pointwiseF` + pair guess bound!
  refine le_trans (mul_le_mul_right (stopped_le_interp_above hb adversary Q hQ keyOutput fixed highs
    remaining prepared hprepared tgA known hk) cHit) ?_
  change cHit * Pr{let r ← run >>= fun result => (fun table => (table, result)) <$> completion result.2.known}[_] ≤ _
  rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  have hpt : ∀ out, cHit * (Pr{let r ← run}[r = out] *
        Pr{let r ← (fun table => (table, out)) <$> completion out.2.known}[CorrectGuess r.1 r.2.2 ∨
          PairHit model r.1 r.2.2 ∨
          badAValid keyOutput fixed highs remaining prepared.1 r.1
            (((r.2.1.1, r.2.1.2.1), r.2.1.2.2.1), r.2.2.cache)]) ≤
      Pr{let r ← run}[r = out] * (cHit * finalBellman K data [] out) +
      Pr{let r ← run}[r = out] * Pr{let T ← completion out.2.known}[PairHit model T out.2] := fun out => by
    by_cases hout : out ∈ support run
    · rw [← mul_assoc, mul_comm cHit, mul_assoc, ← mul_add]
      refine mul_le_mul_right ?_ _
      rw [prEvent_map]
      have hthree : Pr{let T ← completion out.2.known}[CorrectGuess T out.2 ∨ PairHit model T out.2 ∨
            badAValid keyOutput fixed highs remaining prepared.1 T
              (((out.1.1, out.1.2.1), out.1.2.2.1), out.2.cache)] ≤
          Pr{let T ← completion out.2.known}[CorrectGuess T out.2 ∨
            badAValid keyOutput fixed highs remaining prepared.1 T
              (((out.1.1, out.1.2.1), out.1.2.2.1), out.2.cache)] +
          Pr{let T ← completion out.2.known}[PairHit model T out.2] :=
        (prEvent_mono_of_support _ _ _ fun T _ h => by
          rcases h with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)).trans (prEvent_or_le _ _ _)
      refine (mul_le_mul_right hthree cHit).trans ?_
      rw [mul_add]
      refine add_le_add (mul_le_mul_right ?_ cHit) (mul_le_of_le_one_left' cHit_le_one)
      unfold finalBellman
      refine prEvent_mono_of_support _ _ _ fun T hT h => ?_
      have hTe : tableExtending out.2.known T = T := by
        unfold completion at hT; rw [support_map] at hT
        obtain ⟨t, _, rfl⟩ := hT; funext c; simp only [tableExtending]; cases out.2.known c <;> rfl
      rcases small_pointwiseF keyOutput fixed highs remaining prepared hprepared known hk 0 adversary Q
          out hout T hTe h with h1 | h2 | h3
      · unfold payoffA Ctx.payoff at h1
        split_ifs at h1 with hp
        · rcases hp with hhit | hw | hfc
          · exact Or.inl hhit
          · exact Or.inr (Or.inl hw)
          · exact Or.inr (Or.inr (Or.inl hfc))
        · exact absurd h1 zero_ne_one
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h2))))
      · unfold finalValue at h3
        cases hres : out.1.1 with
        | none => rw [hres] at h3; simp at h3
        | some outcome =>
            rw [hres] at h3; simp only [Option.elim] at h3
            split_ifs at h3 with hfc
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨outcome, rfl,
                show ForsCover (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining).root
                  outcome ([] ++ out.1.2.1) out.2.cache from hfc.1⟩)))
            · exact absurd h3 zero_ne_one
    · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, mul_zero, zero_mul, zero_mul, add_zero]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add]
  have hpairHit : ∑' out, Pr{let r ← run}[r = out] *
      Pr{let T ← completion out.2.known}[PairHit model T out.2] ≤ (x : ℝ≥0∞) * ν * ν :=
    pairGuess_costGame tgA prepared.2 model param data param candidateActive (pairLabel remaining)
      (sampleModel_parse keyOutput highs (remaining := remaining)) hMi hMo
      (sampleModel_pair keyOutput highs remaining) (fun y hy => (plain_msg keyOutput highs y hy).2)
      (fun index lay budget s hs out hout =>
        layerSearch_state keyOutput fixed highs remaining prepared hprepared tgA index lay budget s hs out hout)
      verifierHashCalls (fun forgery => verify_hashBound _ _ _) (internalize adversary) a x
      (internalize_ownBound adversary a hown _) hx known
      (forsPaired_start_above prepared.2 fixed prepared.1 known hk)
      (prepared_not_pair keyOutput fixed highs remaining prepared hprepared) Q
  have hmainB : ∑' out, Pr{let r ← run}[r = out] * (cHit * finalBellman K data [] out) ≤
      (startVal wbar (bellmanUFn s_cap B_min x) x +
       (x : ℝ≥0∞) * (ν * startVal wbar (hExtraRate x Lmax s_cap B_min covCap) x) +
       (x : ℝ≥0∞) * (ν * covCap * startVal wbar (covFn x) x) +
       (x : ℝ≥0∞) * (landing * wbar * startVal wbar (gNew B_min) x) +
       (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * startVal wbar price x) +
       (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
       lam Lmax 0 x) +
      (((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
        ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)) * failMass (failSet prepared.1) := by
    by_cases hKQ : keygenCost ≤ Q
    · have hrunK : run = (fun out => ((out.1.1, out.1.2.1, Sum.inr keygenCost :: out.1.2.2.1,
          out.1.2.2.2), out.2)) <$> interp K.tg K.initial model (advProg K.p data M []) (Q - keygenCost) start := by
        rw [hrun]; unfold costGameX
        rw [interp_tick_bind tgA prepared.2 model _ _ Q start hKQ, costRestX_eq]; rfl
      rw [hrunK, OracleComp.tsum_prEvent_map_mul]
      have heq_f : ∀ out : Run HashInput Coordinate HiddenBridge.Outcome × State,
          finalBellman K data [] ((out.1.1, out.1.2.1, Sum.inr keygenCost :: out.1.2.2.1, out.1.2.2.2), out.2) =
          finalBellman K data [] out := fun _ => rfl
      simp_rw [heq_f]
      refine (rest_boundBellman K data wbar Fset model hcompat htrunc hMp hMi hMo hsec hparse hmsg hclean hfail
        hsearch x Lmax s_cap B_min covCap hfair hbp hcov M (noRepeat_internalize_adversary adversary hnr _) a
        (internalize_ownBound adversary a hown _) hx (Q - keygenCost) known
        (inv_start keyOutput fixed highs remaining prepared known 0 hk)).trans (le_of_eq ?_)
      ring
    · have hrunA : run = pure ((none, [], [], []), start) := by
        rw [hrun]; unfold costGameX
        exact interp_tick_bind_abort tgA prepared.2 model _ _ Q start hKQ
      rw [hrunA, OracleComp.tsum_prEvent_pure_mul]
      have hfb0 : finalBellman K data [] ((none, [], [], []), start) = 0 := by
        have hsp := finalBellman_le_split K data [] ∅ x ((none, [], [], []), start)
        have hfv : finalValue K.p data K.tg K.initial [] ((none, [], [], []), start) = 0 := rfl
        have ha4 : finalA4Unarmed K data.root ∅ none ([] ++ []) start = 0 := rfl
        dsimp only at hsp
        rw [hfv, mul_zero, mul_zero, add_zero, ha4, add_zero] at hsp
        change cHit * finalBellman K data [] ((none, [], [], []), start) ≤
          1 - coreWeightB K (DebtState.start K.initial known) ∅ x at hsp
        rw [coreWeightB_start K known x, tsub_self] at hsp
        have h0 : cHit * finalBellman K data [] ((none, [], [], []), start) = 0 := le_antisymm hsp bot_le
        have hc0 : cHit ≠ 0 := by
          unfold cHit
          have hlt : (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞) < 1 := by
            rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast Fintype.card_pos.ne'))
              (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
            have hcard : Fintype.card Randomness = 2 ^ digestBits := by
              simp [Randomness, Digest, digestBits]
            rw [hcard]
            exact_mod_cast digestAttemptLimit_lt
          exact (tsub_pos_iff_lt.2 hlt).ne'
        exact (mul_eq_zero.1 h0).resolve_left hc0
      rw [hfb0, mul_zero]; exact bot_le
  exact (add_le_add hmainB hpairHit).trans (le_of_eq (by ring))

set_option maxRecDepth 100000 in
/-- Full seed-free unified Bellman bound at the adversary's own query count `x`! -/
theorem small_seedFree_boundBellman (hb : 0 < keptHeight topLayer) (adversary : Adversary)
    (hnr : adversary.NoRepeat) (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ)
    (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (wbar : ℝ≥0∞) (Lmax : ℕ) (s_cap B_min covCap : ℝ≥0∞)
    (hfair : FairS wbar (x + digestAttemptLimit) Lmax)
    (hbp : BellmanParams x s_cap B_min) (hcov : covCap ≤ 1) :
    cHit * Pr{let r ← seedFreeExperiment (internalize adversary) Q}[Win r] ≤
      (startVal wbar (bellmanUFn s_cap B_min x) x +
       (x : ℝ≥0∞) * (ν * startVal wbar (hExtraRate x Lmax s_cap B_min covCap) x) +
       (x : ℝ≥0∞) * (ν * covCap * startVal wbar (covFn x) x) +
       (x : ℝ≥0∞) * (landing * wbar * startVal wbar (gNew B_min) x) +
       (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * startVal wbar price x) +
       (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
       lam Lmax 0 x + (x : ℝ≥0∞) * ν * ν) +
      (((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
        ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)) * expectedFail := by
  refine le_trans (mul_le_mul_right (seedFree_le_stopped adversary Q aboveList) cHit) ?_
  set A := startVal wbar (bellmanUFn s_cap B_min x) x +
    (x : ℝ≥0∞) * (ν * startVal wbar (hExtraRate x Lmax s_cap B_min covCap) x) +
    (x : ℝ≥0∞) * (ν * covCap * startVal wbar (covFn x) x) +
    (x : ℝ≥0∞) * (landing * wbar * startVal wbar (gNew B_min) x) +
    (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * wbar * startVal wbar price x) +
    (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
    lam Lmax 0 x + (x : ℝ≥0∞) * ν * ν with hA
  set C := ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
    ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) with hC
  simp only [OracleComp.prEvent_bind_eq_tsum]
  have hpull : ∀ {β : Type} (p : β → ℝ≥0∞) (f : β → ℝ≥0∞),
      cHit * (∑' b, p b * f b) = ∑' b, p b * (cHit * f b) := fun _ _ => by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
  simp_rw [hpull]
  refine le_trans (tsum_bound_le _ _ A C (fun keyOutput => ∑' fixed, Pr{let r ← ($ᵗ HiddenGraph.Table :
    ProbComp HiddenGraph.Table)}[r = fixed] *
    ∑' highs, Pr{let r ← ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)}[r = highs] *
    ∑' remaining, Pr{let r ← ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)}[r = remaining] *
    ∑' prepared, Pr{let r ← preparation keyOutput fixed highs remaining}[r = prepared] *
      failMass (failSet prepared.1)) fun keyOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => sample_boundBellman hb adversary hnr Q hQ a x hown hx keyOutput fixed highs remaining
      prepared hprepared known hk wbar Lmax s_cap B_min covCap hfair hbp hcov) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end SampleBellman

end ChainBellman

end leanSphincs.Security.Unified
