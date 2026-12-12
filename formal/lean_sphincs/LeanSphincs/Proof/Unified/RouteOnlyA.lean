module

public import LeanSphincs.Proof.Unified.Bellman
public import LeanSphincs.Proof.Unified.TermP
public import LeanSphincs.Proof.Own.RouteLarge

@[expose] public section

/-! Unified large-budget route (`RouteOnlyA`): combines `weight tg initial` and `termP` with the exact
Bellman survival function `bellmanA p r (1 - price d) = min (budget p r) ((1 - price d)^r)`.
Eliminates both the linear `baselineW = 2 - 3x` threshold drop and `potO`, proving:
  `(1 - 2^{-112}) * Pr[Hit ∨ Cover] ≤ startValue (1 - bellmanA 0 x (1 - price ·)) wbar N x
     + x * landing * wbar * startValue price wbar N x + (x + N) * expectedFail + lam Lmax 0 x`
for every `x` with `2 * x + 2 ≤ 2^digestBits`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner ForsPotential
  HiddenReveal leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### `CoverAny`, `FOnlyA`, and its Bellman step properties -/

def CoverAny (P : List PV) (d : Multiset View) : Prop :=
  ∃ pv ∈ P, CoverAll pv.2 d

noncomputable def FOnlyA (p r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  1 - (if CoverAny P d then 0 else 1) * bellmanA p r (1 - price d)

noncomputable def SOnlyA (p r : ℕ) (P : List PV) (d : Multiset View) : ℝ≥0∞ :=
  (if CoverAny P d then 0 else 1) * bellmanA p r (1 - price d)

theorem coverAny_monoP {P₁ P₂ : List PV} (hsub : ∀ x ∈ P₁, x ∈ P₂) {d : Multiset View}
    (h : CoverAny P₁ d) : CoverAny P₂ d :=
  let ⟨pv, hpv, hc⟩ := h; ⟨pv, hsub pv hpv, hc⟩

theorem coverAny_monoD {P : List PV} {d₁ d₂ : Multiset View} (hle : d₁ ≤ d₂)
    (h : CoverAny P d₁) : CoverAny P d₂ :=
  let ⟨pv, hpv, hc⟩ := h; ⟨pv, hpv, fun κ => treeCovered_mono hle (hc κ)⟩

theorem FOnlyA_monoP (p r : ℕ) : MonoP (FOnlyA p r) where
  monoP := fun {P₁ P₂} hsub d => by
    unfold FOnlyA
    refine tsub_le_tsub_left (mul_le_mul_left ?_ _) 1
    by_cases h1 : CoverAny P₁ d
    · rw [ite_eq_left h1, ite_eq_left (coverAny_monoP hsub h1)]
    · rw [ite_eq_right h1]; split_ifs <;> simp
  monoD := fun P d₁ d₂ hle => by
    unfold FOnlyA
    refine tsub_le_tsub_left (mul_le_mul' ?_ (bellmanA_mono_u p r (tsub_le_tsub_left (price_mono _ _ hle) 1))) 1
    by_cases h1 : CoverAny P d₁
    · rw [ite_eq_left h1, ite_eq_left (coverAny_monoD hle h1)]
    · rw [ite_eq_right h1]; split_ifs <;> simp
  le_one := fun _ _ => tsub_le_self

theorem FOnlyA_add_SOnlyA (p r : ℕ) (P : List PV) (d : Multiset View) (hb : (p + r : ℝ) < spaceReal) :
    FOnlyA p r P d + SOnlyA p r P d = 1 := by
  unfold FOnlyA SOnlyA
  have hle : (if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p r (1 - price d) ≤ 1 := by
    split_ifs
    · simp
    · rw [one_mul]; exact bellmanA_le_one p r _ hb
  exact tsub_add_cancel_of_le hle

theorem FOnlyA_eq_one_of_cover (p r : ℕ) {P : List PV} {d : Multiset View} (h : CoverAny P d) :
    FOnlyA p r P d = 1 := by
  unfold FOnlyA
  rw [ite_eq_left h, zero_mul, tsub_zero]

theorem one_sub_budget_le_FOnlyA (p r : ℕ) (P : List PV) (d : Multiset View) :
    1 - budget p r ≤ FOnlyA p r P d := by
  unfold FOnlyA
  refine tsub_le_tsub_left ?_ 1
  split_ifs
  · simp
  · rw [one_mul]; exact bellmanA_le_budget p r _

theorem FOnlyA_h1 (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal) (P : List PV) (d : Multiset View) :
    FOnlyA p r P d ≤ FOnlyA p (r + 1) P d := by
  unfold FOnlyA
  refine tsub_le_tsub_left (mul_le_mul_right (bellmanA_anti_r p tsub_le_self hb) _) 1

theorem FOnlyA_h2 (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal) (q : Pair) (P : List PV) (d : Multiset View) :
    landing * (freshAvg Finset.univ fun v => FOnlyA p r ((q, v) :: P) d) + (1 - landing) * FOnlyA p r P d ≤
      FOnlyA p (r + 1) P d := by
  have hA1 : bellmanA p r (1 - price d) ≤ 1 := bellmanA_le_one p r _ (by linarith)
  by_cases hcov : CoverAny P d
  · have h1 : ∀ v, FOnlyA p r ((q, v) :: P) d = 1 := fun v =>
      FOnlyA_eq_one_of_cover p r (coverAny_monoP (fun x hx => List.mem_cons_of_mem _ hx) hcov)
    simp only [h1, freshAvg_const _ Finset.univ_nonempty, FOnlyA_eq_one_of_cover p r hcov,
      FOnlyA_eq_one_of_cover p (r + 1) hcov, mul_one, add_tsub_cancel_of_le ForsPrice.landing_le_one, le_refl]
  · set A := bellmanA p r (1 - price d)
    have hpt : ∀ v, FOnlyA p r ((q, v) :: P) d = (1 - A) + witness v d * A := fun v => by
      unfold FOnlyA witness
      by_cases hv : CoverAll v d
      · have hc' : CoverAny ((q, v) :: P) d := ⟨(q, v), List.mem_cons_self .., hv⟩
        rw [ite_eq_left hc', zero_mul, tsub_zero, ite_eq_left hv, one_mul, tsub_add_cancel_of_le hA1]
      · have hc' : ¬CoverAny ((q, v) :: P) d := by
          rintro ⟨pv, hpv, hcp⟩
          rcases List.mem_cons.1 hpv with rfl | hpv'
          · exact hv hcp
          · exact hcov ⟨pv, hpv', hcp⟩
        rw [ite_eq_right hc', one_mul, ite_eq_right hv, zero_mul, add_zero]
    have hF0 : FOnlyA p r P d = 1 - A := by unfold FOnlyA; rw [ite_eq_right hcov, one_mul]
    have hF1 : FOnlyA p (r + 1) P d = 1 - bellmanA p (r + 1) (1 - price d) := by
      unfold FOnlyA; rw [ite_eq_right hcov, one_mul]
    simp_rw [hpt, mul_comm (witness _ d) A]
    rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty, freshAvg_mul, hF0, hF1]
    have hmul : landing * ((1 - A) + A * freshAvg Finset.univ (fun v => witness v d)) + (1 - landing) * (1 - A) =
        (1 - A) + price d * A := by
      unfold price
      calc landing * ((1 - A) + A * freshAvg Finset.univ fun v => witness v d) + (1 - landing) * (1 - A)
          = (landing + (1 - landing)) * (1 - A) + (landing * freshAvg Finset.univ fun v => witness v d) * A := by ring
        _ = (1 - A) + (landing * freshAvg Finset.univ fun v => witness v d) * A := by
            rw [add_tsub_cancel_of_le ForsPrice.landing_le_one, one_mul]
    rw [hmul]
    have hp1 : price d ≤ 1 := (price_le_landing d).trans ForsPrice.landing_le_one
    have heq : (1 - A) + price d * A = 1 - (1 - price d) * A := by
      refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' tsub_le_self hA1)) ?_
      calc (1 - A) + price d * A + (1 - price d) * A
          = (1 - A) + (price d + (1 - price d)) * A := by ring
        _ = (1 - A) + A := by rw [add_tsub_cancel_of_le hp1, one_mul]
        _ = 1 := tsub_add_cancel_of_le hA1
    rw [heq]
    exact tsub_le_tsub_left (bellmanA_digest p r (1 - price d) hb) 1

theorem FOnlyA_h3 (p r : ℕ) (hb : (p + r : ℝ) < spaceReal) (q : Pair) (P : List PV) (d : Multiset View) :
    landing * ((freshAvg Finset.univ fun v => FOnlyA p r ((q, v) :: P) d) - FOnlyA p r P d) ≤ price d := by
  have hA1 : bellmanA p r (1 - price d) ≤ 1 := bellmanA_le_one p r _ hb
  by_cases hcov : CoverAny P d
  · have h1 : ∀ v, FOnlyA p r ((q, v) :: P) d = 1 := fun v =>
      FOnlyA_eq_one_of_cover p r (coverAny_monoP (fun x hx => List.mem_cons_of_mem _ hx) hcov)
    simp only [h1, freshAvg_const _ Finset.univ_nonempty, FOnlyA_eq_one_of_cover p r hcov, tsub_self, mul_zero]
    exact bot_le
  · set A := bellmanA p r (1 - price d)
    have hpt : ∀ v, FOnlyA p r ((q, v) :: P) d = (1 - A) + witness v d * A := fun v => by
      unfold FOnlyA witness
      by_cases hv : CoverAll v d
      · have hc' : CoverAny ((q, v) :: P) d := ⟨(q, v), List.mem_cons_self .., hv⟩
        rw [ite_eq_left hc', zero_mul, tsub_zero, ite_eq_left hv, one_mul, tsub_add_cancel_of_le hA1]
      · have hc' : ¬CoverAny ((q, v) :: P) d := by
          rintro ⟨pv, hpv, hcp⟩
          rcases List.mem_cons.1 hpv with rfl | hpv'
          · exact hv hcp
          · exact hcov ⟨pv, hpv', hcp⟩
        rw [ite_eq_right hc', one_mul, ite_eq_right hv, zero_mul, add_zero]
    have hF0 : FOnlyA p r P d = 1 - A := by unfold FOnlyA; rw [ite_eq_right hcov, one_mul]
    simp_rw [hpt, mul_comm (witness _ d) A]
    rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty, freshAvg_mul, hF0]
    have hne : (1 - A) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    rw [ENNReal.add_sub_cancel_left hne]
    calc landing * (A * freshAvg Finset.univ fun v => witness v d)
        = price d * A := by unfold price; ring
      _ ≤ price d * 1 := mul_le_mul_right hA1 _
      _ = price d := mul_one _

theorem SOnlyA_probe (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal) (P : List PV) (d : Multiset View) :
    SOnlyA p (r + 1) P d ≤ probeFactor p * (1 - 1 / space) * SOnlyA (p + 1) r P d := by
  unfold SOnlyA
  calc (if CoverAny P d then (0 : ℝ≥0∞) else 1) * bellmanA p (r + 1) (1 - price d)
      ≤ (if CoverAny P d then (0 : ℝ≥0∞) else 1) *
          (probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r (1 - price d)) :=
        mul_le_mul_right (bellmanA_probe p r (1 - price d) hb) _
    _ = _ := by ring

/-! ### Ordinary step probe lemma for `weight` -/

section OrdinaryProbe

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem ordinaryStep_probe (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (x : HashInput) (s : State) (p : ℕ) (hinv : HiddenDebt.Inv tg initial s p) (hp : (p : ℝ) < spaceReal) :
    (∀ r ∈ support (ordinaryStep model x s.known s), HiddenDebt.Inv tg initial r.2 (p + 1)) ∧
    probeFactor p * (1 - 1 / space) * weight tg initial s ≤ meanWeight tg initial (ordinaryStep model x s.known s) ∧
    meanWeight tg initial (ordinaryStep model x s.known s) ≤ weight tg initial s := by
  have hle_w : meanWeight tg initial (ordinaryStep model x s.known s) ≤ weight tg initial s := by
    have := meanWeight_costStep_leW tg initial model (.inl (.inr (.inl x))) s
    rwa [costStep_ordinary] at this
  have hpf1 : probeFactor p ≤ 1 := probeFactor_le_one p hp
  have hpf_le : probeFactor p * (1 - 1 / space) ≤ 1 - 1 / space := mul_le_of_le_one_left' hpf1
  have hpf_le1 : probeFactor p * (1 - 1 / space) ≤ 1 := hpf_le.trans tsub_le_self
  refine ⟨?_, ?_, hle_w⟩
  · intro r hr
    unfold ordinaryStep at hr
    cases hparse : model.parse x with
    | none =>
        rw [hparse] at hr; simp only at hr
        rcases unparsedStep_cases model x s.known s with hstep | ⟨answer, hstep⟩
        · rw [hstep] at hr
          exact inv_readOutside tg initial x s p hinv r hr
        · rw [hstep, support_pure, Set.mem_singleton_iff] at hr
          rw [hr]
          exact hinv.mono tg initial (Nat.le_succ p)
    | some query =>
        rw [hparse] at hr; simp only at hr
        cases hk : s.known (model.incoming query.1) with
        | none =>
            rw [hk] at hr; simp only at hr
            exact inv_guess tg initial x s (model.incoming query.1, query.2) p hinv (hcompat.row x query hparse) r hr
        | some v =>
            rw [hk] at hr; simp only at hr
            split_ifs at hr with hveq
            · rw [support_map] at hr
              obtain ⟨r', hr', rfl⟩ := hr
              cases ho : s.known (model.outgoing query.1) with
              | none =>
                  rw [sampleCoordinate_unknown _ s ho, support_map] at hr'
                  obtain ⟨val, _, rfl⟩ := hr'
                  exact (hinv.expose tg initial _ val).mono tg initial (Nat.le_succ p)
              | some u =>
                  rw [sampleCoordinate_known _ s u ho, support_pure, Set.mem_singleton_iff] at hr'
                  rw [hr']
                  exact hinv.mono tg initial (Nat.le_succ p)
            · exact inv_readOutside tg initial x s p hinv r hr
  · unfold ordinaryStep
    cases hparse : model.parse x with
    | none =>
        simp only
        rcases unparsedStep_cases model x s.known s with hstep | ⟨answer, hstep⟩
        · rw [hstep]
          exact (mul_le_mul_left hpf_le _).trans (weight_readOutside_mean tg initial htrunc x s hinv.prepared hinv.finite)
        · rw [hstep]
          unfold meanWeight
          rw [OracleComp.tsum_prEvent_pure_mul]
          exact mul_le_of_le_one_left' hpf_le1
    | some query =>
        simp only
        cases hk : s.known (model.incoming query.1) with
        | none =>
            simp only
            have hfin_rec : ∀ c, (debts tg initial (s.record (model.incoming query.1, query.2)) c).Finite := fun c => by
              rw [debts_record]; split_ifs
              · exact (hinv.finite c).insert _
              · exact hinv.finite c
            calc probeFactor p * (1 - 1 / space) * weight tg initial s
                = (1 - 1 / space) * (probeFactor p * weight tg initial s) := by ring
              _ ≤ (1 - 1 / space) * weight tg initial (s.record (model.incoming query.1, query.2)) :=
                  mul_le_mul_right (weight_record tg initial s (model.incoming query.1, query.2) hk
                    (hinv.finite _) p (hinv.bound _) hp) _
              _ ≤ meanWeight tg initial (readOutside x (s.record (model.incoming query.1, query.2))) :=
                  weight_readOutside_mean tg initial htrunc x _ hinv.prepared hfin_rec
        | some v =>
            simp only
            split_ifs with hveq
            · rw [meanWeight_map, meanWeight_sample tg initial _ s (hinv.finite _)]
              exact mul_le_of_le_one_left' hpf_le1
            · exact (mul_le_mul_left hpf_le _).trans (weight_readOutside_mean tg initial htrunc x s hinv.prepared hinv.finite)

end OrdinaryProbe

/-! ### The unified potential `potOnlyA` and `GoodOnlyA` -/

section GoodOnlyA

variable (parameter : PublicParameter) (data : PublicData) (w : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- Completion factor `1 - digestAttemptLimit / 2^digestBits = 1 - 2^{-112}`. -/
noncomputable def cHit : ℝ≥0∞ :=
  1 - (digestAttemptLimit : ℝ≥0∞) / (Fintype.card Randomness : ℝ≥0∞)

theorem cHit_le_one : cHit ≤ 1 := tsub_le_self

noncomputable def innerOnlyA (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (p y : ℕ) : ℝ≥0∞ :=
  if signatureLimit < L.length then 1 - budget p y
  else (if HasFailPV Fail (livePV parameter data s L P) then 1
        else termP parameter data w s Ms L (FOnlyA p y) (livePV parameter data s L P) d (signatureLimit - L.length) y) +
    (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d (signatureLimit - L.length) y) +
    ((y + (signatureLimit - L.length) : ℕ) : ℝ≥0∞) * failMass Fail

noncomputable def potOnlyA (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (p y : ℕ) : ℝ≥0∞ :=
  (1 - weight tg initial s) +
    weight tg initial s * (innerOnlyA parameter data w Fail s P Ms L d p y + lam Lmax (livePairs L P).length y)

/-- `GoodOnlyA`: `cHit * ((1 - weight out.2) + weight out.2 * finalValue out)` is paid by `potOnlyA`. -/
def GoodOnlyA (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate) (p : ℕ),
    HiddenDebt.Inv tg initial s p → (p + y : ℝ) < spaceReal →
    PInv parameter data s P → MInv parameter data s Ms → DInv R d →
    CountInvOwn parameter data Qtot L s y →
    ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
        (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
      potOnlyA parameter data w Fail Lmax tg initial s P Ms L d p y

theorem goodOnlyA_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ v, GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (next v) y) :
    GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y := by
  intro budget s P Ms d R p hinv hpy hP hM hD hC
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        potOnlyA parameter data w Fail Lmax tg initial s P Ms L d p y :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R p hinv hpy hP hM hD hC) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

theorem goodOnlyA_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : SignedMessage)
    (verified : Bool) (y : ℕ) :
    GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) y := by
  intro budget s P Ms d R p _ _ hP hM hD _
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  unfold potOnlyA
  rw [mul_add]
  refine add_le_add (mul_le_of_le_one_left' cHit_le_one) ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ le_self_add
  unfold finalValue
  simp only [Option.elim, List.append_nil]
  split_ifs with hcov
  swap
  · rw [mul_zero]; exact bot_le
  rw [mul_one]
  obtain ⟨⟨hvalid, digest, hdig, hland, hunsigned, hcovered⟩, _⟩ := hcov
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  unfold HiddenBridge.cachedDigest at hdig
  cases h0 : pcache parameter data q.1 s q.2 with
  | none =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = none := h0
      rw [h0'] at hdig; cases hdig
  | some a =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = some a := h0
      rw [h0'] at hdig
      have hdig' : truncateMessageDigest a = digest := by simpa using hdig
      subst hdig'
      have hlanded : LandedIn parameter data s q :=
        ⟨a firstCall, first_of_pcache parameter data h0, by rwa [digestIndex_truncate] at hland⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview parameter data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
        simp only [pview, h0, Option.elim, viewOf]
      have hcov_q : CoverAll (pview parameter data s q) d := by
        have hw1 : 1 ≤ witness (pview parameter data s q) d := by
          rw [hv]; exact witness_pos_of_covered hD _ hcovered
        unfold witness at hw1
        split_ifs at hw1 with hc
        · exact hc
        · exact absurd hw1 (by simp)
      have hlen : ¬signatureLimit < L.length := by
        intro hlt; exact absurd hvalid (by simp [SigningTranscript.Valid]; omega)
      unfold innerOnlyA
      rw [ite_eq_right hlen]
      refine le_trans ?_ (le_self_add.trans le_self_add)
      split_ifs with hfl
      · exact cHit_le_one
      · have hmem : (q, pview parameter data s q) ∈ livePV parameter data s L P :=
          mem_livePV.2 ⟨hqP, hunsigned, rfl⟩
        exact one_sub_hit_le_termP hw s Ms hM.nodup L q (pview parameter data s q) (FOnlyA_monoP p y) hmem d
          (fun P' e hq' he => le_of_eq (FOnlyA_eq_one_of_cover p y ⟨_, hq', fun κ => treeCovered_mono he (hcov_q κ)⟩).symm)
          (signatureLimit - L.length) y

/-- Key algebra for a non-digest probe step on `potOnlyA`: `1 - E[W] * (1 - T_next) ≤ 1 - W_s * (1 - T_prev)`. -/
theorem probe_pot_step {W_s W_mean T_next T_prev R_next R_prev : ℝ≥0∞}
    (hWs1 : W_s ≤ 1) (hWm_le : W_mean ≤ W_s) (hTn1 : T_next ≤ 1) (hTp1 : T_prev ≤ 1)
    {fac : ℝ≥0∞} (hmean : fac * W_s ≤ W_mean)
    (hT : 1 - T_prev ≤ fac * (1 - T_next))
    (hR : R_next ≤ R_prev) :
    (1 - W_mean) + W_mean * (T_next + R_next) ≤ (1 - W_s) + W_s * (T_prev + R_prev) := by
  have hWm1 : W_mean ≤ 1 := hWm_le.trans hWs1
  have hW_split : ∀ (W T : ℝ≥0∞), W ≤ 1 → T ≤ 1 → (1 - W) + W * T = 1 - W * (1 - T) := fun W T hW hT1 => by
    refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' hW tsub_le_self)) ?_
    calc (1 - W) + W * T + W * (1 - T)
        = (1 - W) + W * (T + (1 - T)) := by ring
      _ = (1 - W) + W := by rw [add_tsub_cancel_of_le hT1, mul_one]
      _ = 1 := tsub_add_cancel_of_le hW
  have h1 : (1 - W_mean) + W_mean * T_next ≤ (1 - W_s) + W_s * T_prev := by
    rw [hW_split W_mean T_next hWm1 hTn1, hW_split W_s T_prev hWs1 hTp1]
    refine tsub_le_tsub_left ?_ 1
    calc W_s * (1 - T_prev) ≤ W_s * (fac * (1 - T_next)) := mul_le_mul_right hT W_s
      _ = (fac * W_s) * (1 - T_next) := by ring
      _ ≤ W_mean * (1 - T_next) := mul_le_mul_left hmean _
  calc (1 - W_mean) + W_mean * (T_next + R_next)
      = ((1 - W_mean) + W_mean * T_next) + W_mean * R_next := by ring
    _ ≤ ((1 - W_s) + W_s * T_prev) + W_s * R_prev := add_le_add h1 (mul_le_mul' hWm_le hR)
    _ = _ := by ring

theorem goodOnlyA_ordinary (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    (x : HashInput) (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ v, GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (next v) y) :
    GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1) := by
  intro budget s P Ms d R p hinv hpy hP hM hD hC
  have hw := hfair.le_one
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul]
    have hfv : finalValue parameter data tg initial R ((none, [], [], []), s) = 0 := rfl
    rw [hfv, mul_zero, add_zero]
    unfold potOnlyA
    exact (mul_le_of_le_one_left' cHit_le_one).trans le_self_add
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  by_cases hnew : ∃ (q : Pair) (call : DigestCall), x = pblk parameter data q call ∧
      s.cache (pblk parameter data q firstCall) = none
  · -- Case 1: Fresh digest block! Presample whole pair `q`, weight unchanged, `p` unchanged!
    obtain ⟨q, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data q call) = none := hP.first q hp0
    rw [ordinaryStep_plain _ _ _ _ (hparse q c)]
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul]
    have hwall : ∀ u : DigestCall → HashOutput,
        weight tg initial (withPair parameter data s q u) = weight tg initial s := fun u =>
      weight_storeAllW tg initial (pblk parameter data q) u s (hkind q)
    have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
        pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := fun F => by
      unfold pairE; rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    -- Presample the rest of pair `q` (`finalValue` + `weight` preserved by untargeted store)
    have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
        (v : HashOutput), out.2.cache (pblk parameter data q i) = none →
        cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
          cHit * ((1 - weight tg initial (out.2.store (pblk parameter data q i) v)) +
            weight tg initial (out.2.store (pblk parameter data q i) v) *
              finalValue parameter data tg initial R (out.1, out.2.store (pblk parameter data q i) v)) := by
      intro out i v hc
      rw [weight_store_untargetedW tg initial out.2 _ v (hkind q i)]
      refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right ?_ _)) cHit
      have hgrow := (extends_store out.2 (pblk parameter data q i) v hc).1
      unfold finalValue
      cases out.1.1 with
      | none => exact le_rfl
      | some outcome =>
          simp only [Option.elim]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
              h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind q i)).1 hreal)⟩ h2
          · exact bot_le
          · exact le_rfl
    have hpre : ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
          ∑' out, Pr{let z ← interp tg initial model (next v) (budget - 1) (s.store (pblk parameter data q c) v)}[z = out] *
            (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
        pairE (fun u => ∑' out, Pr{let z ← interp tg initial model (next (u c)) (budget - 1) (withPair parameter data s q u)}[z = out] *
            (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out))) := by
      rw [hpairE]
      exact interp_presample_newF tg initial model (pblk parameter data q)
        (pblk_call_injective parameter data q) (hkind q) c next (budget - 1) s hfresh _ hFmono
    set ℓ := (livePairs L P).length with hℓ
    by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
    · -- Cap exceeded: `(1 - weight s) + weight s * 1 = 1 ≤ (1 - weight s) + weight s * lam`!
      have hone_b : ∀ v, ∑' out, Pr{let z ← (interp tg initial model (next v) (budget - 1)
            (s.store (pblk parameter data q c) v))}[z = out] *
            (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤ 1 := fun v => by
        calc _ ≤ ∑' out, Pr{let z ← interp tg initial model (next v) (budget - 1) (s.store (pblk parameter data q c) v)}[z = out] * 1 := by
              refine tsum_le_tsum fun out => mul_le_mul_right ?_ _
              have hfv1 : finalValue parameter data tg initial R out ≤ 1 := by
                unfold finalValue; cases out.1.1 <;> simp; split_ifs <;> simp
              calc cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)
                  ≤ 1 * ((1 - weight tg initial out.2) + weight tg initial out.2 * 1) :=
                    mul_le_mul' cHit_le_one (add_le_add le_rfl (mul_le_mul_right hfv1 _))
                _ = 1 := by rw [one_mul, mul_one, tsub_add_cancel_of_le (weight_le_one tg initial out.2)]
          _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
      calc _ ≤ ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] * 1 :=
            tsum_le_tsum fun v => mul_le_mul_right (hone_b v) _
        _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
        _ = (1 - weight tg initial s) + weight tg initial s * 1 := by
            rw [mul_one, tsub_add_cancel_of_le (weight_le_one tg initial s)]
        _ ≤ potOnlyA parameter data w Fail Lmax tg initial s P Ms L d p (y + 1) := by
            unfold potOnlyA
            exact add_le_add le_rfl (mul_le_mul_right (hcap.trans le_add_self) _)
    have hlen : ℓ ≤ Lmax := by
      by_contra hlt; exact hcap (one_le_lam (by omega) (y + 1))
    have hrate : MsgLive L q.1 → Rate parameter data w s q.1 := fun hlive =>
      rate_of_fair hfair s q.1 (by have := countInvOwn_live hC q.1 hlive; omega)
        (le_trans (landedCount_le hP L hlive) hlen)
    have hinv_u : ∀ u, HiddenDebt.Inv tg initial (withPair parameter data s q u) p := fun u => by
      have hdebts : ∀ coord, debts tg initial (withPair parameter data s q u) coord = debts tg initial s coord := by
        intro coord
        unfold withPair
        suffices hgen : ∀ {n : ℕ} (xs : Fin n → HashInput) (us : Fin n → HashOutput) (st : State),
            (∀ i, tg.kind (xs i) = .none) →
            debts tg initial (storeAll xs us st) coord = debts tg initial st coord by
          exact hgen (pblk parameter data q) u s (hkind q)
        intro n
        induction n with
        | zero => intros; rfl
        | succ n ih =>
            intro xs us st hks
            rw [storeAll_succ, ih (Fin.tail xs) (Fin.tail us) _ (fun i => hks i.succ),
              debts_store_untargeted tg initial st (xs 0) (us 0) (hks 0)]
      exact hinv.same tg initial hdebts (fun x v hx => (extends_withPair hP hp0 u).1 x v (hinv.prepared x v hx))
    have hone : ∀ u, ∑' out, Pr{let z ← interp tg initial model (next (u c)) (budget - 1) (withPair parameter data s q u)}[z = out] *
        (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
        potOnlyA parameter data w Fail Lmax tg initial (withPair parameter data s q u)
          (addPair P q u) (addMsg Ms q.1) L d p y := fun u =>
      h (u c) (budget - 1) (withPair parameter data s q u) (addPair P q u) (addMsg Ms q.1) d R p
        (hinv_u u) (by push_cast at hpy ⊢; linarith) (pinv_withPair hP hp0 u) (minv_withPair hM q u) hD
        (countInvOwn_withPair hC q u)
    refine le_trans (hpre.trans (pairE_mono hone)) ?_
    -- Pull `(1 - weight s)` and `weight s` outside `pairE` since `weight (withPair s q u) = weight s`!
    unfold potOnlyA
    simp_rw [hwall]
    rw [pairE_add, pairE_const, pairE_const_mul]
    refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    rw [pairE_add]
    have hlam : pairE (fun u => lam Lmax (livePairs L (addPair P q u)).length y) ≤ lam Lmax ℓ (y + 1) := by
      by_cases hlive : MsgLive L q.1
      · have hl : ∀ u : DigestCall → HashOutput,
            lam Lmax (livePairs L (addPair P q u)).length y =
            if Landed (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) y else lam Lmax ℓ y := fun u => by
          unfold addPair livePairs
          split_ifs with hl
          · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]; rfl
          · rfl
        simp only [hl]
        exact le_of_eq (lam_newPair Lmax ℓ y)
      · have hl : ∀ u : DigestCall → HashOutput,
            lam Lmax (livePairs L (addPair P q u)).length y = lam Lmax ℓ y := fun u => by
          unfold addPair livePairs
          split_ifs with hl
          · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]; rfl
          · rfl
        simp only [hl, pairE_const]
        exact lam_mono le_rfl (Nat.le_succ y)
    refine add_le_add ?_ hlam
    -- Now bound `pairE (innerOnlyA (withPair s q u) (addPair P q u) (addMsg Ms q.1) L d p y)`!
    unfold innerOnlyA
    by_cases hsig : signatureLimit < L.length
    · simp only [ite_eq_left hsig, pairE_const]
      exact tsub_le_tsub_left (budget_succ_le p y (by push_cast at hpy; linarith)) 1
    simp only [ite_eq_right hsig]
    set Ppv := livePV parameter data s L P with hPpv
    set n := signatureLimit - L.length with hn
    have hprice_props : MonoFin price := ⟨price_mono, fun e => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((price_le_landing e).trans ForsPrice.landing_le_one)⟩
    have htermO_price : pairE (fun u => termO parameter data w (withPair parameter data s q u)
          (addMsg Ms q.1) L (fun _ => False) price d n y) ≤
        termO parameter data w s Ms L (fun _ => False) price d n (y + 1) :=
      termO_newPair hw hprice_props hM q hp0 L (fun _ => False) hrate d n y
    by_cases hfail0 : HasFailPV Fail Ppv
    · rw [ite_eq_left hfail0]
      rw [pairE_add, pairE_add, pairE_const_mul, pairE_const_mul, pairE_const]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine (pairE_mono fun u => ?_).trans (le_of_eq (pairE_const 1))
        split_ifs
        · exact le_rfl
        · exact termP_le_one hw _ _ _ (fun _ _ => (FOnlyA_monoP p y).le_one _ _) _ _ _ _
      · exact mul_le_mul' (by exact_mod_cast Nat.le_succ y) (mul_le_mul_right htermO_price _)
      · exact mul_le_mul_left (by exact_mod_cast (by omega : y + n ≤ y + 1 + n)) _
    rw [ite_eq_right hfail0]
    have hqNotP : ∀ x ∈ Ppv, x.1 ≠ q := fun x hx heq => by
      obtain ⟨u0, h0, _⟩ := (hP.mem x.1).1 (mem_livePV.1 hx).1
      rw [heq, hp0] at h0; cases h0
    by_cases huq : Unsigned L q
    · -- `Unsigned L q`: `livePV (withPair s q u) L (addPair P q u) = addPairPV Ppv q u`!
      have hlive_eq : ∀ u, livePV parameter data (withPair parameter data s q u) L (addPair P q u) =
          addPairPV Ppv q u := fun u => livePV_addPair_fresh hP hp0 huq u
      simp_rw [hlive_eq]
      rw [pairE_add, pairE_add, pairE_const_mul, pairE_const_mul, pairE_const]
      have hpt : ∀ u, (if HasFailPV Fail (addPairPV Ppv q u) then (1 : ℝ≥0∞)
          else termP parameter data w (withPair parameter data s q u) (addMsg Ms q.1) L (FOnlyA p y)
              (addPairPV Ppv q u) d n y) ≤
          (if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) +
          termP parameter data w (withPair parameter data s q u) (addMsg Ms q.1) L (FOnlyA p y)
              (addPairPV Ppv q u) d n y := fun u => by
        by_cases hf : HasFailPV Fail (addPairPV Ppv q u)
        · rw [ite_eq_left hf]
          have hlu : Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail := by
            obtain ⟨pv, hpv, hfv⟩ := hf
            unfold addPairPV at hpv
            split_ifs at hpv with hl
            · rcases List.mem_cons.1 hpv with rfl | hpv'
              · exact ⟨hl, hfv⟩
              · exact absurd ⟨pv, hpv', hfv⟩ hfail0
            · exact absurd ⟨pv, hpv, hfv⟩ hfail0
          rw [ite_eq_left hlu]; exact le_self_add
        · rw [ite_eq_right hf]; exact le_add_self
      have hfail_e : pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) ≤
          failMass Fail := by
        have hrew : (fun u : DigestCall → HashOutput =>
            if Landed (blockIndex (u firstCall)) ∧ (viewOf u).1 ∈ Fail then (1 : ℝ≥0∞) else 0) =
            fun u => if Landed (blockIndex (u firstCall)) then (if (viewOf u).1 ∈ Fail then 1 else 0) else 0 :=
          funext fun u => by by_cases h1 : Landed (blockIndex (u firstCall)) <;> simp [h1]
        rw [hrew, pairE_landed (fun v => if v.1 ∈ Fail then 1 else 0) 0, mul_zero, add_zero]
        exact mul_le_of_le_one_left' ForsPrice.landing_le_one
      have htp : pairE (fun u => termP parameter data w (withPair parameter data s q u) (addMsg Ms q.1) L (FOnlyA p y)
            (addPairPV Ppv q u) d n y) ≤
          termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n (y + 1) +
            landing * w * termO parameter data w s Ms L (fun _ => False) price d n y :=
        termP_newPair hw hM q hp0 hqNotP (FOnlyA_monoP p y) (FOnlyA_monoP p (y + 1)) price
          (FOnlyA_h1 p y (by push_cast at hpy ⊢; linarith))
          (FOnlyA_h2 p y (by push_cast at hpy ⊢; linarith) q)
          (FOnlyA_h3 p y (by push_cast at hpy ⊢; linarith) q) L hrate d n y
      have hprice_mono_k : termO parameter data w s Ms L (fun _ => False) price d n y ≤
          termO parameter data w s Ms L (fun _ => False) price d n (y + 1) :=
        termO_mono hw hprice_props s Ms L (fun _ => False) d n (Nat.le_succ y)
      calc _ ≤ (failMass Fail +
            (termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n (y + 1) +
              landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1))) +
            (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) +
            ((y + n : ℕ) : ℝ≥0∞) * failMass Fail := by
              refine add_le_add (add_le_add ?_ (mul_le_mul_right (mul_le_mul_right htermO_price _) _)) le_rfl
              refine (pairE_mono hpt).trans ?_
              rw [pairE_add]
              exact add_le_add hfail_e (htp.trans (add_le_add le_rfl (mul_le_mul_right hprice_mono_k _)))
        _ = termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n (y + 1) +
              ((y + 1 : ℕ) : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) +
              ((y + 1 + n : ℕ) : ℝ≥0∞) * failMass Fail := by push_cast; ring
    · -- `¬Unsigned L q`: `q` is NOT added to `livePV`, AND `¬MsgLive L q.1`!
      have hnotLive : ¬MsgLive L q.1 := by
        intro hml; apply huq
        intro entry he sig _ hEq; exact hml entry he hEq.1
      have hlive_eq : ∀ u, livePV parameter data (withPair parameter data s q u) L (addPair P q u) = Ppv := fun u => by
        have hq_not : q ∉ P := fun h => by
          obtain ⟨u0, h0, _⟩ := (hP.mem q).1 h; rw [hp0] at h0; cases h0
        unfold livePV addPair
        by_cases hl : Landed (blockIndex (u firstCall))
        · rw [ite_eq_left hl, List.filter_cons, ite_eq_right (by simpa using huq)]
          refine List.map_congr_left fun r hr => ?_
          rw [pview_withPair_other s q r (fun h => hq_not (h ▸ (List.mem_filter.1 hr).1)) u]
        · rw [ite_eq_right hl]
          refine List.map_congr_left fun r hr => ?_
          rw [pview_withPair_other s q r (fun h => hq_not (h ▸ (List.mem_filter.1 hr).1)) u]
      have hnotM : q.1 ∉ live L (addMsg Ms q.1) := fun hm => hnotLive (mem_live.1 hm).2
      have hterm_eq : ∀ u, termP parameter data w (withPair parameter data s q u) (addMsg Ms q.1) L (FOnlyA p y) Ppv d n y =
          termP parameter data w s Ms L (FOnlyA p y) Ppv d n y := fun u => by
        rw [← termP_addMsg hM L q.1]
        unfold termP termBaseP
        congr 1; funext I
        exact grpAllP_withPair_other s q u _ (live L (addMsg Ms q.1)) hnotM Ppv d
      simp_rw [hlive_eq, ite_eq_right hfail0, hterm_eq]
      rw [pairE_add, pairE_add, pairE_const, pairE_const_mul, pairE_const_mul, pairE_const]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact (termP_le_of_le s Ms L (FOnlyA_h1 p y (by push_cast at hpy ⊢; linarith)) Ppv d n y).trans
          (termP_mono_k hw (FOnlyA_monoP p (y + 1)) s Ms L Ppv d n (Nat.le_succ y))
      · calc (y : ℝ≥0∞) * (landing * w * pairE (fun u => termO parameter data w (withPair parameter data s q u)
              (addMsg Ms q.1) L (fun _ => False) price d n y))
            ≤ (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) :=
              mul_le_mul_right (mul_le_mul_right htermO_price _) _
          _ ≤ ((y + 1 : ℕ) : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) :=
              mul_le_mul_left (by exact_mod_cast Nat.le_succ y) _
      · exact mul_le_mul_left (by exact_mod_cast (by omega : y + n ≤ y + 1 + n)) _
  · -- Case 2: Non-digest (or cached) ordinary query! `P, Ms, d, livePV, lam` unchanged, `p → p + 1`!
    obtain ⟨hinv_step, hmean_lo, hmean_hi⟩ := ordinaryStep_probe tg initial model hcompat htrunc x s p hinv
      (by push_cast at hpy; linarith)
    have hpt : ∀ r ∈ support (ordinaryStep model x s.known s),
        ∑' out, Pr{let z ← interp tg initial model (next r.1) (budget - 1) r.2}[z = out] *
            (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
          (1 - weight tg initial r.2) + weight tg initial r.2 *
            (innerOnlyA parameter data w Fail s P Ms L d (p + 1) y + lam Lmax (livePairs L P).length y) := by
      intro r hr
      have hext := ordinaryStep_extends model x s r hr
      have hblocks := same_blocks (parameter := parameter) (data := data) hext
        (ordinaryStep_cache_ne model x s r hr) hnew
      obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
      have hland : ∀ q, LandedIn parameter data s q → ∀ call,
          r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
        fun q hq call => landed_blocks hext hP hq call
      have hcnt : CountInvOwn parameter data Qtot L r.2 y := countInvOwn_ordinary model x hC r hr
      have hIH := h r.1 (budget - 1) r.2 P Ms d R (p + 1) (hinv_step r hr) (by push_cast at hpy ⊢; linarith)
        hP' (minv_blocks hblocks hM) hD hcnt
      refine hIH.trans (le_of_eq ?_)
      unfold potOnlyA innerOnlyA
      have hlive_eq : livePV parameter data r.2 L P = livePV parameter data s L P := by
        unfold livePV
        refine List.map_congr_left fun q hq => ?_
        rw [pview_congr parameter data (hland q ((hP.mem q).1 (List.mem_filter.1 hq).1))]
      have htermP_eq : termP parameter data w r.2 Ms L (FOnlyA (p + 1) y) (livePV parameter data s L P) d
            (signatureLimit - L.length) y =
          termP parameter data w s Ms L (FOnlyA (p + 1) y) (livePV parameter data s L P) d
            (signatureLimit - L.length) y :=
        termP_congr_state hblocks hland Ms L _ _ d _ _
      have htermO_eq : termO parameter data w r.2 Ms L (fun _ => False) price d (signatureLimit - L.length) y =
          termO parameter data w s Ms L (fun _ => False) price d (signatureLimit - L.length) y := by
        rw [← termP_of_indep, ← termP_of_indep]
        exact termP_congr_state hblocks hland Ms L _ [] d _ _
      rw [hlive_eq, htermP_eq, htermO_eq]
    have hsum_le : ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
          ∑' out, Pr{let z ← interp tg initial model (next r.1) (budget - 1) r.2}[z = out] *
            (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
        (1 - meanWeight tg initial (ordinaryStep model x s.known s)) +
          meanWeight tg initial (ordinaryStep model x s.known s) *
            (innerOnlyA parameter data w Fail s P Ms L d (p + 1) y + lam Lmax (livePairs L P).length y) := by
      have hcompl : ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * (1 - weight tg initial r.2) =
          1 - meanWeight tg initial (ordinaryStep model x s.known s) := by
        have hmw1 : meanWeight tg initial (ordinaryStep model x s.known s) ≤ 1 := hmean_hi.trans (weight_le_one tg initial s)
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hmw1) ?_
        unfold meanWeight
        rw [← tsum_add]
        calc _ = ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] := tsum_congr fun r => by
              rw [← mul_add, tsub_add_cancel_of_le (weight_le_one tg initial r.2), mul_one]
          _ = 1 := OracleComp.tsum_prEvent_eq_one _
      calc _ ≤ ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
            ((1 - weight tg initial r.2) + weight tg initial r.2 *
              (innerOnlyA parameter data w Fail s P Ms L d (p + 1) y + lam Lmax (livePairs L P).length y)) := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r ∈ support (ordinaryStep model x s.known s)
            · exact mul_le_mul_right (hpt r hr) _
            · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
        _ = (∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * (1 - weight tg initial r.2)) +
              (∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * weight tg initial r.2) *
                (innerOnlyA parameter data w Fail s P Ms L d (p + 1) y + lam Lmax (livePairs L P).length y) := by
            rw [← ENNReal.tsum_mul_right, ← tsum_add]
            exact tsum_congr fun _ => by ring
        _ = _ := by rw [hcompl]; rfl
    refine hsum_le.trans ?_
    unfold potOnlyA innerOnlyA
    set W_s := weight tg initial s
    set W_m := meanWeight tg initial (ordinaryStep model x s.known s)
    set lam_y := lam Lmax (livePairs L P).length y
    set lam_y1 := lam Lmax (livePairs L P).length (y + 1)
    have hlam_le : lam_y ≤ lam_y1 := lam_mono le_rfl (Nat.le_succ y)
    have hWs1 : W_s ≤ 1 := weight_le_one tg initial s
    have hWm1 : W_m ≤ 1 := hmean_hi.trans hWs1
    by_cases hsig : signatureLimit < L.length
    · simp only [ite_eq_left hsig]
      refine probe_pot_step hWs1 hmean_hi tsub_le_self tsub_le_self hmean_lo ?_ hlam_le
      have h1 : 1 - (1 - Unified.budget p (y + 1)) = Unified.budget p (y + 1) :=
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (budget_le_one p (y + 1) (by push_cast at hpy ⊢; linarith))
      have h2 : 1 - (1 - Unified.budget (p + 1) y) = Unified.budget (p + 1) y :=
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (budget_le_one (p + 1) y (by push_cast at hpy ⊢; linarith))
      rw [h1, h2, budget_probe p y (by push_cast at hpy ⊢; linarith)]
    simp only [ite_eq_right hsig]
    set Ppv := livePV parameter data s L P
    set n := signatureLimit - L.length
    set R_next := (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n y) +
      ((y + n : ℕ) : ℝ≥0∞) * failMass Fail + lam_y
    set R_prev := ((y + 1 : ℕ) : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) +
      ((y + 1 + n : ℕ) : ℝ≥0∞) * failMass Fail + lam_y1
    have hR_le : R_next ≤ R_prev := by
      have hprice_props : MonoFin price := ⟨price_mono, fun e => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((price_le_landing e).trans ForsPrice.landing_le_one)⟩
      refine add_le_add (add_le_add ?_ ?_) hlam_le
      · exact mul_le_mul' (by exact_mod_cast Nat.le_succ y)
          (mul_le_mul_right (termO_mono hw hprice_props s Ms L (fun _ => False) d n (Nat.le_succ y)) _)
      · exact mul_le_mul_left (by exact_mod_cast (by omega : y + n ≤ y + 1 + n)) _
    by_cases hfl : HasFailPV Fail Ppv
    · simp only [ite_eq_left hfl]
      have hrew_l : (1 - W_m) + W_m * (((1 : ℝ≥0∞) +
            (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n y) +
            ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) + lam_y) = 1 + W_m * R_next := by
        calc _ = ((1 - W_m) + W_m) + W_m * R_next := by dsimp only [R_next]; ring
          _ = 1 + W_m * R_next := by rw [tsub_add_cancel_of_le hWm1]
      have hrew_r : (1 - W_s) + W_s * (((1 : ℝ≥0∞) +
            ((y + 1 : ℕ) : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) +
            ((y + 1 + n : ℕ) : ℝ≥0∞) * failMass Fail) + lam_y1) = 1 + W_s * R_prev := by
        calc _ = ((1 - W_s) + W_s) + W_s * R_prev := by dsimp only [R_prev]; ring
          _ = 1 + W_s * R_prev := by rw [tsub_add_cancel_of_le hWs1]
      rw [hrew_l, hrew_r]
      exact add_le_add le_rfl (mul_le_mul' hmean_hi hR_le)
    simp only [ite_eq_right hfl]
    set T_next := termP parameter data w s Ms L (FOnlyA (p + 1) y) Ppv d n y
    set T_prev := termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n (y + 1)
    have hTn1 : T_next ≤ 1 := termP_le_one hw s Ms L (fun _ _ => (FOnlyA_monoP (p + 1) y).le_one _ _) Ppv d n y
    have hTp1 : T_prev ≤ 1 := termP_le_one hw s Ms L (fun _ _ => (FOnlyA_monoP p (y + 1)).le_one _ _) Ppv d n (y + 1)
    have hT_probe : 1 - T_prev ≤ probeFactor p * (1 - 1 / space) * (1 - T_next) := by
      have hS1 : 1 - termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n y =
          termP parameter data w s Ms L (SOnlyA p (y + 1)) Ppv d n y := by
        refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
          (termP_le_one hw s Ms L (fun _ _ => (FOnlyA_monoP p (y + 1)).le_one _ _) Ppv d n y)) ?_).symm
        rw [add_comm]
        exact termP_add_compl hw s Ms L (fun P' e => FOnlyA_add_SOnlyA p (y + 1) P' e (by push_cast at hpy ⊢; linarith)) Ppv d n y
      have hS2 : 1 - T_next = termP parameter data w s Ms L (SOnlyA (p + 1) y) Ppv d n y := by
        refine (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hTn1) ?_).symm
        rw [add_comm]
        exact termP_add_compl hw s Ms L (fun P' e => FOnlyA_add_SOnlyA (p + 1) y P' e (by push_cast at hpy ⊢; linarith)) Ppv d n y
      calc 1 - T_prev ≤ 1 - termP parameter data w s Ms L (FOnlyA p (y + 1)) Ppv d n y :=
            tsub_le_tsub_left (termP_mono_k hw (FOnlyA_monoP p (y + 1)) s Ms L Ppv d n (Nat.le_succ y)) 1
        _ = termP parameter data w s Ms L (SOnlyA p (y + 1)) Ppv d n y := hS1
        _ ≤ termP parameter data w s Ms L (fun P' e => probeFactor p * (1 - 1 / space) * SOnlyA (p + 1) y P' e) Ppv d n y :=
            termP_le_of_le s Ms L (SOnlyA_probe p y (by push_cast at hpy ⊢; linarith)) Ppv d n y
        _ = probeFactor p * (1 - 1 / space) * (1 - T_next) := by rw [termP_const_mul, hS2]
    have hrew_l : (1 - W_m) + W_m * ((T_next +
          (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n y) +
          ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) + lam_y) = (1 - W_m) + W_m * (T_next + R_next) := by
      dsimp only [R_next]; ring
    have hrew_r : (1 - W_s) + W_s * ((T_prev +
          ((y + 1 : ℕ) : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d n (y + 1)) +
          ((y + 1 + n : ℕ) : ℝ≥0∞) * failMass Fail) + lam_y1) = (1 - W_s) + W_s * (T_prev + R_prev) := by
      dsimp only [R_prev]; ring
    rw [hrew_l, hrew_r]
    exact probe_pot_step hWs1 hmean_hi hTn1 hTp1 hmean_lo hT_probe hR_le

theorem goodOnlyA_liftHash (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome)
    (h : ∀ a y, GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (next a) y) :
    ∀ n y, HashBound computation n → n ≤ y →
      GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L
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
      exact goodOnlyA_ordinary parameter data w Fail Qtot Lmax tg initial model hcompat htrunc hparse hkind
        hfair hQ L query _ y' fun v => ih v (n - 1) y' (hn.2 v) (by omega)

theorem goodOnlyA_sign (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hcalm : ∀ m, Calm tg initial model (signCostSource parameter data m))
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (h : ∀ r, GoodOnlyA parameter data w Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r) y) :
    GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (signCostSource parameter data m >>= next) y := by
  intro budget s P Ms d R p hinv hpy hP hM hD hC
  set sign := signCostSource parameter data m with hsign
  set ℓ := (livePairs L P).length with hℓ
  obtain ⟨hinv_out, hweight_ge⟩ := hcalm m budget s p hinv
  have hweight_le : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * weight tg initial o1.2 ≤
      weight tg initial s := interp_weight_leW tg initial model sign budget s
  have hcompl_le : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (1 - weight tg initial o1.2) ≤
      1 - weight tg initial s := by
    have hE1 : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * weight tg initial o1.2 ≤ 1 :=
      hweight_le.trans (weight_le_one tg initial s)
    have hsum : (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (1 - weight tg initial o1.2)) +
        (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * weight tg initial o1.2) = 1 := by
      rw [← tsum_add]
      calc _ = ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] := tsum_congr fun o1 => by
            rw [← mul_add, tsub_add_cancel_of_le (weight_le_one tg initial o1.2), mul_one]
        _ = 1 := OracleComp.tsum_prEvent_eq_one _
    have heq := ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hE1) hsum
    rw [heq]
    exact tsub_le_tsub_left hweight_ge 1
  have hpoint : ∀ o1 ∈ support (interp tg initial model sign budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial R out)) ≤
        (1 - weight tg initial o1.2) + weight tg initial o1.2 *
          (o1.1.1.elim 0 (fun r => innerOnlyA parameter data w Fail o1.2 (newPairs parameter data m s o1.2 ++ P)
            (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter parameter data m s d o1) p y) + lam Lmax ℓ y) := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        have h0 : finalValue parameter data tg initial R ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        rw [h0, mul_zero, add_zero]
        exact (mul_le_of_le_one_left' cHit_le_one).trans le_self_add
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        obtain ⟨hprep', hP', hM', hD', hC', _⟩ := sign_paramsS_own tg initial model Fail Qtot hparse (hfail m)
          budget y s P Ms d R hinv.prepared hP hM hD L hm hC o1 ho1 r hres
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalValue parameter data tg initial R
              ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
            finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := fun o2 => by
          unfold finalValue; simp only [List.append_assoc]
        simp only [heq]
        have hIH := h r (budget - traceCost o1.1.2.2.1) o1.2 (newPairs parameter data m s o1.2 ++ P)
          (addMsg Ms m) (discAfter parameter data m s d o1) (R ++ o1.1.2.1) p (hinv_out o1 ho1) hpy hP' hM' hD' hC'
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length y ≤
            lam Lmax ℓ y := by
          refine lam_mono ?_ le_rfl
          unfold livePairs
          rw [List.filter_append]
          have hnew : (newPairs parameter data m s o1.2).filter (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
            refine List.filter_eq_nil_iff.2 fun q hq => ?_
            obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
            simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
            exact fun _ => hqm
          rw [hnew, List.nil_append]
          refine List.Sublist.length_le (List.monotone_filter_right _ fun q hq => ?_)
          simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
          exact hq.1
        refine hIH.trans ?_
        unfold potOnlyA
        exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl hlam) _)
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
        ((1 - weight tg initial o1.2) + weight tg initial o1.2 *
          (o1.1.1.elim 0 (fun r => innerOnlyA parameter data w Fail o1.2 (newPairs parameter data m s o1.2 ++ P)
            (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter parameter data m s d o1) p y) + lam Lmax ℓ y)) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model sign budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
    _ = (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (1 - weight tg initial o1.2)) +
          (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
            (weight tg initial o1.2 * o1.1.1.elim 0 (fun r =>
              innerOnlyA parameter data w Fail o1.2 (newPairs parameter data m s o1.2 ++ P)
                (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter parameter data m s d o1) p y))) +
          (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
            (weight tg initial o1.2 * lam Lmax ℓ y)) := by
        simp_rw [mul_add, tsum_add]
        ring
    _ ≤ (1 - weight tg initial s) +
          weight tg initial s * innerOnlyA parameter data w Fail s P Ms L d p y +
          weight tg initial s * lam Lmax ℓ y := by
        refine add_le_add (add_le_add hcompl_le ?_)
          (interp_weight_constW tg initial model (s := s) sign budget (lam Lmax ℓ y))
        -- Bound the middle term: split on `signatureLimit ≤ L.length` and `HasFailPV`!
        by_cases hsig : signatureLimit ≤ L.length
        · -- `L ++ [⟨m, r⟩]` has `signatureLimit < L.length + 1`, so `innerOnlyA = 1 - budget p y`!
          have hpt_b : ∀ o1 : Run HashInput Coordinate (Option Signature) × State, o1.1.1.elim 0 (fun r =>
              innerOnlyA parameter data w Fail o1.2 (newPairs parameter data m s o1.2 ++ P)
                (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter parameter data m s d o1) p y) ≤ 1 - Unified.budget p y := fun o1 => by
            cases o1.1.1 with
            | none => exact bot_le
            | some r =>
                simp only [Option.elim]
                unfold innerOnlyA
                rw [ite_eq_left (by simp; omega)]
          have hle_b : 1 - Unified.budget p y ≤ innerOnlyA parameter data w Fail s P Ms L d p y := by
            unfold innerOnlyA
            split_ifs
            · exact le_rfl
            · exact tsub_le_self.trans (le_self_add.trans le_self_add)
            · refine le_trans ?_ (le_self_add.trans le_self_add)
              calc 1 - Unified.budget p y = termP parameter data w s Ms L (fun _ _ => 1 - Unified.budget p y)
                    (livePV parameter data s L P) d (signatureLimit - L.length) y :=
                  (termP_const hw s Ms L _ _ d _ y).symm
                _ ≤ _ := termP_le_of_le s Ms L (one_sub_budget_le_FOnlyA p y) _ d _ y
          calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
                (weight tg initial o1.2 * (1 - Unified.budget p y)) :=
                tsum_le_tsum fun o1 => mul_le_mul_right (mul_le_mul_right (hpt_b o1) _) _
            _ ≤ weight tg initial s * (1 - Unified.budget p y) :=
                interp_weight_constW tg initial model (s := s) sign budget _
            _ ≤ _ := mul_le_mul_right hle_b _
        -- Now `L.length < signatureLimit`!
        have hlen : L.length < signatureLimit := Nat.lt_of_not_le hsig
        set n := signatureLimit - (L.length + 1) with hn
        have hn1 : signatureLimit - L.length = n + 1 := by omega
        have hprice_props : MonoFin price := ⟨price_mono, fun e => ne_top_of_le_ne_top ENNReal.one_ne_top
          ((price_le_landing e).trans ForsPrice.landing_le_one)⟩
        have hparse' : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call) :=
          fun ρ call => hparse (m, ρ) call
        have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
          fun ρ call => hkind (m, ρ) call
        have hprice_sign : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
            (weight tg initial o1.2 * o1.1.1.elim 0 (fun r =>
              termO parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (fun _ => False) price
                (discAfter parameter data m s d o1) n y)) ≤
            weight tg initial s * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y := by
          have hpt_pr : ∀ o1 ∈ support (interp tg initial model sign budget s),
              o1.1.1.elim 0 (fun r =>
                termO parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (fun _ => False) price
                  (discAfter parameter data m s d o1) n y) ≤
              creations Finset.univ landing (fun J => upperO parameter data w m s n d price (restMsgs m L Ms)
                (fun _ => False) o1 J) y [] := fun o1 ho1 => by
            cases hres : o1.1.1 with
            | none => exact bot_le
            | some r =>
                simp only [Option.elim]
                exact post_term_leO tg initial model parameter data w Fail m hw hprice_props hparse (hfail m)
                  budget s Ms L d hinv.prepared o1 ho1 r hres (fun _ => False) (fun _ _ _ h => h) n le_rfl
          calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
                (weight tg initial o1.2 * creations Finset.univ landing (fun J =>
                  upperO parameter data w m s n d price (restMsgs m L Ms) (fun _ => False) o1 J) y []) := by
                refine tsum_le_tsum fun o1 => ?_
                by_cases ho1 : o1 ∈ support (interp tg initial model sign budget s)
                · exact mul_le_mul_right (mul_le_mul_right (hpt_pr o1 ho1) _) _
                · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
            _ ≤ weight tg initial s * creations Finset.univ landing (fun J =>
                  grpAll parameter data s (fun _ => False) (m :: restMsgs m L Ms)
                    (virtualOnce Finset.univ w price (n + 1) J) d) y [] :=
                term_expectW tg initial model hparse' hkind' (pairInv_of_pinv hP m) hprice_props _ _ budget y
            _ = _ := by rw [← termO_eq_cons hm hM]
        have hsplit_inner : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
            o1.1.1.elim 0 (fun r =>
              innerOnlyA parameter data w Fail o1.2 (newPairs parameter data m s o1.2 ++ P)
                (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter parameter data m s d o1) p y) =
            o1.1.1.elim 0 (fun r =>
              if HasFailPV Fail (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
              then 1
              else termP parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (FOnlyA p y)
                (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                (discAfter parameter data m s d o1) n y) +
            (y : ℝ≥0∞) * (landing * w * o1.1.1.elim 0 (fun r =>
              termO parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (fun _ => False) price
                (discAfter parameter data m s d o1) n y)) +
            o1.1.1.elim 0 (fun _ => ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) := fun o1 => by
          cases o1.1.1 with
          | none => simp
          | some r =>
              simp only [Option.elim]
              unfold innerOnlyA
              rw [ite_eq_right (by simp; omega)]
              have hsub : signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length = n := by simp [hn]
              rw [hsub]
        simp_rw [hsplit_inner]
        have hsum_split : ∑' o1 : Run HashInput Coordinate (Option Signature) × State,
              Pr{let x ← interp tg initial model sign budget s}[x = o1] *
              (weight tg initial o1.2 * (o1.1.1.elim 0 (fun r =>
                if HasFailPV Fail (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                then 1
                else termP parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (FOnlyA p y)
                  (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                  (discAfter parameter data m s d o1) n y) +
              (y : ℝ≥0∞) * (landing * w * o1.1.1.elim 0 (fun r =>
                termO parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (fun _ => False) price
                  (discAfter parameter data m s d o1) n y)) +
              o1.1.1.elim 0 (fun _ => ((y + n : ℕ) : ℝ≥0∞) * failMass Fail))) =
            (∑' o1 : Run HashInput Coordinate (Option Signature) × State,
              Pr{let x ← interp tg initial model sign budget s}[x = o1] *
              (weight tg initial o1.2 * o1.1.1.elim 0 (fun r =>
                if HasFailPV Fail (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                then 1
                else termP parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (FOnlyA p y)
                  (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                  (discAfter parameter data m s d o1) n y))) +
            (y : ℝ≥0∞) * (landing * w * ∑' o1 : Run HashInput Coordinate (Option Signature) × State,
              Pr{let x ← interp tg initial model sign budget s}[x = o1] *
              (weight tg initial o1.2 * o1.1.1.elim 0 (fun r =>
                termO parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (fun _ => False) price
                  (discAfter parameter data m s d o1) n y))) +
            (∑' o1 : Run HashInput Coordinate (Option Signature) × State,
              Pr{let x ← interp tg initial model sign budget s}[x = o1] *
              (weight tg initial o1.2 * o1.1.1.elim 0 (fun _ => ((y + n : ℕ) : ℝ≥0∞) * failMass Fail))) := by
          simp_rw [mul_add, tsum_add]
          congr 1; congr 1
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ => by ring
        rw [hsum_split]
        have htail_le : ∑' o1 : Run HashInput Coordinate (Option Signature) × State,
            Pr{let x ← interp tg initial model sign budget s}[x = o1] *
            (weight tg initial o1.2 * o1.1.1.elim 0 (fun _ => ((y + n : ℕ) : ℝ≥0∞) * failMass Fail)) ≤
            weight tg initial s * (((y + n : ℕ) : ℝ≥0∞) * failMass Fail) := by
          refine (tsum_le_tsum fun o1 => mul_le_mul_right (mul_le_mul_right ?_ _) _).trans
            (interp_weight_constW tg initial model (s := s) sign budget _)
          cases o1.1.1 <;> simp
        unfold innerOnlyA
        rw [ite_eq_right (by omega), hn1]
        by_cases hfl : HasFailPV Fail (livePV parameter data s L P)
        · rw [ite_eq_left hfl]
          have h1_le : ∑' o1 : Run HashInput Coordinate (Option Signature) × State,
              Pr{let x ← interp tg initial model sign budget s}[x = o1] *
              (weight tg initial o1.2 * o1.1.1.elim 0 (fun r =>
                if HasFailPV Fail (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                then 1
                else termP parameter data w o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) (FOnlyA p y)
                  (livePV parameter data o1.2 (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P))
                  (discAfter parameter data m s d o1) n y)) ≤
              weight tg initial s * 1 := by
            refine (tsum_le_tsum fun o1 => mul_le_mul_right (mul_le_mul_right ?_ _) _).trans
              (interp_weight_constW tg initial model (s := s) sign budget 1)
            cases o1.1.1 with
            | none => exact zero_le_one
            | some r =>
                simp only [Option.elim]
                split_ifs
                · exact le_rfl
                · exact termP_le_one hw _ _ _ (fun _ _ => (FOnlyA_monoP p y).le_one _ _) _ _ _ _
          calc _ ≤ weight tg initial s * 1 +
                (y : ℝ≥0∞) * (landing * w * (weight tg initial s * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y)) +
                weight tg initial s * (((y + n : ℕ) : ℝ≥0∞) * failMass Fail) :=
                add_le_add (add_le_add h1_le (mul_le_mul_right (mul_le_mul_right hprice_sign _) _)) htail_le
            _ ≤ weight tg initial s * (1 +
                (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y) +
                ((y + (n + 1) : ℕ) : ℝ≥0∞) * failMass Fail) := by
                have hyn : ((y + n : ℕ) : ℝ≥0∞) ≤ ((y + (n + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : y + n ≤ y + (n + 1))
                calc _ = weight tg initial s * (1 +
                      (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y) +
                      ((y + n : ℕ) : ℝ≥0∞) * failMass Fail) := by ring
                  _ ≤ _ := mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hyn _)) _
        · rw [ite_eq_right hfl]
          have hmain := sign_expectP_W tg initial model parameter data m (weight tg initial) Fail hw hparse hkind
            (hfail m) (fun st ρ call u => weight_store_untargetedW tg initial st _ u (hkind (m, ρ) call))
            (fun ρ b st _ => interp_weight_leW tg initial model _ b st) (FOnlyA_monoP p y) s P Ms L d
            hinv.prepared hP hM hm hfl n y budget
          calc _ ≤ weight tg initial s * (termP parameter data w s Ms L (FOnlyA p y) (livePV parameter data s L P) d (n + 1) y +
                  failMass Fail) +
                (y : ℝ≥0∞) * (landing * w * (weight tg initial s * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y)) +
                weight tg initial s * (((y + n : ℕ) : ℝ≥0∞) * failMass Fail) :=
                add_le_add (add_le_add hmain (mul_le_mul_right (mul_le_mul_right hprice_sign _) _)) htail_le
            _ = weight tg initial s * (termP parameter data w s Ms L (FOnlyA p y) (livePV parameter data s L P) d (n + 1) y +
                (y : ℝ≥0∞) * (landing * w * termO parameter data w s Ms L (fun _ => False) price d (n + 1) y) +
                ((y + (n + 1) : ℕ) : ℝ≥0∞) * failMass Fail) := by push_cast; ring
    _ = potOnlyA parameter data w Fail Lmax tg initial s P Ms L d p y := by unfold potOnlyA; ring

theorem goodOnlyA_finish (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    (forgery : SignedMessage) (vh y : ℕ)
    (hverify : HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message
      forgery.signature) vh) (hy : vh ≤ y) :
    GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (finishGame parameter data L forgery) y := by
  unfold finishGame
  exact goodOnlyA_liftHash parameter data w Fail Qtot Lmax tg initial model hcompat htrunc hparse hkind
    hfair hQ L _ _ (fun v y' => goodOnlyA_pure parameter data w Fail Qtot Lmax tg initial model hfair.le_one L forgery v y')
    vh y hverify hy

theorem goodOnlyA_advProg (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hcalm : ∀ m, Calm tg initial model (signCostSource parameter data m))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (vh : ℕ)
    (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      NoRepeat M (L.map Sigma.fst) → OwnBound M a → a + vh ≤ y →
        GoodOnlyA parameter data w Fail Qtot Lmax tg initial model L (advProg parameter data M L) y := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ _ hy
      rw [advProg_pure]
      exact goodOnlyA_finish parameter data w Fail Qtot Lmax tg initial model hcompat htrunc hparse hkind
        hfair hQ L forgery vh y (hverify forgery) (by omega)
  | query_bind input next ih =>
      intro L a y hnr hown hy
      rcases input with (draw | bytes) | message
      · rw [advProg_draw]
        exact goodOnlyA_draw parameter data w Fail Qtot Lmax tg initial model L draw _ y
          fun v => ih v L a y (hnr v) ((ownBound_draw draw next a).1 hown v) hy
      · rw [advProg_hash]
        obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        exact goodOnlyA_ordinary parameter data w Fail Qtot Lmax tg initial model hcompat htrunc hparse hkind
          hfair hQ L bytes _ y' fun v => ih v L (a - 1) y' (hnr v) (hrest v) (by omega)
      · rw [advProg_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := fun entry he heq => hnot (heq ▸ List.mem_map_of_mem he)
        refine goodOnlyA_sign parameter data w Fail Qtot Lmax tg initial model hparse hkind hfail hcalm
          hfair.le_one message L hm _ y fun r => ih r _ a y ?_ ((ownBound_sign message next a).1 hown r) hy
        rw [List.map_append]; exact hrest r

end GoodOnlyA

/-! ### Rest bound, sample bound, and seed-free bound for `RouteOnlyA` -/

section ChainOnlyA

/-- Start value of a monotone function `f : Multiset View → ℝ≥0∞` under `wbar`, `N = signatureLimit`, `x` probes. -/
noncomputable def startVal (wbar : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) (x : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar f signatureLimit I 0) x []

noncomputable def onlyAFn (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  1 - bellmanA 0 x (1 - price d)

theorem rest_boundOnlyA (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hsearch : ∀ index lay, Keeps tg initial model (layerCostSearch parameter data index lay))
    (total : ℕ) (htotal : (total : ℝ) < spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (total + digestAttemptLimit) Lmax)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M []) (a : ℕ)
    (hown : OwnBound M a) (ha : a + verifierHashCalls ≤ total) (Q : ℕ) (known : Knowledge Coordinate) :
    cHit * Pr{let r ←
        interp tg initial model (advProg parameter data M []) Q (DebtState.start initial known) >>= fun result =>
          (fun table => (table, result)) <$> completion result.2.known}[Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤
      startVal wbar (onlyAFn total) total +
        (total : ℝ≥0∞) * (landing * wbar * startVal wbar price total) +
        ((total + signatureLimit : ℕ) : ℝ≥0∞) * failMass Fail +
        lam Lmax 0 total := by
  set start := DebtState.start initial known (D := HashInput) (R := HashOutput) (ι := Coordinate) with hstart
  have hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) verifierHashCalls := fun forgery => verify_hashBound _ _ _
  have hcalm : ∀ m, Calm tg initial model (signCostSource parameter data m) :=
    fun m => calm_signCostSource tg initial model parameter data hparse hkind hsearch m
  have hgood := goodOnlyA_advProg parameter data wbar Fail total Lmax tg initial model hcompat htrunc hparse hkind
    hfail hcalm hfair le_rfl verifierHashCalls hverify M [] a total hnr hown ha Q start [] [] 0 [] 0
    (inv_start tg initial known) (by simpa using htotal)
    (start_pinv parameter data initial hclean known) (start_minv parameter data initial hclean known)
    (fun _ _ _ h => by cases h) (countInvOwn_start initial hclean known total)
  rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model (advProg parameter data M []) Q start}[x = out] *
        (cHit * ((1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial [] out)) := by
        refine tsum_le_tsum fun out => ?_
        rw [← mul_assoc, mul_comm cHit, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (hit_or_cover_le parameter data tg initial out) cHit) _
    _ ≤ potOnlyA parameter data wbar Fail Lmax tg initial start [] [] [] 0 0 total := hgood
    _ = startVal wbar (onlyAFn total) total +
          (total : ℝ≥0∞) * (landing * wbar * startVal wbar price total) +
          ((total + signatureLimit : ℕ) : ℝ≥0∞) * failMass Fail +
          lam Lmax 0 total := by
        unfold potOnlyA innerOnlyA
        rw [weight_start tg initial known, tsub_self, zero_add, one_mul]
        have hlt : ¬signatureLimit < ([] : QueryLog SigningSpec).length := by simp
        have hnf : ¬HasFailPV Fail (livePV parameter data start [] []) := by
          rintro ⟨pv, hpv, _⟩; simp [livePV] at hpv
        rw [ite_eq_right hlt, ite_eq_right hnf]
        have hF0 : FOnlyA 0 total [] = onlyAFn total := funext fun e => by
          unfold FOnlyA onlyAFn CoverAny; simp
        have htp : termP parameter data wbar start [] [] (FOnlyA 0 total) (livePV parameter data start [] []) 0
            (signatureLimit - 0) total = startVal wbar (onlyAFn total) total := by
          have : livePV parameter data start [] [] = [] := rfl
          rw [this, Nat.sub_zero, termP_start, hF0]; rfl
        have hto : termO parameter data wbar start [] [] (fun _ => False) price 0 (signatureLimit - 0) total =
            startVal wbar price total := by
          rw [Nat.sub_zero]; rfl
        have hlp : (livePairs ([] : QueryLog SigningSpec) []).length = 0 := rfl
        simp only [List.length_nil]
        rw [htp, hto, hlp, Nat.sub_zero]

section SampleOnlyA

open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
theorem sample_boundOnlyA (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (Q : ℕ)
    (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate) (hk : known ∈ support (exposeR forsValueList (knownOf fixed)))
    (tg : Targeting HashInput HashOutput Coordinate)
    (hhit : ∀ table, tableExtending (knownOf fixed) table = table →
      ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
        (CorrectGuess table s ∨ CacheMatch.Bad (TargetAssignment.targets (truncateHash keyOutput)
          (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
        Hit tg prepared.2 table s)
    (hcompat : Compatible tg (sampleModel keyOutput highs remaining)) (htrunc : UniformTruncation (R := HashOutput) tg)
    (hmsg : ∀ x, IsMsgInput x → tg.kind x = .none ∧ tg.digest x)
    (hclean : ∀ x, IsMsgInput x → prepared.2 x = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared prepared.2 s1 →
      ∀ out ∈ support (interp tg prepared.2 (sampleModel keyOutput highs remaining)
        (finishRest (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (wbar : ℝ≥0∞) (htotal : (x : ℝ) < spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (x + digestAttemptLimit) Lmax) :
    cHit * Pr{let z ← (HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2)}[(HiddenReveal.StopOr RichWin) z] ≤
      startVal wbar (onlyAFn x) x +
        (x : ℝ≥0∞) * (landing * wbar * startVal wbar price x) +
        ((x + signatureLimit : ℕ) : ℝ≥0∞) * failMass Fail +
        lam Lmax 0 x := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining with hdata
  set model := sampleModel keyOutput highs remaining with hmodel
  set start : State := DebtState.start prepared.2 known with hstart
  have hparse : ∀ p call, model.Plain (pblk param data p call) := fun p call =>
    hcompat.digestPlain _ (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2
  refine le_trans (mul_le_mul_right (stopped_le_interp_values hb adversary Q hQ keyOutput fixed highs remaining
    prepared hprepared tg known hk hhit) cHit) ?_
  unfold costGameX
  by_cases hK : keygenCost ≤ Q
  · rw [interp_tick_bind tg prepared.2 model _ _ Q start hK, bind_map_left]
    refine le_trans (le_of_eq ?_) (rest_boundOnlyA param data wbar Fail tg prepared.2 model hcompat htrunc hparse
      (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).1)
      (fun p call => hclean _ (msgInput_digestInput param data.root p.1 p.2 call)) hfail
      (fun index lay => layerCostSearch_keeps keyOutput fixed highs remaining prepared hprepared tg index lay)
      x htotal Lmax hfair
      ((internalize adversary).main ⟨data.root, param⟩)
      (noRepeat_internalize_adversary adversary hnr _) a (internalize_ownBound adversary a hown _) hx
      (Q - keygenCost) known)
    congr 1
    rw [costRestX_eq, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun out => ?_
    rw [prEvent_map, prEvent_map]; rfl
  · rw [interp_tick_bind_abort tg prepared.2 model _ _ Q start hK, pure_bind]
    have hz : Pr{let r ← (fun table => (table, (none, [], [], []), start)) <$> completion start.known}[Hit tg prepared.2 r.1 r.2.2 ∨ CoverOf param data r.2] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hp => by
        rw [support_map] at hz
        obtain ⟨table, _, rfl⟩ := hz
        rcases hp with hh | ⟨outcome, hres, _⟩
        · exact not_hit_start tg prepared.2 known table hh
        · cases hres
    rw [hz, mul_zero]; exact bot_le

set_option maxRecDepth 100000 in
theorem large_seedFree_boundOnlyA (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (htarget : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∃ tg : Targeting HashInput HashOutput Coordinate,
        Compatible tg (sampleModel keyOutput highs remaining) ∧ UniformTruncation (R := HashOutput) tg ∧
        (∀ x, IsMsgInput x → tg.kind x = .none ∧ tg.digest x) ∧
        ∀ table, tableExtending (knownOf fixed) table = table →
          ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
            (CorrectGuess table s ∨ CacheMatch.Bad (TargetAssignment.targets (truncateHash keyOutput)
              (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
            Hit tg prepared.2 table s)
    (hclean : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) → ∀ x, IsMsgInput x → prepared.2 x = none)
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar (x + digestAttemptLimit) Lmax)
    (htotal : (x : ℝ) < spaceReal) :
    cHit * Pr{let z ← seedFreeExperiment (internalize adversary) Q}[Win z] ≤
      (startVal wbar (onlyAFn x) x +
        (x : ℝ≥0∞) * (landing * wbar * startVal wbar price x) +
        lam Lmax 0 x) +
      ((x + signatureLimit : ℕ) : ℝ≥0∞) * expectedFail := by
  refine le_trans (mul_le_mul_right (HiddenBridge.seedFree_le_stopped adversary Q (fun _ => forsValueList)) cHit) ?_
  set A := startVal wbar (onlyAFn x) x + (x : ℝ≥0∞) * (landing * wbar * startVal wbar price x) + lam Lmax 0 x with hA
  set C : ℝ≥0∞ := ((x + signatureLimit : ℕ) : ℝ≥0∞) with hC
  have hsample : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∀ known ∈ support (exposeR forsValueList (knownOf fixed)),
      cHit * Pr{let z ← (HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) z] ≤ A + C * failMass (failSet prepared.1) := by
    intro keyOutput fixed highs remaining prepared hprepared known hk
    obtain ⟨tg, hcompat, htrunc, hmsg, hhit⟩ := htarget keyOutput fixed highs remaining prepared hprepared
    refine le_trans (sample_boundOnlyA hb adversary hnr Q hQ a x hown hx keyOutput fixed highs remaining prepared
      hprepared known hk tg hhit hcompat htrunc hmsg (hclean _ _ _ _ _ hprepared) (failSet prepared.1)
      (fun m ρ digest budget s1 hprep out hout hnone => finishRest_fail keyOutput fixed highs remaining prepared
        hprepared tg m ρ digest budget s1 hprep out hout hnone) wbar htotal Lmax hfair) (le_of_eq ?_)
    rw [hA, hC]; ring
  simp only [OracleComp.prEvent_bind_eq_tsum]
  have hpull : ∀ {β : Type} (p : β → ℝ≥0∞) (f : β → ℝ≥0∞),
      cHit * (∑' b, p b * f b) = ∑' b, p b * (cHit * f b) := fun _ _ => by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
  simp_rw [hpull]
  refine le_trans (tsum_bound_le _ _ A C (fun keyOutput => ∑' fixed, Pr{let z ← ($ᵗ HiddenGraph.Table : ProbComp HiddenGraph.Table)}[z = fixed] *
    ∑' highs, Pr{let z ← ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)}[z = highs] *
    ∑' remaining, Pr{let z ← ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)}[z = remaining] *
    ∑' prepared, Pr{let z ← preparation keyOutput fixed highs remaining}[z = prepared] *
      failMass (failSet prepared.1)) fun keyOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => hsample keyOutput fixed highs remaining prepared hprepared known hk) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end SampleOnlyA

end ChainOnlyA

end leanSphincs.Security.Unified
