module

public import LeanSphincs.Proof.LargeBudget.WeightedPotential
public import LeanSphincs.Proof.Own.Saturation
public import LeanSphincs.Proof.Own.OneCoin

@[expose] public section

/-! The weighted one-coin FORS potential at the adversary's own count (`GoodW`): the potential and the count of
cached digests are read at a level, the number of paid hash queries still allowed; the interpreter budget is
arbitrary; the payments are a payment functional. A paid query takes one unit of the level, a signing call
keeps it and pays nothing. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### A signing call in expectation -/

section SignExpectW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (m : Message)

/-- The signing step in expectation at the level `y`, weighted, for every interpreter budget. -/
theorem sign_expectW (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 * (if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
          else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y out)) ≤
      weight tg initial s * (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) y) := by
  by_cases hcase : Realized tg initial s ∨ signatureLimit ≤ L.length
  · simp only [ite_eq_left hcase, mul_zero, tsum_zero]
    exact bot_le
  simp only [ite_eq_right hcase]
  have hcase' : ¬Realized tg initial s ∧ L.length < signatureLimit := by push Not at hcase; exact hcase
  have hlen := hcase'.2
  rw [ite_eq_right (by rintro (h | h); exact hcase'.1 h; omega)]
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  rw [hn1]
  have hparse' : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call) :=
    fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ call => hkind (m, ρ) call
  have hinv : PairInv parameter data m s := fun ρ =>
    ⟨fun h call => hP.first (m, ρ) h call,
      fun u0 h hl call => Option.ne_none_iff_isSome.1 (hP.all (m, ρ) ⟨u0, h, hl⟩ call)⟩
  have hconst := fun c => interp_weight_constW tg initial model (s := s)
    (signCostSource parameter data m) budget c
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) ≤
      weight tg initial s * failMass Fail :=
    fresh_expectW tg initial model parameter data m hparse' hkind' s hinv _ budget
  have hT : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperO parameter data w m s n d (witnessFn (pview parameter data s q))
          (restMsgs m L Ms) (· = q) out J) y []) else 0)) ≤
      weight tg initial s * candO parameter data w Fail s Ms L d (n + 1) y q := by
    intro q _
    unfold candO
    split_ifs
    · exact hconst 1
    · unfold candValueO
      rw [termO_eq_cons hm hM]
      exact term_expectW tg initial model hparse' hkind' hinv (witness_props _) _ _ budget y
    · exact hconst 0
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * creations Finset.univ landing (fun J => upperO parameter data w m s n d (excess b0)
        (restMsgs m L Ms) (fun _ => False) out J) y []) ≤
      weight tg initial s * hValueO parameter data w b0 s Ms L d (n + 1) y := by
    unfold hValueO
    rw [termO_eq_cons hm hM]
    exact term_expectW tg initial model hparse' hkind' hinv (excess_props b0) _ _ budget y
  have hLS : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
        else creations Finset.univ landing (fun J => upperO parameter data w m s n d
          (witnessFn (pview parameter data s q)) (restMsgs m L Ms) (· = q) out J) y [])
        else 0).sum) ≤
      weight tg initial s * (P.map (candO parameter data w Fail s Ms L d (n + 1) y)).sum := by
    simp only [← mul_assoc]
    rw [tsum_list_sum, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun q hq => by simpa only [mul_assoc] using hT q hq
  have hHC : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
        (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) y [] +
          failMass Fail))) ≤
      weight tg initial s * ((y : ℝ≥0∞) * (hValueO parameter data w b0 s Ms L d (n + 1) y +
        failMass Fail)) := by
    have hpt : ∀ out : Run HashInput Coordinate (Option Signature) × State,
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) y [] +
              failMass Fail))) =
        (y : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) y [])) +
        (y : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * failMass Fail)) := by
      intro out
      ring
    simp only [hpt, tsum_add, ENNReal.tsum_mul_left]
    calc _ ≤ (y : ℝ≥0∞) * (weight tg initial s * hValueO parameter data w b0 s Ms L d (n + 1) y) +
          (y : ℝ≥0∞) * (weight tg initial s * failMass Fail) :=
          add_le_add (mul_le_mul' le_rfl hH) (mul_le_mul' le_rfl (hconst _))
      _ = _ := by ring
  have hsplit : ∀ out : Run HashInput Coordinate (Option Signature) × State,
      Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 * canonO parameter data w b0 Fail m s P Ms L d n y out) =
      Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
            else creations Finset.univ landing (fun J => upperO parameter data w m s n d
              (witnessFn (pview parameter data s q)) (restMsgs m L Ms) (· = q) out J) y [])
            else 0).sum) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((y : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) y [] +
              failMass Fail))) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
          (weight tg initial out.2 * ((n : ℝ≥0∞) * failMass Fail)) := by
    intro out
    unfold canonO
    ring
  simp only [hsplit, tsum_add]
  calc _ ≤ weight tg initial s * failMass Fail +
        weight tg initial s * (P.map (candO parameter data w Fail s Ms L d (n + 1) y)).sum +
        weight tg initial s * ((y : ℝ≥0∞) * (hValueO parameter data w b0 s Ms L d (n + 1) y +
          failMass Fail)) + weight tg initial s * ((n : ℝ≥0∞) * failMass Fail) :=
        add_le_add (add_le_add (add_le_add hFN hLS) hHC) (hconst _)
    _ = _ := by
        unfold coreO
        push_cast
        ring

end SignExpectW

/-! ### Weighted paid programs at a level -/

section GoodW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value, weighted by the final survival weight, is paid by the weighted potential at
the level `y` and the payments `E`, for every interpreter budget. -/
def GoodW (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : PayFn) :
    Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvOwn parameter data Qtot L s y →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d y +
          b0 * E budget s

theorem goodW_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : Fin (draw + 1) → PayFn)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y (payDraw draw E) := by
  intro budget s P Ms d R hprep hP hM hD hC
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d y +
          b0 * E v budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hC) _
    _ ≤ _ := by
        unfold payDraw
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- A paid query of a call of a new pair, from the level `y + 1`. -/
theorem new_pair_boundW {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : HashOutput → PayFn)
    (hE : ∀ v, PayInv tg (E v))
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E v))
    (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInvOwn parameter data Qtot L s (y + 1)) (p : Pair) (c : DigestCall)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
        b0 * (weight tg initial s +
          ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
            E v (budget - 1) (s.store (pblk parameter data p c) v)) := by
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  have hwall : ∀ u : DigestCall → HashOutput,
      weight tg initial (withPair parameter data s p u) = weight tg initial s := fun u =>
    weight_storeAllW tg initial (pblk parameter data p) u s (hkind p)
  have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
      pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
    intro F
    unfold pairE
    rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
      (v : HashOutput), out.2.cache (pblk parameter data p i) = none →
      weight tg initial out.2 * finalValue parameter data tg initial R out ≤
        weight tg initial (out.2.store (pblk parameter data p i) v) *
          finalValue parameter data tg initial R (out.1, out.2.store (pblk parameter data p i) v) := by
    intro out i v hc
    rw [weight_store_untargetedW tg initial out.2 _ v (hkind p i)]
    refine mul_le_mul_right ?_ _
    have hgrow := (extends_store out.2 (pblk parameter data p i) v hc).1
    unfold finalValue
    cases out.1.1 with
    | none => exact le_rfl
    | some outcome =>
        simp only [Option.elim]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
            h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind p i)).1 hreal)⟩ h2
        · exact bot_le
        · exact le_rfl
  have hpre : ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      pairE (fun u => ∑' out, Pr{let x ← interp tg initial model (next (u c)) (budget - 1) (withPair parameter data s p u)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out)) := by
    rw [hpairE]
    exact interp_presample_newF tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) (hkind p) c next (budget - 1) s hfresh _ hFmono
  have hcount : pairE (fun u => E (u c) (budget - 1) (withPair parameter data s p u)) =
      ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        E v (budget - 1) (s.store (pblk parameter data p c) v) :=
    payInv_newPair tg hkind E hE (budget - 1) s p c hfresh
  by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] * weight tg initial s :=
          tsum_le_tsum fun v => mul_le_mul_right
            ((finalW_le parameter data tg initial model (next v) (budget - 1) _ R).trans
              (weight_store_untargetedW tg initial s _ v (hkind p c)).le) _
      _ ≤ weight tg initial s := by
          rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
      _ ≤ weight tg initial s * lam Lmax ℓ (y + 1) := le_mul_of_one_le_right' hcap
      _ ≤ _ := by
          unfold potO
          exact le_trans (mul_le_mul' le_rfl le_add_self) le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) (y + 1))
  have hrate : MsgLive L p.1 → Rate parameter data w s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (le_trans (countInvOwn_le hC p.1) hQ) (le_trans (landedCount_le hP L hlive) hlen)
  have hC2 : ∀ a, CountInvOwn parameter data Qtot L (withPair parameter data s p a) y := by
    intro a mm
    have h1 := count_withPair (parameter := parameter) (data := data) mm s p a
    exact le_trans (by omega) (hC mm)
  have hone : ∀ u, ∑' out, Pr{let x ← interp tg initial model (next (u c)) (budget - 1) (withPair parameter data s p u)}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
          (addPair P p u) (addMsg Ms p.1) L d y +
        b0 * E (u c) (budget - 1) (withPair parameter data s p u) := fun u => by
    have := h (u c) (budget - 1) _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (hC2 u)
    rwa [hwall u] at this
  have hcore := new_pair_core parameter data w b0 Fail Lmax tg initial hfair.le_one L (y + 1)
    (Nat.succ_le_succ (Nat.zero_le y)) s P Ms d hP hM p hp0 hrate
  rw [Nat.add_sub_cancel] at hcore
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  calc weight tg initial s * pairE (fun u => potO parameter data w b0 Fail tg initial Lmax
          (withPair parameter data s p u) (addPair P p u) (addMsg Ms p.1) L d y)
      ≤ weight tg initial s * (potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
          b0 * (if Realized tg initial s then 0 else 1)) :=
        mul_le_mul_right hcore _
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        split_ifs <;> simp

/-- A paid query takes the level from `y + 1` to `y` and pays the weighted rate. -/
theorem goodW_ordinary (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    (x : HashInput) (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (E : HashOutput → PayFn) (hE : ∀ v, PayInv tg (E v))
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1)
      (payQuery model (fun s => weightRate tg initial y s x) x E) := by
  intro budget s P Ms d R hprep hP hM hD hC
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort, mul_zero]
    exact bot_le
  have hpayq : payQuery model (fun s => weightRate tg initial y s x) x E budget s =
      weightRate tg initial y s x +
        ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * E r.1 (budget - 1) r.2 := by
    simp only [payQuery, ite_eq_left hb]
  rw [finalValueW_ordinary parameter data tg initial model R x next budget hb s, hpayq]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep_plain _ _ _ _ (hparse p c)]
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    have hpay : weightRate tg initial y s (pblk parameter data p c) = weight tg initial s :=
      ite_eq_left (hdigest p c)
    rw [hpay]
    exact new_pair_boundW parameter data w b0 Fail Qtot Lmax tg initial model hfair hQ hkind L next y E hE h
      budget s P Ms d R hprep hP hM hD hC p c hp0
  · have hmean : ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * weight tg initial r.2 ≤
        weight tg initial s := by
      have := meanWeight_costStep_leW tg initial model (.inl (.inr (.inl x))) s
      rwa [costStep_ordinary] at this
    calc _ ≤ ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
          (weight tg initial r.2 * potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
            b0 * E r.1 (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hcnt : CountInvOwn parameter data Qtot L r.2 y := countInvOwn_ordinary model x hC r hr
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD hcnt) (add_le_add ?_ le_rfl)
            exact mul_le_mul_right
              (potO_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
                (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.le_succ y)) _
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
      _ ≤ _ := by
          simp only [mul_add, tsum_add]
          refine add_le_add ?_ ?_
          · calc _ = (∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * weight tg initial r.2) *
                  potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) := by
                  rw [← ENNReal.tsum_mul_right]
                  exact tsum_congr fun r => by ring
              _ ≤ _ := mul_le_mul_left hmean _
          · refine le_add_left (le_of_eq ?_)
            simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

theorem goodW_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) y
      (fun _ _ => 0) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have h := goodO_pure parameter data w b0 Fail Qtot Lmax tg initial model hw L forgery verified y budget s P Ms d R
    hprep hP hM hD hC
  rw [mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul] at h
  rw [mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul]
  exact mul_le_mul_right h _

/-- A lifted hash computation of at most `n` queries, all paid, from a level `y ≥ n`. -/
theorem goodW_liftHash (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome) (E : α → ℕ → PayFn)
    (hE : ∀ a y, PayInv tg (E a y))
    (h : ∀ a y, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next a) y (E a y)) :
    ∀ n y, HashBound computation n → n ≤ y →
      GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
        ((liftM computation : OracleComp CostSpec α) >>= next) y
        (payHash model (weightRate tg initial) computation E y) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n y _ _
      simpa only [liftM_pure, pure_bind, payHash_pure] using h value y
  | query_bind query rest ih =>
      intro n y hn hy
      rw [hashBound_query_bind] at hn
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [payHash_query_bind, liftM_bind, bind_assoc]
      simp only [Nat.add_sub_cancel]
      exact goodW_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L
        query _ y' _ (fun v => payInv_payHash tg model _ (rateInv_weightRate tg initial) (rest v) E hE y')
        fun v => ih v (n - 1) y' (hn.2 v) (by omega)

/-- A signing call keeps the level: the signer pays nothing. -/
theorem goodW_sign (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (E : Option Signature → PayFn)
    (h : ∀ r, GoodW parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r) y (E r)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (signCostSource parameter data m >>= next) y
      (paySign tg initial model parameter data m E) := by
  intro budget s P Ms d R hprep hP hM hD hC
  set sign := signCostSource parameter data m with hsign
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => E r (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y o1 with hcanonR
  have hpoint : ∀ o1 ∈ support (interp tg initial model sign budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ y) + b0 * cont o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        have h0 : finalValue parameter data tg initial R ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        rw [h0, mul_zero]
        exact bot_le
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        obtain ⟨hprep', hP', hM', hD', hC', _⟩ := sign_paramsS_own tg initial model Fail Qtot hparse (hfail m)
          budget y s P Ms d R hprep hP hM hD L hm hC o1 ho1 r hres
        have hIH := h r (budget - traceCost o1.1.2.2.1) o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO tg initial model parameter data w b0 Fail m hparse (hfail m) hw
          budget y s P Ms L d R hprep hP hM hD o1 ho1 r hres (le_refl y)
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length y ≤
            lam Lmax ℓ y := by
          refine lam_mono ?_ le_rfl
          unfold livePairs
          rw [List.filter_append]
          have hnew : (newPairs parameter data m s o1.2).filter
              (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
            refine List.filter_eq_nil_iff.2 fun q hq => ?_
            obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
            simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
            exact fun _ => hqm
          rw [hnew, List.nil_append]
          refine (List.Sublist.length_le ?_)
          refine List.monotone_filter_right _ fun q hq => ?_
          simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
          exact hq.1
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalValue parameter data tg initial R
              ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
            finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := by
          intro o2
          unfold finalValue
          simp only [List.append_assoc]
        simp only [heq]
        refine le_trans hIH (add_le_add (mul_le_mul' le_rfl ?_) ?_)
        · unfold potO
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, le_refl]
  have hflag : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 ≤
      paySign tg initial model parameter data m E budget s := le_rfl
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] *
        (weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ y) + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model sign budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [prEvent_eq_zero_of_not_mem_support _ ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (weight tg initial o1.2 * canonR o1) +
          ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (weight tg initial o1.2 * lam Lmax ℓ y) +
          b0 * ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        unfold potO
        rw [mul_add]
        exact add_le_add (add_le_add
          (sign_expectW tg initial model parameter data w b0 Fail m hparse hkind budget y s P Ms L hm d hP hM)
          (interp_weight_constW tg initial model (s := s) sign budget _)) (mul_le_mul_right hflag _)

/-- The final verification: at most `vh` paid queries, from a level `y ≥ vh`. -/
theorem goodW_finish (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (L : QueryLog SigningSpec)
    (forgery : SignedMessage) (vh y : ℕ)
    (hverify : HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message
      forgery.signature) vh) (hy : vh ≤ y) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (finishGame parameter data L forgery) y
      (payHash model (weightRate tg initial) (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
        forgery.message forgery.signature) (fun _ _ _ _ => 0) y) := by
  unfold finishGame
  exact goodW_liftHash parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L _ _ _
    (fun _ _ => payInv_zero tg)
    (fun v y' => goodW_pure parameter data w b0 Fail Qtot Lmax tg initial model hfair.le_one L forgery v y')
    vh y hverify hy

/-- The weighted potential at the level `y ≥ a + vh` pays the game of an adversary that never repeats a message
and itself makes at most `a` hash queries (`vh` bounds the queries of the verification): the payments are those
of the paid queries, at the weighted rate. -/
theorem goodW_advProg (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (vh : ℕ)
    (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
      forgery.message forgery.signature) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      NoRepeat M (L.map Sigma.fst) → OwnBound M a → a + vh ≤ y →
        GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (advProg parameter data M L) y
          (payAdv tg initial model (weightRate tg initial) parameter data
            (fun forgery : SignedMessage => Concrete.verify (⟨data.root, parameter⟩ : PublicKey)
              forgery.message forgery.signature) M y) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ _ hy
      rw [advProg_pure, payAdv_pure]
      exact goodW_finish parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L
        forgery vh y (hverify forgery) (by omega)
  | query_bind input next ih =>
      intro L a y hnr hown hy
      rcases input with (draw | bytes) | message
      · rw [advProg_draw, payAdv_draw]
        exact goodW_draw parameter data w b0 Fail Qtot Lmax tg initial model L draw _ y _
          fun v => ih v L a y (hnr v) ((ownBound_draw draw next a).1 hown v) hy
      · rw [advProg_hash, payAdv_hash]
        obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact goodW_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ
          L bytes _ y' _
          (fun v => payInv_payAdv tg initial model _ (rateInv_weightRate tg initial) parameter data _ (next v) y')
          fun v => ih v L (a - 1) y' (hnr v) (hrest v) (by omega)
      · rw [advProg_sign, payAdv_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodW_sign parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hfail hfair.le_one
          message L hm _ y _ fun r => ih r _ a y ?_ ((ownBound_sign message next a).1 hown r) hy
        rw [List.map_append]
        exact hrest r

end GoodW

end leanSphincs.Security.ForsPotential
