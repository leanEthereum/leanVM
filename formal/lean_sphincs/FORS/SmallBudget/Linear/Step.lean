module

public import FORS.Scheme.RandomOracle
public import FORS.CoverPotential.GenericWitness
public import FORS.ScanSigner.Scan
public import FORS.LazyRun.ExposedUniform

-- FORS/CoverPotential/OneCoinH.lean
section

@[expose] public section

/-! The one-coin potential (`GoodO`) for programs over the honest-reading cost interface
(`CostSpecH`), the signer honest (`advProgH`). The adversary's steps are those of `GoodO`. A
signing call runs `signCostSourceH`, the honest form of the charged signer (`signCostSourceH_eq`):
its runs project onto those of the charged signer at a budget it never exhausts
(`tsum_interp_toHonest`, `mem_support_interp_toHonest`) and spend no budget
(`interp_toHonest_quiet`), so the charged signing bounds transfer, their budgets decoupled
(`sign_pointO2`, `sign_expectO2`). Honest reads may cache digest blocks of the signed message for
free, so the count invariant is kept for the live messages only (`CountInvL`), which is all the
potential reads. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  FORS.Base.Domination

attribute [local instance] Classical.propDecidable

/-! ### The count invariant of the live messages -/

section CountL

variable (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ)

/-- `CountInv` for the messages not signed yet. -/
def CountInvL (L : QueryLog SigningSpec) (s : State) (budget : ℕ) : Prop :=
  ∀ m : Message, MsgLive L m → cachedCount parameter data m s + budget ≤ Qtot

theorem countInvL_of_countInv {L : QueryLog SigningSpec} {s : State} {budget : ℕ}
    (h : CountInv parameter data Qtot s budget) : CountInvL parameter data Qtot L s budget := fun m _ => h m

/-- `CountInv` holds for a total above the number of randomizers. -/
theorem countInv_card (s : State) (budget : ℕ) :
    CountInv parameter data (Fintype.card Randomness + budget) s budget := fun m => by
  have h : cachedCount parameter data m s ≤ Fintype.card Randomness :=
    (Finset.card_filter_le _ _).trans (Finset.card_univ.le)
  omega

/-- A signing run on `m` keeps the count invariant of the other live messages. -/
theorem countInvL_sign {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    {L : QueryLog SigningSpec} {s : State} {budget B : ℕ} {m : Message} (r : Option Signature)
    (hC : CountInvL parameter data Qtot L s budget) (o : Run HashInput Coordinate (Option Signature) × State)
    (ho : o ∈ support (interp tg initial model (signCostSource parameter data m) B s)) :
    CountInvL parameter data Qtot (L ++ [⟨m, r⟩]) o.2 budget := by
  intro m' hm'
  have hne : m' ≠ m := fun he => hm' ⟨m, r⟩ (List.mem_append_right _ (List.mem_singleton_self _)) he.symm
  have hkeep : cachedCount parameter data m' o.2 = cachedCount parameter data m' s := by
    unfold cachedCount
    refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
    exact Iff.of_eq (congrArg (· ≠ none) (other_message_keptS tg initial model B s o ho (m', ρ) hne firstCall))
  have := hC m' fun e he => hm' e (List.mem_append_left _ he)
  omega

end CountL

/-! ### Signing outcomes with the same result and state -/

section Congr

variable {parameter : PublicParameter} {data : PublicData} {w b0 : ℝ≥0∞} {Fail : Finset (Fin (2 ^ subtreeHeight))}
  {m : Message} {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec} {d : Multiset View}

theorem discAfter_congr {o o' : Run HashInput Coordinate (Option Signature) × State} (h1 : o.1.1 = o'.1.1)
    (h2 : o.2 = o'.2) : discAfter parameter data m s d o = discAfter parameter data m s d o' := by
  obtain ⟨⟨a, b, c, e⟩, st⟩ := o
  obtain ⟨⟨a', b', c', e'⟩, st'⟩ := o'
  simp only at h1 h2
  subst h1 h2
  rfl

theorem canonO_congr {o o' : Run HashInput Coordinate (Option Signature) × State} (h1 : o.1.1 = o'.1.1)
    (h2 : o.2 = o'.2) {n k : ℕ} :
    canonO parameter data w b0 Fail m s P Ms L d n k o = canonO parameter data w b0 Fail m s P Ms L d n k o' := by
  obtain ⟨⟨a, b, c, e⟩, st⟩ := o
  obtain ⟨⟨a', b', c', e'⟩, st'⟩ := o'
  simp only at h1 h2
  subst h1 h2
  rfl

end Congr

/-! ### Presampling the other calls of a pair, with honest reads -/

section PresampleFamilyH

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- `interp_presample_fresh_le` with honest reads. -/
theorem interp_presample_fresh_leF (x : HashInput) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp CostSpecH α) (budget : ℕ) (state : State) (hx : state.cache x = none)
    (F : Run HashInput Coordinate α × State → ℝ≥0∞)
    (hF : ∀ out (v : HashOutput), out.2.cache x = none → F out ≤ F (out.1, out.2.store x v)) :
    ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out ≤
      (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model
        computation budget (state.store x v))}[z = out] * F out := by
  refine le_trans (interp_presample_le tg initial model x hk computation budget state F fun out s hs => ?_) ?_
  · cases hc : out.2.cache x with
    | some w =>
        rw [presample_cached x out.2 w hc, support_pure, Set.mem_singleton_iff] at hs
        rw [hs]
    | none =>
        rw [presample_fresh x out.2 hc, support_map] at hs
        obtain ⟨v, _, rfl⟩ := hs
        exact hF out v hc
  · rw [presample_fresh x state hx, OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

/-- `interp_presampleAll_le` with honest reads. -/
theorem interp_presampleAll_leF {α : Type} (computation : OracleComp CostSpecH α) (budget : ℕ)
    (F : Run HashInput Coordinate α × State → ℝ≥0∞) :
    ∀ {n : ℕ} (x : Fin n → HashInput), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      (∀ out (i : Fin n) (v : HashOutput), out.2.cache (x i) = none →
        F out ≤ F (out.1, out.2.store (x i) v)) →
      ∀ state : State, (∀ i, state.cache (x i) = none) →
        ∑' out, Pr{let z ← interp tg initial model computation budget state}[z = out] * F out ≤
          ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → HashOutput,
            ∑' out, Pr{let z ← interp tg initial model computation budget (storeAll x u state)}[z = out] * F out
  | 0, _, _, _, _, _, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, hF, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      refine le_trans (interp_presample_fresh_leF tg initial model (x 0) (hk 0) computation budget state
        (hfresh 0) F fun out v hc => hF out 0 v hc) ?_
      have hrest : ∀ v, ∑' out, Pr{let z ← (interp tg initial model computation budget
            (state.store (x 0) v))}[z = out] * F out ≤
          ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → HashOutput, ∑' out,
            Pr{let z ← (interp tg initial model computation budget
              (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out := fun v =>
        interp_presampleAll_leF computation budget F (Fin.tail x) hxt (fun i => hk i.succ)
          (fun out i v' hc => hF out i.succ v' hc) _ fun i => by
            show (state.store (x 0) v).cache (x i.succ) = none
            rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
            exact hfresh i.succ
      calc (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model
              computation budget (state.store (x 0) v))}[z = out] * F out
          ≤ (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ *
              ∑ w : Fin n → HashOutput, ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll (Fin.tail x) w (state.store (x 0) v)))}[z = out] * F out) := by
            gcongr with v
            exact hrest v
        _ = ((Fintype.card HashOutput : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → HashOutput,
              ∑' out, Pr{let z ← (interp tg initial model computation budget
                (storeAll x (Fin.cons v w) state))}[z = out] * F out := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            refine congrArg (fun z : ℝ≥0∞ => ((Fintype.card HashOutput : ℝ≥0∞) ^ (n + 1))⁻¹ * z) ?_
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => HashOutput) _ _ fun _ => rfl

/-- `interp_presample_new` with honest reads. -/
theorem interp_presample_newF {α : Type} {n : ℕ} (x : Fin n → HashInput) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (next : HashOutput → OracleComp CostSpecH α)
    (budget : ℕ) (state : State) (hfresh : ∀ i, state.cache (x i) = none)
    (F : Run HashInput Coordinate α × State → ℝ≥0∞)
    (hF : ∀ out (i : Fin n) (v : HashOutput), out.2.cache (x i) = none →
      F out ≤ F (out.1, out.2.store (x i) v)) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← interp tg initial model (next v) budget (state.store (x c) v)}[z = out] * F out ≤
      ((Fintype.card HashOutput : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → HashOutput,
        ∑' out, Pr{let z ← interp tg initial model (next (u c)) budget (storeAll x u state)}[z = out] * F out := by
  obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (mm + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (mm + 1) → HashInput := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
        (state.store (x c) v))}[z = out] * F out ≤
      ((Fintype.card HashOutput : ℝ≥0∞) ^ mm)⁻¹ * ∑ w : Fin mm → HashOutput, ∑' out,
        Pr{let z ← interp tg initial model (next v) budget (storeAll x' (Fin.cons v w) state)}[z = out] * F out := by
    intro v
    rw [← hx'0]
    exact interp_presampleAll_leF tg initial model (next v) budget F (Fin.tail x') hxt
      (fun i => hk _) (fun out i v' hc => hF out (σ i.succ) v' hc) _ fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (state.store (x c) v))}[z = out] * F out
      ≤ (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card HashOutput : ℝ≥0∞) ^ mm)⁻¹ *
          ∑ w : Fin mm → HashOutput, ∑' out, Pr{let z ← (interp tg initial model (next v) budget
            (storeAll x' (Fin.cons v w) state))}[z = out] * F out) := by
        gcongr with v
        exact hrest v
    _ = ((Fintype.card HashOutput : ℝ≥0∞) ^ (mm + 1))⁻¹ * ∑ v, ∑ w : Fin mm → HashOutput,
          ∑' out, Pr{let z ← (interp tg initial model (next v) budget
            (storeAll x' (Fin.cons v w) state))}[z = out] * F out := by
        rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
          (Or.inl (ENNReal.natCast_ne_top _))]
    _ = ((Fintype.card HashOutput : ℝ≥0∞) ^ (mm + 1))⁻¹ * ∑ u' : Fin (mm + 1) → HashOutput,
          ∑' out, Pr{let z ← interp tg initial model (next (u' 0)) budget (storeAll x' u' state)}[z = out] * F out := by
        refine congrArg (fun z : ℝ≥0∞ => ((Fintype.card HashOutput : ℝ≥0∞) ^ (mm + 1))⁻¹ * z) ?_
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv fun _ => HashOutput) _ _ fun _ => rfl
    _ = _ := by
        refine congrArg (fun z : ℝ≥0∞ => ((Fintype.card HashOutput : ℝ≥0∞) ^ (mm + 1))⁻¹ * z) ?_
        refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl HashOutput)) _ _ fun u' => ?_
        have hu : (σ.arrowCongr (Equiv.refl HashOutput)) u' ∘ σ = u' := by
          funext i
          simp [Equiv.arrowCongr_apply, hσ, Equiv.swap_apply_self]
        conv_lhs => rw [← hu]
        rw [storeAll_perm x hx _ σ state]
        congr 3

end PresampleFamilyH

/-! ### One ordinary query with honest reads -/

section OrdinaryH

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData)

theorem finalValue_ordinary (R : List Coordinate) (x : HashInput)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ) (hb : 1 ≤ budget) (s : State) :
    ∑' out, Pr{let y ← interp tg initial model (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) budget s}[y = out] *
        finalValue parameter data tg initial R out =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - 1) r.2}[x = out] *
          finalValue parameter data tg initial R out := by
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  rfl

theorem flagged_ordinary (x : HashInput) (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) :
    expectedFlagged tg initial model (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) budget s =
      (pays (H := HashInput) tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) +
        ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
          expectedFlagged tg initial model (next r.1) (budget - 1) r.2 := by
  unfold expectedFlagged
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul, flaggedCount_append, flaggedCount_touch, Nat.cast_add, mul_add,
    tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

end OrdinaryH

/-! ### Paid programs with the honest signer -/

section GoodOH

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value is paid by the potential and the baseline payments. -/
def GoodOH (L : QueryLog SigningSpec) (prog : OracleComp CostSpecH HiddenBridge.Outcome) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvL parameter data Qtot L s budget →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * finalValue parameter data tg initial R out ≤
        potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * expectedFlagged tg initial model prog budget s

/-- The final value is at most one in the mean. -/
theorem final_le_one (prog : OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ) (s : State) (R : List Coordinate) :
    ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * finalValue parameter data tg initial R out ≤ 1 := by
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * 1 := by
        refine tsum_le_tsum fun out => mul_le_mul_right ?_ _
        unfold finalValue
        cases out.1.1 with
        | none => exact zero_le_one
        | some outcome =>
            simp only [Option.elim]
            split_ifs
            · exact le_rfl
            · exact zero_le_one
    _ ≤ 1 := by simp only [mul_one]; exact (OracleComp.tsum_prEvent_le_one _)

theorem goodOH_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpecH.query (.inl (.inl draw))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  unfold expectedFlagged
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * expectedFlagged tg initial model (next v) budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hC) _
    _ ≤ _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        unfold expectedFlagged
        simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- A new pair: one of its blocks is read fresh, and the others are presampled. -/
theorem new_pair_boundO {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (next v))
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInvL parameter data Qtot L s budget) (p : Pair) (c : DigestCall)
    (hkind : ∀ call, tg.kind (pblk parameter data p call) = .none)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← (interp tg initial model (next v) (budget - 1)
          (s.store (pblk parameter data p c) v))}[z = out] * finalValue parameter data tg initial R out ≤
      potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
        b0 * ((if Realized tg initial s then 0 else 1) +
          ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
            expectedFlagged tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v)) := by
  set n := signatureLimit - L.length with hn
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  -- the final value only grows when a block of the pair is presampled
  have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
      (v : HashOutput), out.2.cache (pblk parameter data p i) = none →
      finalValue parameter data tg initial R out ≤
        finalValue parameter data tg initial R (out.1, out.2.store (pblk parameter data p i) v) := by
    intro out i v hc
    have hgrow := (extends_store out.2 (pblk parameter data p i) v hc).1
    unfold finalValue
    cases out.1.1 with
    | none => exact le_rfl
    | some outcome =>
        simp only [Option.elim]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
            h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind i)).1 hreal)⟩ h2
        · exact bot_le
        · exact le_rfl
  have hpre : ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← (interp tg initial model (next v) (budget - 1)
          (s.store (pblk parameter data p c) v))}[z = out] * finalValue parameter data tg initial R out ≤
      pairE (fun u => ∑' out, Pr{let z ← (interp tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u))}[z = out] * finalValue parameter data tg initial R out) := by
    rw [pairE_eq_sum]
    exact interp_presample_newF tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) hkind c next (budget - 1) s hfresh _ hFmono
  have hcount : pairE (fun u => expectedFlagged tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u)) =
      ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        expectedFlagged tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v) := by
    rw [pairE_eq_sum]
    unfold expectedFlagged
    exact (interp_presample_new_eq tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) hkind c next (budget - 1) s hfresh
      fun run => (flaggedCount tg run.2.2.2 : ℝ≥0∞)).symm
  by_cases hcap : 1 ≤ lam Lmax ℓ budget
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] * 1 :=
          tsum_le_tsum fun v => mul_le_mul_right
            (final_le_one parameter data tg initial model (next v) (budget - 1) _ R) _
      _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
      _ ≤ lam Lmax ℓ budget := hcap
      _ ≤ _ := le_trans le_add_self le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) budget)
  have hrate : MsgLive L p.1 → Rate parameter data w s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := hC p.1 hlive; omega) (le_trans (landedCount_le hP L hlive) hlen)
  have hC2 : ∀ a, CountInvL parameter data Qtot L (withPair parameter data s p a) (budget - 1) := by
    intro a m hm
    have h1 := count_withPair (parameter := parameter) (data := data) m s p a
    have h2 := hC m hm
    omega
  have hone : ∀ u, ∑' out, Pr{let x ← (interp tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u))}[x = out] * finalValue parameter data tg initial R out ≤
      potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
          (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1) +
        b0 * expectedFlagged tg initial model (next (u c)) (budget - 1) (withPair parameter data s p u) := fun u =>
    h (u c) (budget - 1) _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (hC2 u)
  -- the cap term keeps its mean
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair parameter P p u)).length (budget - 1)) ≤
      lam Lmax ℓ budget := by
    have h := pairE_lam_addPair parameter Lmax (budget - 1) L P p
    rwa [Nat.sub_add_cancel hb] at h
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold potO
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hr : Realized tg initial s ∨ signatureLimit < L.length
  · refine le_of_eq_of_le (b := 0) ?_ bot_le
    unfold pairE
    refine tsum_eq_zero_iff.2 fun u => ?_
    have hr' : Realized tg initial (withPair parameter data s p u) ∨ signatureLimit < L.length :=
      hr.imp (realized_of_extends tg initial (extends_withPair hP hp0 u)) id
    simp only [ite_eq_left hr', mul_zero]
  · have hreal : ¬Realized tg initial s := fun h' => hr (Or.inl h')
    rw [ite_eq_right hreal, mul_one, ite_eq_right hr]
    have hcore : coreO parameter data w b0 Fail s P Ms L d n budget =
        coreO parameter data w b0 Fail s P Ms L d n (budget - 1 + 1) := by rw [Nat.sub_add_cancel hb]
    rw [hcore]
    refine le_trans ?_ (coreO_newPair w b0 Fail hfair.le_one hP hM hp0 L hrate d n (budget - 1))
    refine pairE_mono fun u => ?_
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- **One ordinary query.** -/
theorem goodOH_ordinary (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) (x : HashInput)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort]
    exact bot_le
  rw [finalValue_ordinary tg initial model parameter data R x next budget hb s,
    flagged_ordinary tg initial model x next budget hb s]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    have hpay : (pays (H := HashInput) tg initial s (.inl (.inr (.inl (pblk parameter data p c)))) : ℝ≥0∞) =
        if Realized tg initial s then 0 else 1 := by
      by_cases hr : Realized tg initial s <;> simp [pays, hdigest p c, hr]
    rw [hpay]
    exact new_pair_boundO parameter data w b0 Fail Qtot Lmax tg initial model hfair hQ L next h budget hb s P Ms d R
      hprep hP hM hD hC p c (hkind p) hp0
  · calc _ ≤ ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
          (potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
            b0 * expectedFlagged tg initial model (next r.1) (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            have hcnt : CountInvL parameter data Qtot L r.2 (budget - 1) := by
              intro m hm
              have h1 : cachedCount parameter data m r.2 ≤ cachedCount parameter data m s + 1 := by
                rw [cachedCount_eq, cachedCount_eq]
                exact costStep_card_le model _ (.inl (.inr (.inl x))) s r (by rw [costStep_ordinary]; exact hr)
              have h2 := hC m hm
              omega
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD hcnt) (add_le_add ?_ le_rfl)
            exact potO_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
              (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.sub_le _ _)
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ ≤ _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
          refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) ?_
          refine le_add_left (le_of_eq ?_)
          simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- **Leaf.** A FORS cover with no decided hit is paid by the potential. -/
theorem goodOH_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : Forgery) (verified : Bool) :
    GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) := by
  intro budget s P Ms d R hprep hP hM hD _
  have h := goodO_pure parameter data w b0 Fail (Fintype.card Randomness + budget) Lmax tg initial model hw L
    forgery verified budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget)
  have hflag : expectedFlagged tg initial model (pure (forgery, L, verified) : OracleComp CostSpec _) budget s = 0 := by
    unfold expectedFlagged
    rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
    simp [flaggedCount]
  rw [hflag, mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul] at h
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  exact h.trans le_self_add

/-- Hash computations lifted onto the raw summand are sequences of ordinary queries. -/
theorem goodOH_liftRaw (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) {α : Type}
    (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ a, GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (next a)) :
    GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L
      (simulateQ (fun q => liftM (CostSpecH.query (.inl (.inr (.inl q)))) :
        QueryImpl HashSpec (OracleComp CostSpecH)) computation >>= next) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, pure_bind] using h value
  | query_bind query rest ih =>
      rw [simulateQ_bind, simulateQ_spec_query, bind_assoc]
      exact goodOH_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L query _ ih

/-- **One honest signing call** on a message that was never signed before: the charged bounds
through the coupling of the honest signer with the charged one. -/
theorem goodOH_signH (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ r, GoodOH parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodOH parameter data w b0 Fail Qtot Lmax tg initial model L (signCostSourceH parameter data m >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have hsignEq := signCostSourceH_eq parameter data m
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => expectedFlagged tg initial model (next r) (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) budget o1 with hcanonR
  have hproj : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
      canonR o1 = canonR ((o1.1.1, o1.1.2.1, [], []), o1.2) := fun o1 => by
    simp only [hcanonR, canonO_congr (o := o1) (o' := ((o1.1.1, o1.1.2.1, [], []), o1.2)) rfl rfl]
  obtain ⟨B, hB, hsum⟩ := tsum_interp_toHonest tg initial model (signCostSource parameter data m)
    (fun p => canonR ((p.1.1, p.1.2, [], []), p.2)) budget s
  have hpoint : ∀ o1 ∈ support (interp tg initial model (signCostSourceH parameter data m) budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] * finalValue parameter data tg initial R out ≤
        canonR o1 + lam Lmax ℓ budget + b0 * cont o1 := by
    intro o1 ho1
    rw [hsignEq] at ho1
    obtain ⟨htr, -⟩ := interp_toHonest_quiet tg initial model _ budget s o1 ho1
    have hbud : budget - traceCost o1.1.2.2.1 = budget := by rw [htr]; simp [traceCost]
    obtain ⟨o1', ho1', hpr⟩ := mem_support_interp_toHonest tg initial model _ B hB budget s o1 ho1
    have h11 : o1'.1.1 = o1.1.1 := congrArg (fun p => p.1.1) hpr
    have h121 : o1'.1.2.1 = o1.1.2.1 := congrArg (fun p => p.1.2) hpr
    have h2 : o1'.2 = o1.2 := congrArg (fun p => p.2) hpr
    cases hres : o1.1.1 with
    | none =>
        rw [interpThenH_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        exact bot_le
    | some r =>
        rw [interpThenH_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul, hbud]
        have hres' : o1'.1.1 = some r := h11.trans hres
        have hdisc : discAfter parameter data m s d o1' = discAfter parameter data m s d o1 :=
          discAfter_congr h11 h2
        obtain ⟨hprep', hP', hM', hD', -, -⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + B)
          hparse (hfail m) B s P Ms d R hprep hP hM hD (countInv_card parameter data s B) o1' ho1' r hres'
        rw [h2] at hprep' hP' hM'
        rw [h121, hdisc] at hD'
        have hC' : CountInvL parameter data Qtot (L ++ [⟨m, r⟩]) o1.2 budget :=
          h2 ▸ countInvL_sign parameter data Qtot tg initial model r hC o1' ho1'
        have hIH := h r budget o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO2 tg initial model parameter data w b0 Fail (Fintype.card Randomness + B) m hparse
          (hfail m) hw B budget s P Ms L d R hprep hP hM hD (countInv_card parameter data s B) o1' ho1' r hres'
          (le_refl budget)
        rw [h2, hdisc, canonO_congr h11 h2] at hpot
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length
            budget ≤ lam Lmax ℓ budget :=
          lam_mono livePairs_sign_length_le le_rfl
        simp only [finalValue_append]
        refine le_trans hIH (add_le_add ?_ ?_)
        · unfold potO
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, hbud, le_refl]
  have hflag : ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
      cont o1 ≤ expectedFlagged tg initial model (signCostSourceH parameter data m >>= next) budget s := by
    unfold expectedFlagged
    rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
    refine tsum_le_tsum fun o1 => mul_le_mul_right ?_ _
    cases hres : o1.1.1 with
    | none => simp only [hcont, hres, Option.elim]; exact bot_le
    | some r =>
        simp only [hcont, hres, Option.elim]
        rw [interpThenH_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        unfold expectedFlagged
        refine tsum_le_tsum fun o2 => mul_le_mul_right ?_ _
        simp only [flaggedCount_append, Nat.cast_add]
        exact le_add_self
  have hcanon : ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
      canonR o1 ≤
      (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget) := by
    calc _ = ∑' o1, Pr{let x ← (interp tg initial model (simulateQ toHonest (signCostSource parameter data m))
            budget s)}[x = o1] * canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2) := by
          rw [hsignEq]
          exact tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x = o1] *
            canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2) := hsum
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x = o1] * canonR o1 :=
          tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ ≤ _ := sign_expectO2 tg initial model parameter data w b0 Fail m hparse hkind B budget s P Ms L hm d hM
          (pairInv_of_pinv hP m)
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
        (canonR o1 + lam Lmax ℓ budget + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model (signCostSourceH parameter data m) budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] * canonR o1 +
          (∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1]) *
            lam Lmax ℓ budget +
          b0 * ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
            cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        unfold potO
        exact add_le_add (add_le_add hcanon (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)))
          (mul_le_mul_right hflag _)

end GoodOH

section InductionH

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem goodOH_finish (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) (forgery : Forgery) :
    GoodOH parameter data wbar b0 Fail Qtot Lmax tg initial model L (finishGameH parameter data L forgery) := by
  unfold finishGameH
  exact goodOH_liftRaw parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L _ _
    fun v => goodOH_pure parameter data wbar b0 Fail Qtot Lmax tg initial model hfair.le_one L forgery v

/-- **The one-coin potential of the scan signer through any adversary that never repeats a
message**, the signer honest. -/
theorem goodOH_advProgH (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodOH parameter data wbar b0 Fail Qtot Lmax tg initial model L (advProgH parameter data M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L _
      rw [advProgH_pure]
      exact goodOH_finish parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L forgery
  | query_bind input next ih =>
      intro L hnr
      rcases input with (draw | bytes) | message
      · rw [advProgH_draw]
        exact goodOH_draw parameter data wbar b0 Fail Qtot Lmax tg initial model L draw _ fun v => ih v L (hnr v)
      · rw [advProgH_hash]
        exact goodOH_ordinary parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L
          bytes _ fun v => ih v L (hnr v)
      · rw [advProgH_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodOH_signH parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hkind hfail hfair.le_one
          message L hm _ fun r => ih r _ ?_
        rw [List.map_append]
        exact hrest r

end InductionH

end FORS.Security.ForsPotential
end

end

-- FORS/CoverPotential/StartValue.lean
section

@[expose] public section

/-! The one-coin excess forecast of a new pair at the start of the run (`startExcessO`), which is
the start value of the future-pair term of the one-coin FORS potential. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal FORS.Base.Domination

attribute [local instance] Classical.propDecidable

section TotalO

open HiddenBridge Completeness SeedModel _root_.FORS.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The one-coin excess forecast of a new pair at the start of the run. -/
noncomputable def startExcessO (wbar b0 : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (excess b0) signatureLimit I 0) k []

theorem hValueO_start (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞) (s : State) (k : ℕ) :
    hValueO parameter data wbar b0 s [] [] 0 signatureLimit k = startExcessO wbar b0 k := rfl

/-- At the start no digest block is cached: the empty list of touched messages is valid. -/
theorem start_minv (parameter : PublicParameter) (data : PublicData)
    (initial : HiddenOutside.Cache HashInput HashOutput)
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (known : Knowledge Coordinate) : MInv parameter data (DebtState.start initial known) [] :=
  ⟨List.nodup_nil, fun m ρ h => absurd (hclean (m, ρ) firstCall) h⟩

/-- **The potential at the start of the run**: the excess forecasts of the future pairs, the failing
indices, and the cap term of the landed pairs. -/
theorem potO_start_le (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (Lmax : ℕ) (s : State) (k : ℕ) :
    potO parameter data wbar b0 Fail tg initial Lmax s [] [] [] 0 k ≤
      (k * (startExcessO wbar b0 k + failMass Fail) + signatureLimit * failMass Fail) + lam Lmax 0 k := by
  unfold potO
  refine add_le_add ?_ (le_of_eq rfl)
  split_ifs
  · exact bot_le
  · unfold coreO
    simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
    rw [hValueO_start]

end TotalO

end FORS.Security.ForsPotential
end

end

-- FORS/LargeBudget/WeightedPotential.lean
section

@[expose] public section

/-! The one-coin FORS potential of the scan signer weighted by the survival weight. The final value
of a run counts a FORS cover with weight `w_end`; a new message/randomizer pair costs the baseline
times the current weight; ordinary queries and signing calls do not raise `w * pot` in expectation,
since the potential only depends on the views of the message-digest blocks, whose reads keep the
weight, and the weight is a supermartingale of the run. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  FORS.Base.Domination Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

/-! ### Signing a message for the first time, weighted -/

section SignScanW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (m : Message)

/-- The weighted mass of a constant. -/
theorem interp_weight_constW {s : State} {α : Type} (computation : OracleComp CostSpec α) (budget : ℕ) (c : ℝ≥0∞) :
    ∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * (weight tg initial out.2 * c) ≤
      weight tg initial s * c := by
  calc _ = (∑' out, Pr{let x ← interp tg initial model computation budget s}[x = out] * weight tg initial out.2) * c := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun out => by ring
    _ ≤ _ := mul_le_mul_left (interp_weight_leW tg initial model computation budget s) _

/-- The weighted upper value of a signing call is at most the initial weight times the base value
plus the averaged walks of the message. -/
theorem upper_scanW (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (X : Multiset View → ℝ≥0∞) (s : State) (hinv : PairInv parameter data m s) (d : Multiset View)
    (excl : Pair → Prop) (budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 *
          (X d + (freshNewWeight parameter data m s (fun v => X (d + {v}) - X d) out +
            outWeight parameter data m s 0 (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d) out))) ≤
      weight tg initial s *
        (X d + (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ∑ start, walk (nextRand (data.steps m)) landing (stOf parameter data m s)
          (poolValue parameter data m s (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d))
          (freshAvg Finset.univ (fun v => X (d + {v}) - X d)) 0 digestAttemptLimit start) := by
  set gf : View → ℝ≥0∞ := fun v => X (d + {v}) - X d with hgf
  set gp : Randomness → View → ℝ≥0∞ := fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d with hgp
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hscan : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 *
          (freshNewWeight parameter data m s gf out + outWeight parameter data m s 0 gp out)) ≤
      weight tg initial s * (c * ∑ start, walk (nextRand (data.steps m)) landing (stOf parameter data m s)
        (poolValue parameter data m s gp) (freshAvg Finset.univ gf) 0 digestAttemptLimit start) := by
    unfold signCostSource
    rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
    have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = c := by
      intro ρ
      rw [SampleableType.prEvent_uniformSample_eq_singleton]
    simp only [hpr]
    rw [ENNReal.tsum_mul_left, tsum_fintype]
    refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ =>
      loop_bound_combSW tg initial model parameter data m hparse hkind s gf gp digestAttemptLimit
        (by unfold digestAttemptLimit; norm_num) budget s start (fun _ => Or.inl rfl) hinv
        (fun _ _ _ => rfl)))
      (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_left_comm]
  rw [mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add
    (interp_weight_constW tg initial model (s := s) (signCostSource parameter data m) budget (X d)) hscan)
  rw [← tsum_add]
  exact tsum_congr fun out => by ring

/-- **One signing call, one term, weighted** (the weighted `sign_term`). Averaged over the uniform
start and the scan, the weighted upper value of a monotone function of the disclosures is at most the
initial weight times the group of the message applied to that function after one fresh slot. -/
theorem upper_expectW (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    {X : Multiset View → ℝ≥0∞} (hX : Monotone' X) (s : State)
    (hinv : PairInv parameter data m s) (d : Multiset View)
    (excl : Pair → Prop) (budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 *
          (X d + (freshNewWeight parameter data m s (fun v => X (d + {v}) - X d) out +
            outWeight parameter data m s 0 (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d) out))) ≤
      weight tg initial s *
        grpM parameter data s excl m (fun e => freshAvg Finset.univ fun v => X (e + {v})) d :=
  le_trans (upper_scanW tg initial model parameter data m hparse hkind X s hinv d excl budget)
    (mul_le_mul' le_rfl (walk_avg_le_grpM parameter data m hX s d excl))

/-- The fresh pair completed by a signing call weighs at most its fresh average, weighted. -/
theorem fresh_expectW (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none) (s : State)
    (hinv : PairInv parameter data m s) (gf : View → ℝ≥0∞) (budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 * freshNewWeight parameter data m s gf out) ≤
      weight tg initial s * freshAvg Finset.univ gf := by
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  have hstart : ∀ start : Randomness, ∑' out, Pr{let x ← (interp tg initial model
      (signCostSourceLoop parameter data m (data.step m) digestAttemptLimit start) budget s)}[x = out] *
      (weight tg initial out.2 * freshNewWeight parameter data m s gf out) ≤
      weight tg initial s * freshAvg Finset.univ gf := by
    intro start
    have h := loop_bound_combSW tg initial model parameter data m hparse hkind s gf (fun _ _ => 0)
      digestAttemptLimit (by unfold digestAttemptLimit; norm_num) budget s start (fun _ => Or.inl rfl)
      hinv (fun _ _ _ => rfl)
    refine le_trans (tsum_le_tsum fun out => mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
      (le_trans h (mul_le_mul' le_rfl ?_))
    refine walk_le landing_le_one _ (fun ρ => ?_) le_rfl bot_le _ start
    unfold poolValue
    cases pcache parameter data m s ρ <;> simp
  calc _ ≤ ∑' start, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = start] *
        (weight tg initial s * freshAvg Finset.univ gf) :=
        tsum_le_tsum fun start => mul_le_mul' le_rfl (hstart start)
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end SignScanW

section SignExpectW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞} {m : Message} {s : State} {n : ℕ}
  {d : Multiset View} {f : Multiset View → ℝ≥0∞}

/-- **A dominated term, weighted.** -/
theorem term_expectW (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (hinv : PairInv parameter data m s)
    (hf : MonoFin f) (rest : List Message) (excl : Pair → Prop) (budget k : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (weight tg initial out.2 *
          creations Finset.univ landing (fun J => upperO parameter data w m s n d f rest excl out J) k []) ≤
      weight tg initial s * creations Finset.univ landing (fun J => grpAll parameter data s excl (m :: rest)
        (virtualOnce Finset.univ w f (n + 1) J) d) k [] := by
  simp only [← mul_assoc]
  rw [creations_tsum, ← creations_const_mul]
  refine creations_mono (fun J => ?_) k []
  simp only [mul_assoc]
  have hX : Monotone' (restBase parameter data w s n f rest excl J) :=
    grpAll_mono s excl (virtualOnce_mono hf.1 n J) rest
  refine le_trans (upper_expectW tg initial model parameter data m hparse hkind hX s hinv d excl budget)
    (mul_le_mul' le_rfl (le_of_eq ?_))
  simp only [grpAll]
  refine grp_congr _ _ (fun e => ?_) d
  unfold restBase
  symm
  rw [grpAll_congr s excl (virtualOnce_succ_nil J) rest e, grpAll_freshAvg]
  congr 1
  funext v
  exact grpAll_shift s excl _ {v} rest e

end SignExpectW

section SignPointW

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- **The signing step in expectation, weighted**, for a message signed for the first time, the
signer's interpreter budget `bi` apart from the potential's budget `budget`. -/
theorem sign_expectW2 (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (bi budget : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
        (weight tg initial out.2 * (if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
          else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) budget out)) ≤
      weight tg initial s * (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget) := by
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
  have hparse' : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none :=
    fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ call => hkind (m, ρ) call
  -- the pair invariant of the state, from `PInv.first` and `PInv.all` at `(m, ρ)`
  have hinv : PairInv parameter data m s := fun ρ =>
    ⟨fun h call => hP.first (m, ρ) h call,
      fun u0 h hl call => Option.ne_none_iff_isSome.1 (hP.all (m, ρ) ⟨u0, h, hl⟩ call)⟩
  have hconst := fun c => interp_weight_constW tg initial model (s := s)
    (signCostSource parameter data m) bi c
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) ≤
      weight tg initial s * failMass Fail :=
    fresh_expectW tg initial model parameter data m hparse' hkind' s hinv _ bi
  have hT : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (weight tg initial out.2 * (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperO parameter data w m s n d (witnessFn (pview parameter data s q))
          (restMsgs m L Ms) (· = q) out J) budget []) else 0)) ≤
      weight tg initial s * candO parameter data w Fail s Ms L d (n + 1) budget q := by
    intro q _
    unfold candO
    split_ifs
    · exact hconst 1
    · unfold candValueO
      rw [termO_eq_cons hm hM]
      exact term_expectW tg initial model hparse' hkind' hinv (witness_props _) _ _ bi budget
    · exact hconst 0
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (weight tg initial out.2 * creations Finset.univ landing (fun J => upperO parameter data w m s n d (excess b0)
        (restMsgs m L Ms) (fun _ => False) out J) budget []) ≤
      weight tg initial s * hValueO parameter data w b0 s Ms L d (n + 1) budget := by
    unfold hValueO
    rw [termO_eq_cons hm hM]
    exact term_expectW tg initial model hparse' hkind' hinv (excess_props b0) _ _ bi budget
  have hLS : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
        else creations Finset.univ landing (fun J => upperO parameter data w m s n d
          (witnessFn (pview parameter data s q)) (restMsgs m L Ms) (· = q) out J) budget [])
        else 0).sum) ≤
      weight tg initial s * (P.map (candO parameter data w Fail s Ms L d (n + 1) budget)).sum := by
    simp only [← mul_assoc]
    rw [tsum_list_sum, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun q hq => by simpa only [mul_assoc] using hT q hq
  have hHC : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (weight tg initial out.2 * ((budget : ℝ≥0∞) * (creations Finset.univ landing
        (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) budget [] +
          failMass Fail))) ≤
      weight tg initial s * ((budget : ℝ≥0∞) * (hValueO parameter data w b0 s Ms L d (n + 1) budget +
        failMass Fail)) := by
    have hpt : ∀ out : Run HashInput Coordinate (Option Signature) × State,
        Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * ((budget : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) budget [] +
              failMass Fail))) =
        (budget : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) budget [])) +
        (budget : ℝ≥0∞) * (Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * failMass Fail)) := by
      intro out
      ring
    simp only [hpt, tsum_add, ENNReal.tsum_mul_left]
    calc _ ≤ (budget : ℝ≥0∞) * (weight tg initial s * hValueO parameter data w b0 s Ms L d (n + 1) budget) +
          (budget : ℝ≥0∞) * (weight tg initial s * failMass Fail) :=
          add_le_add (mul_le_mul' le_rfl hH) (mul_le_mul' le_rfl (hconst _))
      _ = _ := by ring
  have hsplit : ∀ out : Run HashInput Coordinate (Option Signature) × State,
      Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
        (weight tg initial out.2 * canonO parameter data w b0 Fail m s P Ms L d n budget out) =
      Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1
            else creations Finset.univ landing (fun J => upperO parameter data w m s n d
              (witnessFn (pview parameter data s q)) (restMsgs m L Ms) (· = q) out J) budget [])
            else 0).sum) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * ((budget : ℝ≥0∞) * (creations Finset.univ landing
            (fun J => upperO parameter data w m s n d (excess b0) (restMsgs m L Ms) (fun _ => False) out J) budget [] +
              failMass Fail))) +
        Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
          (weight tg initial out.2 * ((n : ℝ≥0∞) * failMass Fail)) := by
    intro out
    unfold canonO
    ring
  simp only [hsplit, tsum_add]
  calc _ ≤ weight tg initial s * failMass Fail +
        weight tg initial s * (P.map (candO parameter data w Fail s Ms L d (n + 1) budget)).sum +
        weight tg initial s * ((budget : ℝ≥0∞) * (hValueO parameter data w b0 s Ms L d (n + 1) budget +
          failMass Fail)) + weight tg initial s * ((n : ℝ≥0∞) * failMass Fail) :=
        add_le_add (add_le_add (add_le_add hFN hLS) hHC) (hconst _)
    _ = _ := by
        unfold coreO
        push_cast
        ring

end SignPointW

/-! ### Weighted paid programs -/

section GoodW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The potential part of a new pair, when the coin pays the rate of its message. -/
theorem new_pair_core (hw : w ≤ 1) (L : QueryLog SigningSpec)
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (hrate : MsgLive L p.1 → Rate parameter data w s p.1) :
    pairE (fun u => potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
        (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1)) ≤
      potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
        b0 * (if Realized tg initial s then 0 else 1) := by
  set n := signatureLimit - L.length with hn
  set ℓ := (livePairs L P).length with hℓ
  -- the cap term keeps its mean
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair parameter P p u)).length (budget - 1)) ≤
      lam Lmax ℓ budget := by
    have h := pairE_lam_addPair parameter Lmax (budget - 1) L P p
    rwa [Nat.sub_add_cancel hb] at h
  unfold potO
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hr : Realized tg initial s ∨ signatureLimit < L.length
  · refine le_of_eq_of_le (?_ : _ = (⊥ : ℝ≥0∞)) bot_le
    unfold pairE
    refine tsum_eq_zero_iff.2 fun u => ?_
    have hr' : Realized tg initial (withPair parameter data s p u) ∨ signatureLimit < L.length :=
      hr.imp (realized_of_extends tg initial (extends_withPair hP hp0 u)) id
    simp only [ite_eq_left hr', mul_zero]
  · have hreal : ¬Realized tg initial s := fun h' => hr (Or.inl h')
    rw [ite_eq_right hreal, mul_one, ite_eq_right hr]
    have hcore : coreO parameter data w b0 Fail s P Ms L d n budget =
        coreO parameter data w b0 Fail s P Ms L d n (budget - 1 + 1) := by rw [Nat.sub_add_cancel hb]
    rw [hcore]
    refine le_trans ?_ (coreO_newPair w b0 Fail hw hP hM hp0 L hrate d n (budget - 1))
    refine pairE_mono fun u => ?_
    split_ifs
    · exact bot_le
    · exact le_rfl

end GoodW

end FORS.Security.ForsPotential
end

end

-- FORS/LargeBudget/WeightedPotentialH.lean
section

@[expose] public section

/-! The weighted one-coin potential (`GoodW`) for programs over the honest-reading cost interface
(`CostSpecH`), the signer honest (`advProgH`). A signing call runs `signCostSourceH`, the honest form of the charged signer (`signCostSourceH_eq`):
its runs project onto those of the charged signer at a budget it never exhausts
(`tsum_interp_toHonest`, `mem_support_interp_toHonest`) and spend no budget
(`interp_toHonest_quiet`), so the charged signing bounds transfer, as in `OneCoinH`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)
variable {H : Type} [HonestInputs H D] [Fintype R]

/-! ### Presampling and the weighted payments, with honest reads -/

/-- **Presampling an untargeted input keeps the weighted payments.** The payment of a step reads the
state only through its weight, which an untargeted store leaves alone, and the rest of the run
commutes with the presample (`presample_costStep`). -/
theorem wflag_presample_eq (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ (budget : ℕ) (state : DebtState D R ι),
      ∑' s, Pr{let z ← presample x state}[z = s] * wflag tg initial model computation budget s =
        wflag tg initial model computation budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state
      simp only [wflag_pure, mul_zero, tsum_zero]
  | query_bind input next ih =>
      intro budget state
      have hw : ∀ s ∈ support (presample x state), weight tg initial s = weight tg initial state := by
        intro s hs
        cases hc : state.cache x with
        | some v =>
            rw [presample_cached x state v hc, support_pure, Set.mem_singleton_iff] at hs
            rw [hs]
        | none =>
            rw [presample_fresh x state hc, support_map] at hs
            obtain ⟨v, _, rfl⟩ := hs
            exact weight_store_untargetedW tg initial state x v hk
      have hpay : ∀ s ∈ support (presample x state),
          wpays tg initial s input = wpays tg initial state input := by
        intro s hs
        have h := hw s hs
        rcases input with (draw | (bytes | coordinate)) | (amount | honest)
        · rfl
        · simp only [wpays, h]
        · rfl
        · rfl
        · rfl
      simp only [wflag_query_bind]
      split_ifs with hcost
      · set K : (SourceCostSpec D R ι H).Range input × DebtState D R ι → ℝ≥0∞ := fun r =>
          wpays tg initial state input +
            wflag tg initial model (next r.1) (budget - sourceCost input) r.2 with hK
        have hleft : ∑' s, Pr{let z ← presample x state}[z = s] *
            ∑' r, Pr{let z ← costStep model input s}[z = r] *
              (wpays tg initial s input +
                wflag tg initial model (next r.1) (budget - sourceCost input) r.2) =
            ∑' s, Pr{let z ← presample x state}[z = s] * ∑' r, Pr{let z ← costStep model input s}[z = r] * K r := by
          refine tsum_congr fun s => ?_
          by_cases hs : s ∈ support (presample x state)
          · rw [hpay s hs]
          · rw [prEvent_eq_zero_of_not_mem_support _ hs, zero_mul, zero_mul]
        have hcomm := presample_costStep model x input state (fun r => (pure r : ProbComp _))
        simp only [bind_pure] at hcomm
        rw [hleft, ← OracleComp.tsum_prEvent_bind_mul]
        calc ∑' r, Pr{let z ← presample x state >>= fun s => costStep model input s}[z = r] * K r
            = ∑' r, Pr{let z ← (costStep model input state >>= fun r =>
                presample x r.2 >>= fun s => (pure (r.1, s) : ProbComp _))}[z = r] * K r :=
              tsum_congr fun r => congrArg (· * K r) (hcomm.prEvent_eq (· = r))
          _ = ∑' r, Pr{let z ← costStep model input state}[z = r] *
                ∑' s, Pr{let z ← presample x r.2}[z = s] * K (r.1, s) := by
              rw [OracleComp.tsum_prEvent_bind_mul]
              refine tsum_congr fun r => congrArg _ ?_
              rw [OracleComp.tsum_prEvent_bind_mul]
              exact tsum_congr fun s => by rw [OracleComp.tsum_prEvent_pure_mul]
          _ = ∑' r, Pr{let z ← costStep model input state}[z = r] * K r := by
              refine tsum_congr fun r => congrArg _ ?_
              simp only [hK]
              have hsplit : (∑' s, Pr{let z ← presample x r.2}[z = s] *
                    (wpays tg initial state input +
                      wflag tg initial model (next r.1) (budget - sourceCost input) s)) =
                  (∑' s, Pr{let z ← presample x r.2}[z = s] * wpays tg initial state input) +
                    ∑' s, Pr{let z ← presample x r.2}[z = s] *
                      wflag tg initial model (next r.1) (budget - sourceCost input) s := by
                rw [← tsum_add]
                exact tsum_congr fun s => mul_add _ _ _
              rw [hsplit, ENNReal.tsum_mul_right, presample_mass, one_mul,
                ih r.1 (budget - sourceCost input) r.2]
      · simp only [mul_zero, tsum_zero]

/-- Presampling one fresh untargeted input keeps the weighted payments. -/
theorem wflag_presample_fresh_eq (x : D) (hk : tg.kind x = .none) {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) (state : DebtState D R ι)
    (hx : state.cache x = none) :
    wflag tg initial model computation budget state =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, wflag tg initial model computation budget (state.store x v) := by
  rw [← wflag_presample_eq tg initial model x hk computation budget state, presample_fresh x state hx,
    OracleComp.tsum_prEvent_map_mul, tsum_uniform_eq]

/-- **Presampling an injective family of fresh untargeted inputs** keeps the weighted payments. -/
theorem wflag_presampleAll_eq {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) :
    ∀ {n : ℕ} (x : Fin n → D), Function.Injective x → (∀ i, tg.kind (x i) = .none) →
      ∀ state : DebtState D R ι, (∀ i, state.cache (x i) = none) →
        wflag tg initial model computation budget state =
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
            wflag tg initial model computation budget (storeAll x u state)
  | 0, x, _, _, state, _ => by
      simp only [pow_zero, inv_one, one_mul]
      rw [Fintype.sum_unique]
      rfl
  | n + 1, x, hx, hk, state, hfresh => by
      have hxt : Function.Injective (Fin.tail x) := fun a b e => Fin.succ_injective _ (hx e)
      rw [wflag_presample_fresh_eq tg initial model (x 0) (hk 0) computation budget state (hfresh 0)]
      have hrest : ∀ v, wflag tg initial model computation budget (state.store (x 0) v) =
          ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
            wflag tg initial model computation budget (storeAll (Fin.tail x) w (state.store (x 0) v)) := fun v =>
        wflag_presampleAll_eq computation budget (Fin.tail x) hxt (fun i => hk i.succ) _ fun i => by
          show (state.store (x 0) v).cache (x i.succ) = none
          rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hfresh i.succ
      calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, wflag tg initial model computation budget (state.store (x 0) v)
          = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
              wflag tg initial model computation budget (storeAll (Fin.tail x) w (state.store (x 0) v))) :=
            congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
        _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
              wflag tg initial model computation budget (storeAll x (Fin.cons v w) state) := by
            rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
              (Or.inl (ENNReal.natCast_ne_top _))]
            rfl
        _ = _ := by
            congr 1
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl

/-- **A query of one input of a fresh family**, for the weighted payments: the uniform answer at
input `c` followed by the run pays the same as the run after storing uniform answers at the whole
family. -/
theorem wflag_presample_new_eq {α : Type} {n : ℕ} (x : Fin n → D) (hx : Function.Injective x)
    (hk : ∀ i, tg.kind (x i) = .none) (c : Fin n) (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (state : DebtState D R ι) (hfresh : ∀ i, state.cache (x i) = none) :
    ∑' v, Pr{let z ← ($ᵗ R : ProbComp R)}[z = v] *
        wflag tg initial model (next v) budget (state.store (x c) v) =
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
        wflag tg initial model (next (u c)) budget (storeAll x u state) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 c with hσ
  set x' : Fin (m + 1) → D := x ∘ σ with hx'
  have hx'inj : Function.Injective x' := hx.comp σ.injective
  have hx'0 : x' 0 = x c := by simp [hx', hσ]
  have hxt : Function.Injective (Fin.tail x') := fun a b e => Fin.succ_injective _ (hx'inj e)
  have hrest : ∀ v, wflag tg initial model (next v) budget (state.store (x c) v) =
      ((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
        wflag tg initial model (next v) budget (storeAll x' (Fin.cons v w) state) := by
    intro v
    rw [← hx'0]
    exact wflag_presampleAll_eq tg initial model (next v) budget (Fin.tail x') hxt (fun i => hk _) _
      fun i => by
        show (state.store (x' 0) v).cache (x' i.succ) = none
        rw [store_cache_ne state (x' 0) _ (fun e => Fin.succ_ne_zero i (hx'inj e))]
        exact hfresh _
  rw [tsum_uniform_eq]
  calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, wflag tg initial model (next v) budget (state.store (x c) v)
      = (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ m)⁻¹ * ∑ w : Fin m → R,
          wflag tg initial model (next v) budget (storeAll x' (Fin.cons v w) state)) :=
        congrArg (fun A => (Fintype.card R : ℝ≥0∞)⁻¹ * A) (Finset.sum_congr rfl fun v _ => hrest v)
    _ = ((Fintype.card R : ℝ≥0∞) ^ (m + 1))⁻¹ * ∑ u' : Fin (m + 1) → R,
          wflag tg initial model (next (u' 0)) budget (storeAll x' u' state) := by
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
        have hc0 : ((σ.arrowCongr (Equiv.refl R)) u') c = u' 0 := by
          conv_rhs => rw [← hu]
          simp [hσ, Equiv.swap_apply_left]
        have hstore : storeAll x' u' state = storeAll x ((σ.arrowCongr (Equiv.refl R)) u') state := by
          conv_lhs => rw [hx', ← hu]
          exact storeAll_perm x hx _ σ state
        rw [hc0, hstore]

end FORS.Security.HiddenDebt

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  FORS.Base.Domination Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

/-! ### Weighted paid programs with the honest signer -/

section GoodW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The weighted one-coin potential for programs with honest reads, the count invariant for the live
messages only. -/
def GoodW (L : QueryLog SigningSpec) (prog : OracleComp CostSpecH HiddenBridge.Outcome) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvL parameter data Qtot L s budget →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * wflag tg initial model prog budget s

/-- The weighted final value is at most the initial weight in the mean. -/
theorem finalWH_le (prog : OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ) (s : State) (R : List Coordinate) :
    ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
        (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤ weight tg initial s := by
  refine le_trans (interp_weight_mul_leW tg initial model prog budget s _ 1 fun out _ => ?_) (mul_one _).le
  unfold finalValue
  cases out.1.1 with
  | none => exact zero_le_one
  | some outcome =>
      simp only [Option.elim]
      split_ifs
      · exact le_rfl
      · exact zero_le_one

theorem goodWH_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpecH.query (.inl (.inl draw))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have hw : wflag tg initial model (liftM (CostSpecH.query (.inl (.inl draw))) >>= next) budget s =
      ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        wflag tg initial model (next v) budget s := by
    rw [wflag_query_bind]
    refine (ite_eq_left (Nat.zero_le budget)).trans ?_
    change ∑' r, Pr{let x ← (fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)}[x = r] *
      (0 + wflag tg initial model (next r.1) (budget - 0) r.2) = _
    rw [OracleComp.tsum_prEvent_map_mul]
    simp only [zero_add, Nat.sub_zero]
  rw [hw, interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * wflag tg initial model (next v) budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hC) _
    _ ≤ _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

theorem finalValueWH_ordinary (R : List Coordinate) (x : HashInput)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ) (hb : 1 ≤ budget) (s : State) :
    ∑' out, Pr{let y ← interp tg initial model (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) budget s}[y = out] *
        (weight tg initial out.2 * finalValue parameter data tg initial R out) =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - 1) r.2}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) := by
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  rfl

theorem wflag_ordinary (x : HashInput) (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) :
    wflag tg initial model (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) budget s =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        (wpays (H := HashInput) tg initial s (.inl (.inr (.inl x))) + wflag tg initial model (next r.1) (budget - 1) r.2) := by
  rw [wflag_query_bind, costStep_ordinary]
  exact ite_eq_left hb

/-- Presampling the other blocks of a fresh untargeted pair only raises the weighted final value,
which grows when a block of the pair is stored. -/
theorem presample_finalW_le (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ)
    (s : State) (R : List Coordinate) (p : Pair) (c : DigestCall)
    (hkind : ∀ call, tg.kind (pblk parameter data p call) = .none)
    (hfresh : ∀ call, s.cache (pblk parameter data p call) = none) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (s.store (pblk parameter data p c) v))}[z = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      pairE (fun u => ∑' out, Pr{let z ← (interp tg initial model (next (u c)) budget
        (withPair parameter data s p u))}[z = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out)) := by
  rw [pairE_eq_sum]
  refine interp_presample_newF tg initial model (pblk parameter data p)
    (pblk_call_injective parameter data p) hkind c next budget s hfresh _ fun out i v hc => ?_
  rw [weight_store_untargetedW tg initial out.2 _ v (hkind i)]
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
          h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind i)).1 hreal)⟩ h2
      · exact bot_le
      · exact le_rfl

/-- Presampling the other blocks of a fresh untargeted pair keeps the weighted payments. -/
theorem presample_wflag_eq (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ)
    (s : State) (p : Pair) (c : DigestCall) (hkind : ∀ call, tg.kind (pblk parameter data p call) = .none)
    (hfresh : ∀ call, s.cache (pblk parameter data p call) = none) :
    pairE (fun u => wflag tg initial model (next (u c)) budget (withPair parameter data s p u)) =
      ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        wflag tg initial model (next v) budget (s.store (pblk parameter data p c) v) := by
  rw [pairE_eq_sum]
  exact (wflag_presample_new_eq tg initial model (pblk parameter data p)
    (pblk_call_injective parameter data p) hkind c next budget s hfresh).symm

/-- After a fresh untargeted block, the weighted final value is at most the current weight. -/
theorem fresh_finalW_le_weight (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome) (budget : ℕ)
    (s : State) (R : List Coordinate) (p : Pair) (c : DigestCall)
    (hkind : tg.kind (pblk parameter data p c) = .none) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← (interp tg initial model (next v) budget
          (s.store (pblk parameter data p c) v))}[z = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s :=
  calc _ ≤ ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] * weight tg initial s :=
        tsum_le_tsum fun v => mul_le_mul_right
          ((finalWH_le parameter data tg initial model (next v) budget _ R).trans
            (weight_store_untargetedW tg initial s _ v hkind).le) _
    _ ≤ weight tg initial s := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-- A new pair: one of its blocks is read fresh and the others are presampled, weighted. The blocks
are untargeted, so the presample keeps both the weight (`weight_storeAllW`) and the weighted
payments (`wflag_presample_new_eq`). -/
theorem new_pair_boundW {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v))
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInvL parameter data Qtot L s budget) (p : Pair) (c : DigestCall)
    (hkind : ∀ call, tg.kind (pblk parameter data p call) = .none)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
        ∑' out, Pr{let z ← (interp tg initial model (next v) (budget - 1)
          (s.store (pblk parameter data p c) v))}[z = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
        b0 * (weight tg initial s +
          ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
            wflag tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v)) := by
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  have hwall : ∀ u : DigestCall → HashOutput,
      weight tg initial (withPair parameter data s p u) = weight tg initial s := fun u =>
    weight_storeAllW tg initial (pblk parameter data p) u s hkind
  -- the weighted final value only grows when a block of the pair is presampled
  have hpre := presample_finalW_le parameter data tg initial model next (budget - 1) s R p c hkind hfresh
  have hcount := presample_wflag_eq parameter data tg initial model next (budget - 1) s p c hkind hfresh
  by_cases hcap : 1 ≤ lam Lmax ℓ budget
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ weight tg initial s := fresh_finalW_le_weight parameter data tg initial model next (budget - 1) s R p c (hkind c)
      _ ≤ weight tg initial s * lam Lmax ℓ budget := le_mul_of_one_le_right' hcap
      _ ≤ _ := by
          unfold potO
          exact le_trans (mul_le_mul' le_rfl le_add_self) le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) budget)
  have hrate : MsgLive L p.1 → Rate parameter data w s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := hC p.1 hlive; omega) (le_trans (landedCount_le hP L hlive) hlen)
  have hC2 : ∀ a, CountInvL parameter data Qtot L (withPair parameter data s p a) (budget - 1) := by
    intro a mm hmm
    have h1 := count_withPair (parameter := parameter) (data := data) mm s p a
    have h2 := hC mm hmm
    omega
  have hone : ∀ u, ∑' out, Pr{let x ← (interp tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
          (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1) +
        b0 * wflag tg initial model (next (u c)) (budget - 1) (withPair parameter data s p u) := fun u => by
    have := h (u c) (budget - 1) _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (hC2 u)
    rwa [hwall u] at this
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  calc weight tg initial s * pairE (fun u => potO parameter data w b0 Fail tg initial Lmax
          (withPair parameter data s p u) (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1))
      ≤ weight tg initial s * (potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * (if Realized tg initial s then 0 else 1)) :=
        mul_le_mul_right (new_pair_core parameter data w b0 Fail Lmax tg initial hfair.le_one L budget hb s P Ms d
          hP hM p hp0 hrate) _
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        split_ifs <;> simp

/-- **One ordinary query, weighted.** -/
theorem goodWH_ordinary (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) (x : HashInput)
    (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort, mul_zero]
    exact bot_le
  rw [finalValueWH_ordinary parameter data tg initial model R x next budget hb s,
    wflag_ordinary tg initial model x next budget hb s]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    have hpay : wpays (H := HashInput) tg initial s (.inl (.inr (.inl (pblk parameter data p c)))) = weight tg initial s := by
      change (if tg.digest (pblk parameter data p c) then weight tg initial s else 0) = _
      rw [ite_eq_left (hdigest p c)]
    rw [hpay]
    have hsum : ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
        (weight tg initial s +
          wflag tg initial model (next u) (budget - 1) (s.store (pblk parameter data p c) u)) =
        weight tg initial s + ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
          wflag tg initial model (next u) (budget - 1) (s.store (pblk parameter data p c) u) := by
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _,
        one_mul]
    rw [hsum]
    exact new_pair_boundW parameter data w b0 Fail Qtot Lmax tg initial model hfair hQ L next h budget hb
      s P Ms d R hprep hP hM hD hC p c (hkind p) hp0
  · have hmean : ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * weight tg initial r.2 ≤ weight tg initial s := by
      exact meanWeight_ordinary_leW tg initial model x s
    calc _ ≤ ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
          (weight tg initial r.2 * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
            b0 * wflag tg initial model (next r.1) (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hcnt : CountInvL parameter data Qtot L r.2 (budget - 1) := by
              intro m hm
              have h1 : cachedCount parameter data m r.2 ≤ cachedCount parameter data m s + 1 := by
                rw [cachedCount_eq, cachedCount_eq]
                exact costStep_card_le model _ (.inl (.inr (.inl x))) s r (by rw [costStep_ordinary]; exact hr)
              have h2 := hC m hm
              omega
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD hcnt) (add_le_add ?_ le_rfl)
            exact mul_le_mul_right
              (potO_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
                (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.sub_le _ _)) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ ≤ _ := by
          simp only [mul_add, tsum_add]
          refine add_le_add ?_ ?_
          · calc _ = (∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * weight tg initial r.2) *
                  potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget := by
                  rw [← ENNReal.tsum_mul_right]
                  exact tsum_congr fun r => by ring
              _ ≤ _ := mul_le_mul_left hmean _
          · refine le_add_left (le_of_eq ?_)
            simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- **Leaf, weighted.** -/
theorem goodWH_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : Forgery) (verified : Bool) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) := by
  intro budget s P Ms d R hprep hP hM hD _
  have h := goodO_pure parameter data w b0 Fail (Fintype.card Randomness + budget) Lmax tg initial model hw L
    forgery verified budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget)
  have hflag : expectedFlagged tg initial model (pure (forgery, L, verified) : OracleComp CostSpec _) budget s = 0 := by
    unfold expectedFlagged
    rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
    simp [flaggedCount]
  rw [hflag, mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul] at h
  rw [wflag_pure, mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul]
  exact mul_le_mul_right h _

/-- Hash computations lifted onto the raw summand are sequences of ordinary queries. -/
theorem goodWH_liftRaw (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) {α : Type}
    (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ a, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next a)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (simulateQ (fun q => liftM (CostSpecH.query (.inl (.inr (.inl q)))) :
        QueryImpl HashSpec (OracleComp CostSpecH)) computation >>= next) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, pure_bind] using h value
  | query_bind query rest ih =>
      rw [simulateQ_bind, simulateQ_spec_query, bind_assoc]
      exact goodWH_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L
        query _ ih

/-- **One honest signing call, weighted**, on a message that was never signed before: the charged
bounds through the coupling of the honest signer with the charged one. -/
theorem goodWH_signH (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ r, GoodW parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (signCostSourceH parameter data m >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have hsignEq := signCostSourceH_eq parameter data m
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => wflag tg initial model (next r) (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) budget o1 with hcanonR
  have hproj : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
      canonR o1 = canonR ((o1.1.1, o1.1.2.1, [], []), o1.2) := fun o1 => by
    simp only [hcanonR, canonO_congr (o := o1) (o' := ((o1.1.1, o1.1.2.1, [], []), o1.2)) rfl rfl]
  obtain ⟨B, hB, hsum⟩ := tsum_interp_toHonest tg initial model (signCostSource parameter data m)
    (fun p => weight tg initial p.2 * canonR ((p.1.1, p.1.2, [], []), p.2)) budget s
  have hpoint : ∀ o1 ∈ support (interp tg initial model (signCostSourceH parameter data m) budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ budget) + b0 * cont o1 := by
    intro o1 ho1
    rw [hsignEq] at ho1
    obtain ⟨htr, -⟩ := interp_toHonest_quiet tg initial model _ budget s o1 ho1
    have hbud : budget - traceCost o1.1.2.2.1 = budget := by rw [htr]; simp [traceCost]
    obtain ⟨o1', ho1', hpr⟩ := mem_support_interp_toHonest tg initial model _ B hB budget s o1 ho1
    have h11 : o1'.1.1 = o1.1.1 := congrArg (fun p => p.1.1) hpr
    have h121 : o1'.1.2.1 = o1.1.2.1 := congrArg (fun p => p.1.2) hpr
    have h2 : o1'.2 = o1.2 := congrArg (fun p => p.2) hpr
    cases hres : o1.1.1 with
    | none =>
        rw [interpThenH_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        have h0 : finalValue parameter data tg initial R ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        rw [h0, mul_zero]
        exact bot_le
    | some r =>
        rw [interpThenH_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul, hbud]
        have hres' : o1'.1.1 = some r := h11.trans hres
        have hdisc : discAfter parameter data m s d o1' = discAfter parameter data m s d o1 :=
          discAfter_congr h11 h2
        obtain ⟨hprep', hP', hM', hD', -, -⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + B)
          hparse (hfail m) B s P Ms d R hprep hP hM hD (countInv_card parameter data s B) o1' ho1' r hres'
        rw [h2] at hprep' hP' hM'
        rw [h121, hdisc] at hD'
        have hC' : CountInvL parameter data Qtot (L ++ [⟨m, r⟩]) o1.2 budget :=
          h2 ▸ countInvL_sign parameter data Qtot tg initial model r hC o1' ho1'
        have hIH := h r budget o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO2 tg initial model parameter data w b0 Fail (Fintype.card Randomness + B) m hparse
          (hfail m) hw B budget s P Ms L d R hprep hP hM hD (countInv_card parameter data s B) o1' ho1' r hres'
          (le_refl budget)
        rw [h2, hdisc, canonO_congr h11 h2] at hpot
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length
            budget ≤ lam Lmax ℓ budget :=
          lam_mono livePairs_sign_length_le le_rfl
        simp only [finalValue_append]
        refine le_trans hIH (add_le_add (mul_le_mul' le_rfl ?_) ?_)
        · unfold potO
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, hbud, le_refl]
  have hflag : ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
      cont o1 ≤ wflag tg initial model (signCostSourceH parameter data m >>= next) budget s := by
    rw [wflag_bind]
    exact le_add_self
  have hcanon : ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
      (weight tg initial o1.2 * canonR o1) ≤
      weight tg initial s * (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget) := by
    calc _ = ∑' o1, Pr{let x ← (interp tg initial model (simulateQ toHonest (signCostSource parameter data m))
            budget s)}[x = o1] * (weight tg initial (runProj o1).2 *
              canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2)) := by
          rw [hsignEq]
          exact tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x = o1] *
            (weight tg initial (runProj o1).2 *
              canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2)) := hsum
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x = o1] *
            (weight tg initial o1.2 * canonR o1) :=
          tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ ≤ _ := sign_expectW2 tg initial model parameter data w b0 Fail m hparse hkind B budget s P Ms L hm d hP hM
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
        (weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ budget) + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model (signCostSourceH parameter data m) budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
            (weight tg initial o1.2 * canonR o1) +
          ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
            (weight tg initial o1.2 * lam Lmax ℓ budget) +
          b0 * ∑' o1, Pr{let x ← interp tg initial model (signCostSourceH parameter data m) budget s}[x = o1] *
            cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        unfold potO
        rw [mul_add]
        exact add_le_add (add_le_add hcanon
          (interp_weight_mul_leW tg initial model (signCostSourceH parameter data m) budget s
            (fun _ => lam Lmax ℓ budget) _ fun _ _ => le_rfl)) (mul_le_mul_right hflag _)

theorem goodWH_finish (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) (forgery : Forgery) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (finishGameH parameter data L forgery) := by
  unfold finishGameH
  exact goodWH_liftRaw parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L _ _
    fun v => goodWH_pure parameter data w b0 Fail Qtot Lmax tg initial model hfair.le_one L forgery v

/-- **The weighted one-coin potential through any adversary that never repeats a message**, the
signer honest. -/
theorem goodWH_advProgH (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (advProgH parameter data M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L _
      rw [advProgH_pure]
      exact goodWH_finish parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ L
        forgery
  | query_bind input next ih =>
      intro L hnr
      rcases input with (draw | bytes) | message
      · rw [advProgH_draw]
        exact goodWH_draw parameter data w b0 Fail Qtot Lmax tg initial model L draw _ fun v => ih v L (hnr v)
      · rw [advProgH_hash]
        exact goodWH_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest hfair hQ
          L bytes _ fun v => ih v L (hnr v)
      · rw [advProgH_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodWH_signH parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hfail hfair.le_one
          message L hm _ fun r => ih r _ ?_
        rw [List.map_append]
        exact hrest r

end GoodW

end FORS.Security.ForsPotential
end

end

-- FORS/LazyRun/Expose.lean
section

@[expose] public section

/-! Exposing chain values at the start. The stopped experiment may start from any knowledge that
agrees with the coordinate table, in particular one that also exposes the chain values at and
above the prepared word of every retained key. Sampling those values first and completing the
rest is the same law as completing the table and reading them off. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete

attribute [local instance] Classical.propDecidable

section Generic

variable {ι : Type} [Fintype ι]
noncomputable local instance exposeDecEqCoordinate : DecidableEq ι := Classical.decEq _

/-- Exposing a list of coordinates of a table. -/
noncomputable def exposeT (table : ι → Digest) : List ι → Knowledge ι → Knowledge ι
  | [], known => known
  | c :: cs, known => exposeT table cs (known.cacheQuery c (table c))

/-- Sampling a list of coordinates. -/
noncomputable def exposeR : List ι → Knowledge ι → ProbComp (Knowledge ι)
  | [], known => pure known
  | c :: cs, known => (randomOracle (spec := ι →ₒ Digest) c).run known >>= fun r => exposeR cs r.2

omit [Fintype ι] in
theorem knownAgrees_exposeT (table : ι → Digest) :
    ∀ (cs : List ι) (known : Knowledge ι), HiddenRows.KnownAgrees table known →
      HiddenRows.KnownAgrees table (exposeT table cs known)
  | [], _, h => h
  | c :: cs, _, h => knownAgrees_exposeT table cs _ (h.reveal c)

/-- **Exposure commutes with completion.** -/
theorem evalDist_completion_exposeT {β : Type} (next : (ι → Digest) → Knowledge ι → ProbComp β) :
    ∀ (cs : List ι) (known : Knowledge ι),
      (completion known >>= fun table => next table (exposeT table cs known)) =ᵈ (exposeR cs known >>= fun known' => completion known' >>= fun table => next table known')
  | [], _ => by simp only [exposeT, exposeR, pure_bind, EvalDistEq.refl]
  | c :: cs, known => by
      simp only [exposeT, exposeR, bind_assoc]
      refine (completion_reveal known c
        (fun value table => next table (exposeT table cs (known.cacheQuery c value)))).trans ?_
      refine OracleComp.EvalDistEq.bind_congr_of_support _ ?_
      rintro ⟨value, known'⟩ hr
      have hcache := HiddenDebt.randomOracle_known_support known c _ hr
      dsimp only at hcache ⊢
      rw [← hcache]
      exact evalDist_completion_exposeT next cs known'

end Generic

open Completeness SeedModel _root_.FORS.Security.Graph Assembly Reduce HiddenGraph Internalize GraphView

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The preparation's search results read off an answer function. -/
noncomputable def resultsOf (parameter : PublicParameter) (message : OtsKey → HashInput)
    (f : QueryImpl HashSpec Id) : OtsKey → Option (Counter × Encoding) :=
  fun key => Prefix.firstEncoding f parameter key.1 key.2.1 key.2.2 (message key) encodingAttemptLimit 0

theorem extend_agrees (cache : QueryCache HashSpec) (table : Eager.Table) :
    cache.AgreesWithFn (extend cache table) := fun input answer h => by
  simp [extend, h]

/-- **Preparation with exposure.** -/
theorem evalDist_expose_prep {A α : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (base : QueryCache HashSpec) (parameter : PublicParameter) (message : OtsKey → HashInput)
    (hmessage : ∀ key, Short.ShortMessage (message key))
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (cs : (OtsKey → Option (Counter × Encoding)) → List Coordinate) :
    (($ᵗ Eager.Table) >>= fun outside =>
        exposeR (cs (resultsOf parameter message (extend base outside))) known >>= fun known' =>
          HiddenRows.stoppedExperiment model (extend base outside) computation known') =ᵈ ((simulateQ randomOracle (searchAll parameter message)).run base >>= fun prepared =>
        exposeR (cs prepared.1) known >>= fun known' =>
          Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model computation known' prepared.2) := by
  refine (evalDist_eager_prefix (searchAll parameter message) (Only.searchAll parameter message hmessage) base
    (fun f => exposeR (cs (resultsOf parameter message f)) known >>= fun known' =>
      HiddenRows.stoppedExperiment model f computation known')).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun prepared hprepared => ?_
  have hres : ∀ outside, resultsOf parameter message (extend prepared.2 outside) = prepared.1 := by
    intro outside
    funext key
    exact (preparation_support parameter message base prepared hprepared (extend prepared.2 outside)
      (extend_agrees _ _)).2 key
  simp only [hres]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun known' =>
    evalDist_stoppedExperiment_lazy model _ computation hshort known'

/-- The prepared word of a key (the dummy word when the search failed). -/
noncomputable def preparedWord (results : OtsKey → Option (Counter × Encoding)) (key : OtsKey) : Encoding :=
  ((results key).map Prod.snd).getD ReferenceChoice.dummyWord

/-- Chain coordinates of a retained key at and above its prepared word. -/
def AboveWord (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding)) :
    Coordinate → Prop
  | .chain lay tree leaf chain position =>
      PrunedGraph.KeyActive parameter lay tree leaf ∧ (preparedWord results (lay, tree, leaf) chain).val ≤ position.val
  | _ => False

/-- The above-word coordinates as a list. -/
noncomputable def aboveList (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding)) :
    List Coordinate :=
  (Finset.univ.filter (AboveWord parameter results)).toList

theorem mem_aboveList {parameter : PublicParameter} {results : OtsKey → Option (Counter × Encoding)}
    {c : Coordinate} : c ∈ aboveList parameter results ↔ AboveWord parameter results c := by
  simp [aboveList]

end FORS.Security.HiddenBridge
end

end

-- FORS/Classification/RefinedEvents.lean
section

@[expose] public section

/-! Events of the refined classification for small budgets. A cached answer that hits its target
is a first-order event unless its input is a chain step that is not at or above the prepared word
of a retained key, or a FORS leaf. Hits of those inputs become forgery events only in pairs: a
contact below the word together with an encoding marker or a second contact at the same key, two
consecutive edges into the frontier, a FORS leaf contact at a revealed secret, a contact completing
a near cover of the forgery's digest (every tree covered but one, which is contacted), or two FORS
leaf contacts at one index. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph

attribute [local instance] Classical.propDecidable

section Events

variable (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
  (table : HiddenGraph.Table) (cache : QueryCache HashSpec)

/-- A chain input of a key. -/
def chainInput (key : OtsKey) (chain : ChainIndex) (step : ChainStep) (payload : Digest) : HashInput :=
  tweakableHashInput parameter (.chain key.1 key.2.1 key.2.2 chain step) (bytesLE 16 payload)

/-- A FORS leaf input: the hash of a selected secret. -/
def fleafInput (index : Index) (κ : FTree) (leaf : FLeaf) (payload : Digest) : HashInput :=
  tweakableHashInput parameter (.forsLeaf index κ leaf) (bytesLE 16 payload)

/-- Inputs whose single hit is not a forgery event by itself: a chain step other than a step of a
retained key at or above its prepared word, and a FORS leaf. -/
def SecondOrderInput (input : HashInput) : Prop :=
  (∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) (step : ChainStep) (payload : Digest),
    input = tweakableHashInput parameter (.chain lay tree leaf chain step) (bytesLE 16 payload) ∧
    ¬(PrunedGraph.KeyActive parameter lay tree leaf ∧
      (preparedWord results (lay, tree, leaf) chain).val ≤ step.val)) ∨
  ∃ index κ leaf payload, input = fleafInput parameter index κ leaf payload

/-- First-order targets, away from the message-digest inputs (which parse as addresses only with a
36-byte payload, and no first-order hit has one). -/
noncomputable def targetsA (tab : TargetAssignment.Table) (input : HashInput) : Finset Digest :=
  if SecondOrderInput parameter results input then ∅
  else if ForsSigner.IsMsgInput input then ∅ else TargetAssignment.targets parameter tab input

/-- The table value at a chain position. -/
def chainValue (key : OtsKey) (chain : ChainIndex) (position : Digit) : Digest :=
  table (.chain key.1 key.2.1 key.2.2 chain position)

/-- The table value at the prepared word: the frontier. -/
noncomputable def frontierValue (key : OtsKey) (chain : ChainIndex) : Digest :=
  chainValue table key chain (preparedWord results key chain)

/-- A cached step just below the word, from a non-canonical payload, reaches the frontier. -/
def ContactAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (step : ChainStep) (payload : Digest) (answer : HashOutput),
    step.val + 1 = (preparedWord results key chain).val ∧
    payload ≠ chainValue table key chain ⟨step.val, by have := step.isLt; omega⟩ ∧
    cache (chainInput parameter key chain step payload) = some answer ∧
    truncateHash answer = frontierValue results table key chain

/-- Two cached consecutive steps below the word reach the frontier. -/
def TwoEdgeAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (first second : ChainStep) (payload : Digest) (answer answer' : HashOutput),
    first.val + 1 = second.val ∧ second.val + 1 = (preparedWord results key chain).val ∧
    cache (chainInput parameter key chain first payload) = some answer ∧
    cache (chainInput parameter key chain second (truncateHash answer)) = some answer' ∧
    truncateHash answer' = frontierValue results table key chain

/-- A cached encoding answer of the key, at a 16-byte message as every verifier encodes, decodes to
a unit neighbour lowering the chain. The length keeps the input away from the message-digest inputs,
which only a 36-byte payload (a 32-byte message) could spell. -/
def MarkerAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (message : HashInput) (counter : Counter) (answer : HashOutput) (candidate : Encoding),
    message.length = 16 ∧
    cache (Wots.encodingInput parameter key.1 key.2.1 key.2.2 message counter) = some answer ∧
    TargetSum.decodeDigest (truncateHash answer) = some candidate ∧
    EncodingCode.UnitNeighborAt (preparedWord results key) candidate chain

/-- The WOTS events of a retained key. -/
def WotsEventAt (key : OtsKey) : Prop :=
  (∃ chain, TwoEdgeAt parameter results table cache key chain) ∨
  (∃ chain, ContactAt parameter results table cache key chain ∧ MarkerAt parameter results cache key chain) ∨
  ∃ chain chain', chain ≠ chain' ∧ ContactAt parameter results table cache key chain ∧
    ContactAt parameter results table cache key chain'

def WotsEvent : Prop :=
  ∃ key : OtsKey, PrunedGraph.KeyActive parameter key.1 key.2.1 key.2.2 ∧
    WotsEventAt parameter results table cache key

/-- A cached FORS leaf answer from a non-canonical secret equals the canonical leaf value. -/
def FContactAt (index : Index) (κ : FTree) (leaf : FLeaf) : Prop :=
  ∃ (payload : Digest) (answer : HashOutput), payload ≠ table (.fors index κ leaf 0) ∧
    cache (fleafInput parameter index κ leaf payload) = some answer ∧
    truncateHash answer = table (.fors index κ leaf 1)

/-- A FORS leaf contact whose secret is revealed. -/
def RevealedContact (reveals : List Coordinate) : Prop :=
  ∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧ FContactAt parameter table cache index κ leaf

/-- Two FORS leaf contacts at different leaves of one index. -/
def TwoForsContacts : Prop :=
  ∃ index κ leaf κ' leaf', (κ, leaf) ≠ (κ', leaf') ∧
    FContactAt parameter table cache index κ leaf ∧ FContactAt parameter table cache index κ' leaf'

/-- A cached, landed, unsigned forgery digest covered at every tree but one, which is contacted. -/
def ForsNear (root : Digest) (outcome : Outcome) (reveals : List Coordinate) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest cache parameter root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed parameter (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    ∃ κ, FContactAt parameter table cache (digestIndex digest) κ (digestLeaves digest κ) ∧
      ∀ κ' ≠ κ, TreeCov (revealedSet reveals) (fullDigestView digest) κ'

end Events

/-- The refined bad event of one table. -/
def badA (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (table : Coordinate → Digest)
    (v : ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) × QueryCache HashSpec) :
    Prop :=
  CacheMatch.Bad (targetsA (truncateHash parameterOutput) results
      (compTable parameterOutput fixed highs remaining table results)) v.2 ∨
    WotsEvent (truncateHash parameterOutput) results table v.2 ∨
    RevealedContact (truncateHash parameterOutput) table v.2 v.1.1.2 ∨
    TwoForsContacts (truncateHash parameterOutput) table v.2 ∨
    ∃ outcome, v.1.1.1 = some outcome ∧
      (ForsNear (truncateHash parameterOutput) table v.2 (sampleData parameterOutput fixed highs remaining).root
          outcome v.1.1.2 ∨
        ForsCover (truncateHash parameterOutput) (sampleData parameterOutput fixed highs remaining).root
          outcome v.1.1.2 v.2)

end FORS.Security.HiddenBridge
end

end

-- FORS/SmallBudget/Linear/Potential.lean
section

@[expose] public section

/-! A linear potential on the interpreted comparison for small budgets. Guesses and first-order
hits pay one unit per query. The WOTS second-order events (two edges into the frontier, a
contact with an encoding marker, two contacts at one leaf) and the FORS contact events (a contact
without guess record, two contacts at different leaves of one index) are paid by an armed rate, a
contact count, credits for two-edge pairs and a pair term. A FORS leaf query whose written
coordinate is still unexposed is latent: it becomes a contact with chance `2^-128` when that
coordinate is exposed, and the potential carries it at that weight. This file holds the definitions and how one
step of the lazy comparison changes them. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

attribute [local instance] Classical.propDecidable

/-- A retained WOTS key: its tree is generated and its leaf kept. -/
abbrev Retained (p : PublicParameter) (key : OtsKey) : Prop := PrunedGraph.KeyActive p key.1 key.2.1 key.2.2

/-- Comparison states of the candidate. -/
abbrev St := DebtState HashInput HashOutput Coordinate

/-- One digest's share of the space. -/
noncomputable def ν : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- The fixed data of the potential: the truncated public parameter, the prepared search
results, the prepared cache, the values of the always-known coordinates, the targeting deciding
first-order hits (comparing truncated answers), and the plain rate. -/
structure Ctx where
  p : PublicParameter
  R : OtsKey → Option (Counter × Encoding)
  initial : QueryCache HashSpec
  F : Coordinate → Digest
  tg : Targeting HashInput HashOutput Coordinate
  ρ : ℝ
  trunc_eq : tg.trunc = truncateHash

/-! ### Means over a uniform digest -/

/-- The mean of a function of a uniform digest. -/
noncomputable def meanD (G : Digest → ℝ≥0∞) : ℝ≥0∞ := ν * ∑ t, G t

theorem card_digest_ennreal : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 128 := by
  rw [HiddenDebt.card_digest]
  norm_num

theorem ν_mul_space : ν * (2 ^ 128 : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (by simp) (by simp)

theorem ν_ne_top : ν ≠ ⊤ := by
  unfold ν
  simp

theorem probOutput_digest (t : Digest) : Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = t] = ν := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_digest_ennreal]
  rfl

/-- The truncated answer of a uniform output is a uniform digest. -/
theorem mean_trunc (G : Digest → ℝ≥0∞) :
    ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * G (truncateHash u) = meanD G := by
  rw [← OracleComp.tsum_prEvent_map_mul]
  have h : ∀ t, Pr{let x ← truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)}[x = t] = ν := by
    intro t
    rw [evalDist_truncateHash_uniform.prEvent_eq, probOutput_digest]
  simp only [h]
  rw [tsum_fintype, meanD, Finset.mul_sum]

theorem meanD_const (a : ℝ≥0∞) : meanD (fun _ => a) = a := by
  rw [meanD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    show (Fintype.card Digest : ℝ≥0∞) = 2 ^ 128 from card_digest_ennreal, ν_mul_space, one_mul]

theorem meanD_add (G H : Digest → ℝ≥0∞) : meanD (fun t => G t + H t) = meanD G + meanD H := by
  simp only [meanD, Finset.sum_add_distrib, mul_add]

theorem meanD_mono {G H : Digest → ℝ≥0∞} (h : ∀ t, G t ≤ H t) : meanD G ≤ meanD H := by
  unfold meanD
  gcongr with t
  exact h t

theorem meanD_ite (P : Digest → Prop) [DecidablePred P] (a : ℝ≥0∞) :
    meanD (fun t => if P t then a else 0) = ν * (({t | P t}.encard : ℝ≥0∞) * a) := by
  have hS : {t | P t} = ((Finset.univ.filter P : Finset Digest) : Set Digest) := by
    ext t
    simp
  rw [meanD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hS, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]

theorem meanD_ite_eq (v : Digest) (P : Digest → Prop) [DecidablePred P] (hP : ∀ t, P t ↔ t = v)
    (a : ℝ≥0∞) : meanD (fun t => if P t then a else 0) = ν * a := by
  rw [meanD_ite]
  have h : {t | P t} = {v} := by
    ext t
    simp [hP]
  rw [h, Set.encard_singleton, ENat.toENNReal_one, one_mul]

theorem meanD_ite_le (P : Digest → Prop) [DecidablePred P] (S : Finset Digest) (hP : ∀ t, P t → t ∈ S)
    (a : ℝ≥0∞) : meanD (fun t => if P t then a else 0) ≤ ν * ((S.card : ℝ≥0∞) * a) := by
  rw [meanD_ite]
  gcongr
  rw [← ENat.toENNReal_coe, ENat.toENNReal_le, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun t ht => hP t ht

theorem encard_insert_le_ennreal {α : Type} (S : Set α) (a : α) :
    ((insert a S).encard : ℝ≥0∞) ≤ (S.encard : ℝ≥0∞) + 1 :=
  calc ((insert a S).encard : ℝ≥0∞) ≤ ((S.encard + 1 : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 (Set.encard_insert_le S a)
    _ = _ := by rw [ENat.toENNReal_add, ENat.toENNReal_one]

/-! ### Distinct input shapes -/

theorem domain_eq_of_input {p p' : PublicParameter} {d d' : HashDomain} {m m' : HashInput}
    (h : tweakableHashInput p d m = tweakableHashInput p' d' m') (hd : d.InRange) (hd' : d'.InRange) :
    d = d' ∧ m = m' :=
  ⟨hashFields_injective hd hd' (tweakableInput_injective h).1, (tweakableInput_injective h).2.2⟩

theorem chainInput_inj {p : PublicParameter} {l l' : OtsKey} {i i' : ChainIndex} {st st' : ChainStep}
    {v v' : Digest} (h : chainInput p l i st v = chainInput p l' i' st' v') :
    l = l' ∧ i = i' ∧ st = st' ∧ v = v' := by
  obtain ⟨hd, hm⟩ := domain_eq_of_input h trivial trivial
  simp only [HashDomain.chain.injEq] at hd
  obtain ⟨h1, h2, h3, rfl, rfl⟩ := hd
  exact ⟨Prod.ext h1 (Prod.ext h2 h3), rfl, rfl, bytesLE_injective hm⟩

theorem chainInput_ne_enc {p p' : PublicParameter} {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest}
    {lay : Layer} {tree : TreeIndex} {l' : LeafIndex} {m : HashInput} {c : Counter} :
    chainInput p l i st v ≠ Wots.encodingInput p' lay tree l' m c := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

/-- A FORS leaf query: the instance, the tree, the leaf and the payload. -/
structure FIn where
  index : Index
  κ : FTree
  leaf : FLeaf
  v : Digest
  deriving DecidableEq

instance FIn.instFintype : Fintype FIn :=
  Fintype.ofEquiv (Index × FTree × FLeaf × Digest)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun f => (f.index, f.κ, f.leaf, f.v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

attribute [irreducible] FIn.instFintype

namespace FIn

/-- The hash input of a FORS leaf query. -/
def input (p : PublicParameter) (f : FIn) : HashInput := fleafInput p f.index f.κ f.leaf f.v

/-- The coordinate read by the query: the FORS secret. -/
def inC (f : FIn) : Coordinate := .fors f.index f.κ f.leaf 0

/-- The coordinate written by the query: the FORS leaf value. -/
def outC (f : FIn) : Coordinate := .fors f.index f.κ f.leaf 1

/-- Two queries at different leaves (tree, leaf) of one index. -/
def Rel (f g : FIn) : Prop := f.index = g.index ∧ (f.κ, f.leaf) ≠ (g.κ, g.leaf)

theorem rel_symm {f g : FIn} (h : f.Rel g) : g.Rel f := ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- Related queries write different coordinates. -/
theorem outC_ne_of_rel {f g : FIn} (h : f.Rel g) : f.outC ≠ g.outC := by
  intro e
  rw [show f.outC = Coordinate.fors f.index f.κ f.leaf 1 from rfl,
    show g.outC = Coordinate.fors g.index g.κ g.leaf 1 from rfl, Coordinate.fors.injEq] at e
  exact h.2 (by rw [e.2.1, e.2.2.1])

end FIn

theorem chainInput_ne_fleaf {p p' : PublicParameter} {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest}
    {f : FIn} : chainInput p l i st v ≠ f.input p' := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

theorem enc_ne_fleaf {p p' : PublicParameter} {lay : Layer} {tree : TreeIndex} {l : LeafIndex} {m : HashInput}
    {c : Counter} {f : FIn} : Wots.encodingInput p lay tree l m c ≠ f.input p' := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

theorem enc_inj {p : PublicParameter} {l l' : OtsKey} {m m' : HashInput} {c c' : Counter}
    (h : Wots.encodingInput p l.1 l.2.1 l.2.2 m c = Wots.encodingInput p l'.1 l'.2.1 l'.2.2 m' c') :
    l = l' ∧ m = m' ∧ c = c' := by
  have hd := (domain_eq_of_input h trivial trivial).1
  simp only [HashDomain.encoding.injEq] at hd
  obtain ⟨l1, l2, l3⟩ := l
  obtain ⟨l1', l2', l3'⟩ := l'
  obtain ⟨rfl, rfl, rfl⟩ := hd
  exact ⟨rfl, Wots.encodingInput_injective p l1 l2 l3 h⟩

theorem fleaf_inj {p : PublicParameter} {f g : FIn} (h : f.input p = g.input p) : f = g := by
  obtain ⟨hd, hm⟩ := domain_eq_of_input h trivial trivial
  simp only [HashDomain.forsLeaf.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  have hv := bytesLE_injective hm
  cases f; cases g
  simp_all

namespace Ctx

variable (K : Ctx)

/-- The prepared word of a leaf. -/
noncomputable def w (l : OtsKey) : Encoding := preparedWord K.R l

/-- A cache entry made during the run. -/
def Fr (s : St) (x : HashInput) (u : HashOutput) : Prop := s.cache x = some u ∧ K.initial x = none

/-- The frontier value of a chain: the value at the prepared word. -/
noncomputable def front (l : OtsKey) (i : ChainIndex) : Digest :=
  K.F (.chain l.1 l.2.1 l.2.2 i (K.w l i))

/-- A chain input two steps below the word. -/
def IsA (l : OtsKey) (i : ChainIndex) (x : HashInput) : Prop :=
  ∃ (st : ChainStep) (payload : Digest), st.val + 2 = (K.w l i).val ∧ x = chainInput K.p l i st payload

/-- A chain input one step below the word, with its payload. -/
def IsB (l : OtsKey) (i : ChainIndex) (v : Digest) (x : HashInput) : Prop :=
  ∃ st : ChainStep, st.val + 1 = (K.w l i).val ∧ x = chainInput K.p l i st v

/-- Truncated answers of fresh inputs two steps below the word. -/
def AAns (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {t | ∃ x u, K.IsA l i x ∧ K.Fr s x u ∧ truncateHash u = t}

/-- Payloads of fresh inputs one step below the word. -/
def BPay (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {v | ∃ x u, K.IsB l i v x ∧ K.Fr s x u}

/-- Payloads of fresh inputs one step below the word whose answer is the frontier. -/
def ContactB (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {v | ∃ x u, K.IsB l i v x ∧ K.Fr s x u ∧ truncateHash u = K.front l i}

/-- Digests decoding to a unit neighbour of the prepared word lowering one chain. -/
noncomputable def markSet (l : OtsKey) (i : ChainIndex) : Finset Digest :=
  decodingDigests (unitNeighbors (K.w l) i)

/-- Digests decoding to a unit neighbour of the prepared word. -/
noncomputable def markAll (l : OtsKey) : Finset Digest := decodingDigests (allUnitNeighbors (K.w l))

/-- A fresh encoding answer of the leaf, at a 16-byte message as every verifier encodes, decodes to
a unit neighbour lowering the chain. -/
def Marker (s : St) (l : OtsKey) (i : ChainIndex) : Prop :=
  ∃ msg ctr u, msg.length = 16 ∧ K.Fr s (Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) u ∧
    truncateHash u ∈ K.markSet l i

/-- The WOTS events of a leaf: an observed contact, a contact at a marked chain, or contacts at
two chains. -/
def BadLeaf (s : St) (l : OtsKey) : Prop :=
  (∃ i, (K.ContactB s l i ∩ K.AAns s l i).Nonempty) ∨
  (∃ i, (K.ContactB s l i).Nonempty ∧ K.Marker s l i) ∨
  (∃ i i', i ≠ i' ∧ (K.ContactB s l i).Nonempty ∧ (K.ContactB s l i').Nonempty)

def WotsBad (s : St) : Prop := ∃ l, Retained K.p l ∧ K.BadLeaf s l

/-- A fresh entry of a FORS leaf query. -/
def FE (s : St) (f : FIn) : Prop := ∃ u, K.Fr s (f.input K.p) u

/-- A decided FORS contact: a fresh leaf answer equal to the exposed value it writes. -/
def FC (s : St) (f : FIn) : Prop :=
  ∃ u w, K.Fr s (f.input K.p) u ∧ s.known f.outC = some w ∧ truncateHash u = w

/-- A latent FORS leaf query: a fresh query whose written coordinate is not exposed yet. -/
def Lat (s : St) (f : FIn) : Prop := K.FE s f ∧ s.known f.outC = none

/-- The query carries a guess record: its read coordinate was unexposed when it was asked. -/
def Recd (s : St) (f : FIn) : Prop := (f.inC, f.v) ∈ s.guesses

/-- The decided bad event. -/
def Bad (s : St) : Prop := Realized K.tg K.initial s ∨ K.WotsBad s

/-- Some retained key without a WOTS event has a marker or a contact. -/
def Armed (s : St) : Prop :=
  ∃ l, Retained K.p l ∧ ¬K.BadLeaf s l ∧ ((∃ i, K.Marker s l i) ∨ ∃ i, (K.ContactB s l i).Nonempty)

/-- Contacts at a leaf without a WOTS event. -/
noncomputable def leafCount (s : St) (l : OtsKey) : ℝ≥0∞ :=
  if K.BadLeaf s l then 0 else ∑ i, ((K.ContactB s l i).encard : ℝ≥0∞)

noncomputable def contactCount (s : St) : ℝ≥0∞ := ∑ l, if Retained K.p l then K.leafCount s l else 0

/-- Inputs two steps below the word whose answer is no payload one step below. -/
def UAset (s : St) : Set HashInput :=
  {x | ∃ l i u, Retained K.p l ∧ K.IsA l i x ∧ K.Fr s x u ∧ truncateHash u ∉ K.BPay s l i}

/-- The contact weight of a FORS leaf query: one for a decided contact, `2^-128` for a latent
query, zero otherwise. -/
noncomputable def cw (s : St) (f : FIn) : ℝ≥0∞ := if K.FC s f then 1 else if K.Lat s f then ν else 0

/-- Weighted contacts without a guess record. -/
noncomputable def ng (s : St) : ℝ≥0∞ := ∑ f, if Recd s f then 0 else K.cw s f

/-- Weighted contacts with a guess record. -/
noncomputable def kf (s : St) : ℝ≥0∞ := ∑ f, if Recd s f then K.cw s f else 0

/-- Weighted ordered pairs of recorded contacts at different leaves of one index. -/
noncomputable def pp (s : St) : ℝ≥0∞ :=
  ∑ f, ∑ g, if Recd s f ∧ Recd s g ∧ f.Rel g then K.cw s f * K.cw s g else 0

/-- Pending debts at unexposed coordinates. -/
noncomputable def pend (s : St) : ℝ≥0∞ :=
  ∑ c : Coordinate, if s.known c = none then ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν else 0

/-- The FORS part: weighted contacts without record and half the weighted pairs. -/
noncomputable def latent (s : St) : ℝ≥0∞ := K.ng s + K.pp s / 2

/-- The armed rate. -/
noncomputable def vrate (s : St) : ℝ≥0∞ := if K.Armed s then 2 else ENNReal.ofReal K.ρ

/-- The rate per remaining unit of budget. -/
noncomputable def rate (s : St) : ℝ≥0∞ := K.vrate s + 64 * K.contactCount s + K.kf s

noncomputable def done (s : St) : ℝ≥0∞ := if K.Bad s then 1 else 0

/-- **The potential.** The decided bad event, the pending debts, the weighted FORS contacts
without guess record and pairs of recorded ones, half a unit per input two steps below the word
whose answer is no payload one step below, and the remaining budget at the rate: 2 when armed and
`ρ` otherwise, 64 per contact at a leaf without a WOTS event, and the weighted recorded FORS
contacts. -/
noncomputable def pot (y : ℕ) (s : St) : ℝ≥0∞ :=
  K.done s + K.pend s + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + ((y : ℝ≥0∞) * ν) * K.rate s

/-- The potential, infinite above the total budget. -/
noncomputable def potCap (total y : ℕ) (s : St) : ℝ≥0∞ := if y ≤ total then K.pot y s else ⊤

/-- A FORS contact against a completed table. -/
def FCT (T : Coordinate → Digest) (s : St) (f : FIn) : Prop :=
  ∃ u, K.Fr s (f.input K.p) u ∧ truncateHash u = T f.outC

/-- The final payoff: a hit of the targeting, a WOTS event, or a FORS contact without guess record
or two related FORS contacts against the completed table. -/
noncomputable def payoff (T : Coordinate → Digest) (s : St) : ℝ≥0∞ :=
  if Hit K.tg K.initial T s ∨ K.WotsBad s ∨ (∃ f, K.FCT T s f ∧ ¬Recd s f) ∨
    (∃ f g, f.Rel g ∧ K.FCT T s f ∧ K.FCT T s g) then 1 else 0

/-! ### Shapes of the WOTS inputs -/

variable {K}

theorem isA_unique {l l' : OtsKey} {i i' : ChainIndex} {x : HashInput} (h : K.IsA l i x) (h' : K.IsA l' i' x) :
    l = l' ∧ i = i' := by
  obtain ⟨st, pay, -, rfl⟩ := h
  obtain ⟨st', pay', -, heq⟩ := h'
  obtain ⟨hl, hi, -, -⟩ := chainInput_inj heq
  exact ⟨hl, hi⟩

theorem isB_unique {l l' : OtsKey} {i i' : ChainIndex} {v v' : Digest} {x : HashInput} (h : K.IsB l i v x)
    (h' : K.IsB l' i' v' x) : l = l' ∧ i = i' ∧ v = v' := by
  obtain ⟨st, -, rfl⟩ := h
  obtain ⟨st', -, heq⟩ := h'
  obtain ⟨hl, hi, -, hv⟩ := chainInput_inj heq
  exact ⟨hl, hi, hv⟩

theorem isB_input {l : OtsKey} {i : ChainIndex} {v : Digest} {x y : HashInput} (h : K.IsB l i v x)
    (h' : K.IsB l i v y) : x = y := by
  obtain ⟨st, hst, rfl⟩ := h
  obtain ⟨st', hst', rfl⟩ := h'
  have : st = st' := Fin.ext (by omega)
  rw [this]

theorem isA_not_isB {l l' : OtsKey} {i i' : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsA l i x)
    (h' : K.IsB l' i' v x) : False := by
  obtain ⟨st, pay, hst, rfl⟩ := h
  obtain ⟨st', hst', heq⟩ := h'
  obtain ⟨rfl, rfl, rfl, -⟩ := chainInput_inj heq
  omega

theorem isA_ne_enc {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) (l' : OtsKey) (msg : HashInput)
    (ctr : Counter) : x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr := by
  obtain ⟨st, pay, -, rfl⟩ := h
  exact chainInput_ne_enc

theorem isB_ne_enc {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) (l' : OtsKey)
    (msg : HashInput) (ctr : Counter) : x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr := by
  obtain ⟨st, -, rfl⟩ := h
  exact chainInput_ne_enc

theorem isA_ne_fleaf {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) (f : FIn) :
    x ≠ f.input K.p := by
  obtain ⟨st, pay, -, rfl⟩ := h
  exact chainInput_ne_fleaf

theorem isB_ne_fleaf {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) (f : FIn) :
    x ≠ f.input K.p := by
  obtain ⟨st, -, rfl⟩ := h
  exact chainInput_ne_fleaf

/-! ### Fresh entries after a store -/

section Store

variable {s : St} {x : HashInput} (u : HashOutput)

theorem fr_store (hx : s.cache x = none) (hi : K.initial x = none) {y : HashInput} {v : HashOutput} :
    K.Fr (s.store x u) y v ↔ K.Fr s y v ∨ (y = x ∧ v = u) := by
  unfold Fr
  by_cases hy : y = x
  · subst hy
    have hself : (s.store y u).cache y = some u := by simp [DebtState.store]
    rw [hself, hx]
    constructor
    · rintro ⟨h, -⟩
      exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · cases h
      · exact ⟨rfl, hi⟩
  · rw [HiddenDebt.store_cache_ne s x y hy u]
    simp [hy]

theorem fr_store_of (hx : s.cache x = none) (hi : K.initial x = none) {y : HashInput} {v : HashOutput}
    (h : K.Fr s y v) : K.Fr (s.store x u) y v :=
  (fr_store u hx hi).2 (Or.inl h)

theorem aAns_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.AAns (s.store x u) l i =
      if K.IsA l i x then insert (truncateHash u) (K.AAns s l i) else K.AAns s l i := by
  ext t
  simp only [AAns, Set.mem_ofPred_eq, fr_store u hx hi]
  split_ifs with hA
  · simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, v, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
      · exact Or.inr ⟨y, v, hy, hfr, ht⟩
      · exact Or.inl ht.symm
    · rintro (rfl | ⟨y, v, hy, hfr, ht⟩)
      · exact ⟨x, u, hA, Or.inr ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨y, v, hy, Or.inl hfr, ht⟩
  · constructor
    · rintro ⟨y, v, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
      · exact ⟨y, v, hy, hfr, ht⟩
      · exact absurd hy hA
    · rintro ⟨y, v, hy, hfr, ht⟩
      exact ⟨y, v, hy, Or.inl hfr, ht⟩

theorem bPay_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.BPay (s.store x u) l i = K.BPay s l i ∪ {v | K.IsB l i v x} := by
  ext v
  simp only [BPay, Set.mem_union, Set.mem_ofPred_eq, fr_store u hx hi]
  constructor
  · rintro ⟨y, w, hy, (hfr | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨y, w, hy, hfr⟩
    · exact Or.inr hy
  · rintro (⟨y, w, hy, hfr⟩ | hv)
    · exact ⟨y, w, hy, Or.inl hfr⟩
    · exact ⟨x, u, hv, Or.inr ⟨rfl, rfl⟩⟩

theorem contactB_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.ContactB (s.store x u) l i =
      K.ContactB s l i ∪ {v | K.IsB l i v x ∧ truncateHash u = K.front l i} := by
  ext v
  simp only [ContactB, Set.mem_union, Set.mem_ofPred_eq, fr_store u hx hi]
  constructor
  · rintro ⟨y, w, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
    · exact Or.inl ⟨y, w, hy, hfr, ht⟩
    · exact Or.inr ⟨hy, ht⟩
  · rintro (⟨y, w, hy, hfr, ht⟩ | ⟨hv, ht⟩)
    · exact ⟨y, w, hy, Or.inl hfr, ht⟩
    · exact ⟨x, u, hv, Or.inr ⟨rfl, rfl⟩, ht⟩

theorem marker_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.Marker (s.store x u) l i ↔ K.Marker s l i ∨
      ((∃ msg ctr, msg.length = 16 ∧ x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) ∧
        truncateHash u ∈ K.markSet l i) := by
  simp only [Marker, fr_store u hx hi]
  constructor
  · rintro ⟨msg, ctr, w, hlen, (hfr | ⟨hxe, rfl⟩), hm⟩
    · exact Or.inl ⟨msg, ctr, w, hlen, hfr, hm⟩
    · exact Or.inr ⟨⟨msg, ctr, hlen, hxe.symm⟩, hm⟩
  · rintro (⟨msg, ctr, w, hlen, hfr, hm⟩ | ⟨⟨msg, ctr, hlen, rfl⟩, hm⟩)
    · exact ⟨msg, ctr, w, hlen, Or.inl hfr, hm⟩
    · exact ⟨msg, ctr, u, hlen, Or.inr ⟨rfl, rfl⟩, hm⟩

theorem fe_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.FE (s.store x u) f ↔ K.FE s f ∨ x = f.input K.p := by
  simp only [FE, fr_store u hx hi]
  constructor
  · rintro ⟨w, (hfr | ⟨hxe, rfl⟩)⟩
    · exact Or.inl ⟨w, hfr⟩
    · exact Or.inr hxe.symm
  · rintro (⟨w, hfr⟩ | rfl)
    · exact ⟨w, Or.inl hfr⟩
    · exact ⟨u, Or.inr ⟨rfl, rfl⟩⟩

theorem fc_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.FC (s.store x u) f ↔ K.FC s f ∨
      (x = f.input K.p ∧ ∃ w, s.known f.outC = some w ∧ truncateHash u = w) := by
  have hk : (s.store x u).known = s.known := rfl
  simp only [FC, fr_store u hx hi, hk]
  constructor
  · rintro ⟨w, w', (hfr | ⟨hxe, rfl⟩), hkn, ht⟩
    · exact Or.inl ⟨w, w', hfr, hkn, ht⟩
    · exact Or.inr ⟨hxe.symm, w', hkn, ht⟩
  · rintro (⟨w, w', hfr, hkn, ht⟩ | ⟨rfl, w', hkn, ht⟩)
    · exact ⟨w, w', Or.inl hfr, hkn, ht⟩
    · exact ⟨u, w', Or.inr ⟨rfl, rfl⟩, hkn, ht⟩

theorem lat_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.Lat (s.store x u) f ↔ K.Lat s f ∨ (x = f.input K.p ∧ s.known f.outC = none) := by
  have hk : (s.store x u).known = s.known := rfl
  simp only [Lat, fe_store u hx hi, hk]
  tauto

theorem bPay_mono (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.BPay s l i ⊆ K.BPay (s.store x u) l i := by
  rw [bPay_store u hx hi]
  exact Set.subset_union_left

theorem uaSet_store (hx : s.cache x = none) (hi : K.initial x = none) :
    K.UAset (s.store x u) ⊆ insert x (K.UAset s) := by
  rintro y ⟨l, i, w, hl, hA, hfr, hnot⟩
  rcases (fr_store u hx hi).1 hfr with hfr | ⟨rfl, rfl⟩
  · exact Or.inr ⟨l, i, w, hl, hA, hfr, fun h => hnot (bPay_mono u hx hi l i h)⟩
  · exact Or.inl rfl

theorem uaSet_store_of_not (hx : s.cache x = none) (hi : K.initial x = none)
    (hA : ∀ l i, Retained K.p l → ¬K.IsA l i x) : K.UAset (s.store x u) ⊆ K.UAset s := by
  intro y hy
  rcases uaSet_store u hx hi hy with rfl | h
  · obtain ⟨l, i, w, hl, hA', -⟩ := hy
    exact absurd hA' (hA l i hl)
  · exact h

/-- A fresh input one step below the word has a fresh payload. -/
theorem not_mem_bPay (hx : s.cache x = none) {l : OtsKey} {i : ChainIndex} {v : Digest} (hB : K.IsB l i v x) :
    v ∉ K.BPay s l i := by
  rintro ⟨y, w, hy, hfr, -⟩
  rw [← isB_input hB hy, hx] at hfr
  cases hfr

theorem contactB_subset_bPay (l : OtsKey) (i : ChainIndex) : K.ContactB s l i ⊆ K.BPay s l i := by
  rintro v ⟨y, w, hy, hfr, -⟩
  exact ⟨y, w, hy, hfr⟩

end Store

/-! ### Leaf-local data -/

/-- A leaf without a WOTS event that has a marker or a contact. -/
def ArmedAt (s : St) (l : OtsKey) : Prop :=
  ¬K.BadLeaf s l ∧ ((∃ i, K.Marker s l i) ∨ ∃ i, (K.ContactB s l i).Nonempty)

/-- Two states agree at a leaf. -/
def SameLeaf (s s' : St) (l : OtsKey) : Prop :=
  (∀ i, K.ContactB s' l i = K.ContactB s l i) ∧ (∀ i, K.AAns s' l i = K.AAns s l i) ∧
    (∀ i, K.Marker s' l i ↔ K.Marker s l i)

theorem badLeaf_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.BadLeaf s' l ↔ K.BadLeaf s l := by
  obtain ⟨hc, ha, hm⟩ := h
  simp only [BadLeaf, hc, ha, hm]

theorem armedAt_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.ArmedAt s' l ↔ K.ArmedAt s l := by
  have hb := badLeaf_congr h
  obtain ⟨hc, -, hm⟩ := h
  simp only [ArmedAt, hb, hc, hm]

theorem leafCount_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.leafCount s' l = K.leafCount s l := by
  have hb := badLeaf_congr h
  obtain ⟨hc, -, -⟩ := h
  simp only [leafCount, hb, hc]

/-- Away from one leaf, the WOTS aggregates follow that leaf. -/
theorem wotsBad_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained K.p l → l ≠ l₀ → K.SameLeaf s s' l)
    (hw : K.WotsBad s') : K.WotsBad s ∨ (Retained K.p l₀ ∧ K.BadLeaf s' l₀) := by
  obtain ⟨l, hl, hb⟩ := hw
  by_cases hll : l = l₀
  · subst hll
    exact Or.inr ⟨hl, hb⟩
  · exact Or.inl ⟨l, hl, (badLeaf_congr (h l hl hll)).1 hb⟩

theorem armed_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained K.p l → l ≠ l₀ → K.SameLeaf s s' l)
    (ha : K.Armed s') : K.Armed s ∨ (Retained K.p l₀ ∧ K.ArmedAt s' l₀) := by
  obtain ⟨l, hl, hb⟩ := ha
  by_cases hll : l = l₀
  · subst hll
    exact Or.inr ⟨hl, hb⟩
  · exact Or.inl ⟨l, hl, (armedAt_congr (h l hl hll)).1 hb⟩

theorem contactCount_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained K.p l → l ≠ l₀ → K.SameLeaf s s' l)
    (d : ℝ≥0∞) (hd : Retained K.p l₀ → K.leafCount s' l₀ ≤ K.leafCount s l₀ + d) :
    K.contactCount s' ≤ K.contactCount s + d := by
  unfold contactCount
  calc ∑ l, (if Retained K.p l then K.leafCount s' l else 0)
      ≤ ∑ l, ((if Retained K.p l then K.leafCount s l else 0) + if l = l₀ then d else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : Retained K.p l
        · rw [ite_eq_left hl, ite_eq_left hl]
          by_cases hll : l = l₀
          · subst hll
            rw [ite_eq_left rfl]
            exact hd hl
          · rw [ite_eq_right hll, add_zero, leafCount_congr (h l hl hll)]
        · rw [ite_eq_right hl, ite_eq_right hl, zero_add]
          exact bot_le
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, ite_eq_left (Finset.mem_univ _)]

/-- With every retained key unchanged, the WOTS aggregates are unchanged. -/
theorem wots_of_allSame {s s' : St} (h : ∀ l, Retained K.p l → K.SameLeaf s s' l) :
    (K.WotsBad s' ↔ K.WotsBad s) ∧ (K.Armed s' ↔ K.Armed s) ∧ K.contactCount s' = K.contactCount s := by
  refine ⟨⟨fun ⟨l, hl, hb⟩ => ⟨l, hl, (badLeaf_congr (h l hl)).1 hb⟩,
    fun ⟨l, hl, hb⟩ => ⟨l, hl, (badLeaf_congr (h l hl)).2 hb⟩⟩,
    ⟨fun ⟨l, hl, hb⟩ => ⟨l, hl, (armedAt_congr (h l hl)).1 hb⟩,
      fun ⟨l, hl, hb⟩ => ⟨l, hl, (armedAt_congr (h l hl)).2 hb⟩⟩, ?_⟩
  unfold contactCount
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : Retained K.p l
  · rw [ite_eq_left hl, ite_eq_left hl, leafCount_congr (h l hl)]
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- Under a store, a leaf is unchanged when the input is not of its WOTS shapes. -/
theorem sameLeaf_store {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (l : OtsKey) (hA : ∀ i, ¬K.IsA l i x) (hB : ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ msg ctr, msg.length = 16 → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) :
    K.SameLeaf s (s.store x u) l := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [contactB_store u hx hi]
    refine Set.union_eq_left.2 fun v hv => absurd hv.1 (hB i v)
  · rw [aAns_store u hx hi, ite_eq_right (hA i)]
  · rw [marker_store u hx hi]
    exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, hlen, he⟩, _⟩ => hE msg ctr hlen he, Or.inl⟩

/-- Monotonicity of a leaf's WOTS event under a store. -/
theorem badLeaf_store_of {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) {l : OtsKey} (h : K.BadLeaf s l) : K.BadLeaf (s.store x u) l := by
  have hc : ∀ i, K.ContactB s l i ⊆ K.ContactB (s.store x u) l i := fun i => by
    rw [contactB_store u hx hi]
    exact Set.subset_union_left
  have ha : ∀ i, K.AAns s l i ⊆ K.AAns (s.store x u) l i := fun i => by
    rw [aAns_store u hx hi]
    split_ifs
    · exact Set.subset_insert _ _
    · exact le_rfl
  have hm : ∀ i, K.Marker s l i → K.Marker (s.store x u) l i := fun i h => (marker_store u hx hi l i).2 (Or.inl h)
  rcases h with ⟨i, hne⟩ | ⟨i, hne, hmk⟩ | ⟨i, i', hii, hne, hne'⟩
  · exact Or.inl ⟨i, hne.mono (Set.inter_subset_inter (hc i) (ha i))⟩
  · exact Or.inr (Or.inl ⟨i, hne.mono (hc i), hm i hmk⟩)
  · exact Or.inr (Or.inr ⟨i, i', hii, hne.mono (hc i), hne'.mono (hc i')⟩)

/-! ### The components of the potential -/

theorem done_le {s s' : St} (E : Prop) [Decidable E] (h : K.Bad s' → K.Bad s ∨ E) :
    K.done s' ≤ K.done s + (if ¬K.Bad s ∧ E then 1 else 0) := by
  unfold done
  by_cases hb' : K.Bad s'
  · rw [ite_eq_left hb']
    by_cases hb : K.Bad s
    · rw [ite_eq_left hb]
      exact le_self_add
    · rw [ite_eq_right hb, zero_add, ite_eq_left ⟨hb, (h hb').resolve_left hb⟩]
  · rw [ite_eq_right hb']
    exact bot_le

/-- Pending debts after a fresh answer: at most one more at the input's hidden target. -/
theorem pend_store {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none) :
    K.pend (s.store x u) ≤
      K.pend s + ∑ c : Coordinate, if K.tg.kind x = .hidden c ∧ s.known c = none then ν else 0 := by
  unfold pend
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have hknown : (s.store x u).known = s.known := rfl
  rw [hknown, debts_store K.tg K.initial s x u hx hi]
  by_cases hc : s.known c = none
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hk : K.tg.kind x = .hidden c
    · rw [ite_eq_left hk, ite_eq_left ⟨hk, hc⟩]
      calc ((insert (K.tg.trunc u) (debts K.tg K.initial s c)).encard : ℝ≥0∞) * ν
          ≤ (((debts K.tg K.initial s c).encard : ℝ≥0∞) + 1) * ν :=
            mul_le_mul_of_nonneg_right (encard_insert_le_ennreal _ _) bot_le
        _ = _ := by rw [add_mul, one_mul]
    · have hk' : ¬(K.tg.kind x = .hidden c ∧ s.known c = none) := fun h => hk h.1
      rw [ite_eq_right hk, ite_eq_right hk', add_zero]
  · rw [ite_eq_right hc, ite_eq_right hc, zero_add]
    exact bot_le

theorem pend_store_none {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (hk : K.tg.kind x = .none) : K.pend (s.store x u) = K.pend s := by
  unfold pend
  refine Finset.sum_congr rfl fun c _ => ?_
  have hknown : (s.store x u).known = s.known := rfl
  have hk' : ¬K.tg.kind x = .hidden c := by rw [hk]; exact fun h => by cases h
  rw [hknown, debts_store K.tg K.initial s x u hx hi, ite_eq_right hk']

theorem pend_record (s : St) (g : Coordinate × Digest) : K.pend (s.record g) ≤ K.pend s + ν := by
  unfold pend
  have hknown : (s.record g).known = s.known := rfl
  calc ∑ c : Coordinate, (if (s.record g).known c = none then
          ((debts K.tg K.initial (s.record g) c).encard : ℝ≥0∞) * ν else 0)
      ≤ ∑ c : Coordinate, ((if s.known c = none then ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν else 0) +
          if c = g.1 then ν else 0) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [hknown, debts_record]
        by_cases hc : s.known c = none
        · rw [ite_eq_left hc, ite_eq_left hc]
          by_cases hcg : c = g.1
          · rw [ite_eq_left hcg, ite_eq_left hcg]
            calc ((insert g.2 (debts K.tg K.initial s c)).encard : ℝ≥0∞) * ν
                ≤ (((debts K.tg K.initial s c).encard : ℝ≥0∞) + 1) * ν :=
                  mul_le_mul_of_nonneg_right (encard_insert_le_ennreal _ _) bot_le
              _ = _ := by rw [add_mul, one_mul]
          · rw [ite_eq_right hcg, ite_eq_right hcg, add_zero]
        · rw [ite_eq_right hc, ite_eq_right hc, zero_add]
          exact bot_le
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ g.1, ite_eq_left (Finset.mem_univ _)]

/-- Exposing an unexposed coordinate settles exactly its debts. -/
theorem pend_expose (s : St) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.pend s = K.pend (s.expose c v) + ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν := by
  unfold pend
  have hpoint : ∀ c' : Coordinate,
      (if s.known c' = none then ((debts K.tg K.initial s c').encard : ℝ≥0∞) * ν else 0) =
        (if (s.expose c v).known c' = none then
          ((debts K.tg K.initial (s.expose c v) c').encard : ℝ≥0∞) * ν else 0) +
        if c' = c then ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν else 0 := by
    intro c'
    by_cases hcc : c' = c
    · subst hcc
      have hself : (s.expose c' v).known c' = some v := by simp [DebtState.expose]
      rw [ite_eq_left hc, hself, ite_eq_right (by simp), zero_add, ite_eq_left rfl]
    · have hk : (s.expose c v).known c' = s.known c' := by simp [DebtState.expose, hcc]
      rw [hk, ite_eq_right hcc, add_zero]
      rfl
  rw [Finset.sum_congr rfl fun c' _ => hpoint c', Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c,
    ite_eq_left (Finset.mem_univ _)]

/-- The first-order cost of a fresh answer: a fatal value, or a new debt at an unexposed target. -/
noncomputable def kindUnit (x : HashInput) : ℝ≥0∞ := if K.tg.kind x = .none then 0 else 1

theorem fo_mean (s : St) (x : HashInput) :
    meanD (fun t => if Fatal (K.tg.kind x) s.known t then 1 else 0) +
      (∑ c : Coordinate, if K.tg.kind x = .hidden c ∧ s.known c = none then ν else 0) ≤ ν * K.kindUnit x := by
  unfold kindUnit
  cases hk : K.tg.kind x with
  | none =>
      have h1 : (fun t : Digest => if Fatal (TargetKind.none : TargetKind Coordinate) s.known t then (1 : ℝ≥0∞)
          else 0) = fun _ => 0 := funext fun t => ite_eq_right (fun h => h)
      have h2 : ∀ c : Coordinate, ¬((TargetKind.none : TargetKind Coordinate) = .hidden c ∧ s.known c = none) :=
        fun c h => by cases h.1
      simp only [h1, h2, ite_false, Finset.sum_const_zero, add_zero, ite_true, meanD_const, mul_zero, le_refl]
  | fixed value =>
      simp only [ite_false, reduceCtorEq, mul_one]
      rw [meanD_ite_eq value (fun t => Fatal (TargetKind.fixed value) s.known t) (fun t => Iff.rfl), mul_one]
      simp
  | hidden target =>
      simp only [reduceCtorEq, ite_false, mul_one]
      have hsum : (∑ c : Coordinate, if TargetKind.hidden target = TargetKind.hidden c ∧ s.known c = none
          then ν else 0) = if s.known target = none then ν else 0 := by
        rw [Finset.sum_eq_single target]
        · simp
        · intro c _ hc
          rw [ite_eq_right]
          rintro ⟨h, -⟩
          exact hc (TargetKind.hidden.inj h).symm
        · simp
      rw [hsum]
      cases hc : s.known target with
      | none =>
          have h1 : (fun t : Digest => if Fatal (TargetKind.hidden target) s.known t then (1 : ℝ≥0∞) else 0) =
              fun _ => 0 := funext fun t => ite_eq_right (by simp [Fatal, hc])
          rw [h1, meanD_const, zero_add, ite_eq_left rfl]
      | some value =>
          rw [ite_eq_right (by simp), add_zero, meanD_ite_eq value (fun t => Fatal (TargetKind.hidden target) s.known t)
            (fun t => by simp [Fatal, hc, eq_comm]), mul_one]

/-! ### Combining the components -/

theorem ua_le_of_subset {s s' : St} (h : K.UAset s' ⊆ K.UAset s) :
    ν / 2 * ((K.UAset s').encard : ℝ≥0∞) ≤ ν / 2 * ((K.UAset s).encard : ℝ≥0∞) :=
  mul_le_mul_of_nonneg_left (ENat.toENNReal_le.2 (Set.encard_le_encard h)) bot_le

theorem ua_le_insert {s s' : St} (x : HashInput) (h : K.UAset s' ⊆ insert x (K.UAset s)) :
    ν / 2 * ((K.UAset s').encard : ℝ≥0∞) ≤ ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + ν / 2 := by
  calc ν / 2 * ((K.UAset s').encard : ℝ≥0∞) ≤ ν / 2 * (((K.UAset s).encard : ℝ≥0∞) + 1) :=
        mul_le_mul_of_nonneg_left ((ENat.toENNReal_le.2 (Set.encard_le_encard h)).trans
          (encard_insert_le_ennreal _ _)) bot_le
    _ = _ := by rw [mul_add, mul_one]

theorem ua_strict {s s' : St} {y : HashInput} (h : K.UAset s' ⊆ K.UAset s) (hy : y ∈ K.UAset s)
    (hy' : y ∉ K.UAset s') :
    ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + ν / 2 ≤ ν / 2 * ((K.UAset s).encard : ℝ≥0∞) := by
  have hsub : K.UAset s' ⊆ K.UAset s \ {y} := fun z hz => ⟨h hz, fun hzy => hy' (hzy ▸ hz)⟩
  have hcard : ((K.UAset s').encard : ℝ≥0∞) + 1 ≤ ((K.UAset s).encard : ℝ≥0∞) := by
    rw [← Set.encard_sdiff_singleton_add_one hy, ENat.toENNReal_add, ENat.toENNReal_one]
    gcongr
  calc ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + ν / 2 = ν / 2 * (((K.UAset s').encard : ℝ≥0∞) + 1) := by
        rw [mul_add, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard bot_le

theorem pot_le {s s' : St} (y : ℕ) {cr dD dP dL dU dR : ℝ≥0∞}
    (hD : K.done s' ≤ K.done s + dD) (hP : K.pend s' ≤ K.pend s + dP) (hL : K.latent s' ≤ K.latent s + dL)
    (hU : ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + cr ≤ ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + dU)
    (hR : K.rate s' ≤ K.rate s + dR) :
    K.pot y s' + cr ≤ K.pot y s + (dD + dP + dL + dU + ((y : ℝ≥0∞) * ν) * dR) := by
  unfold pot
  calc _ = K.done s' + K.pend s' + K.latent s' + (ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + cr) +
        ((y : ℝ≥0∞) * ν) * K.rate s' := by ring
    _ ≤ (K.done s + dD) + (K.pend s + dP) + (K.latent s + dL) + (ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + dU) +
        ((y : ℝ≥0∞) * ν) * (K.rate s + dR) :=
        add_le_add (add_le_add (add_le_add (add_le_add hD hP) hL) hU) (mul_le_mul_of_nonneg_left hR bot_le)
    _ = _ := by ring

/-- A fresh read: the mean potential after a pointwise bound through the truncated answer. -/
theorem mean_store (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none) (cr : ℝ≥0∞)
    (G : Digest → ℝ≥0∞) (h : ∀ u, K.pot y (s.store x u) + cr ≤ K.pot y s + G (truncateHash u)) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 + cr ≤ K.pot y s + meanD G := by
  rw [readOutside_fresh x s hx, OracleComp.tsum_prEvent_map_mul]
  calc ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * K.pot y (s.store x u) + cr
      = ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * (K.pot y (s.store x u) + cr) := by
        simp only [mul_add]
        rw [tsum_add, tsum_uniform_const]
    _ ≤ ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * (K.pot y s + G (truncateHash u)) :=
        tsum_le_tsum fun u => mul_le_mul_of_nonneg_left (h u) bot_le
    _ = K.pot y s + meanD G := by
        simp only [mul_add]
        rw [tsum_add, tsum_uniform_const, mean_trunc]

theorem vrate_le (hρ : K.ρ ≤ 2) {s s' : St} (E : Prop) [Decidable E] (h : K.Armed s' → K.Armed s ∨ E) :
    K.vrate s' ≤ K.vrate s + (if ¬K.Armed s ∧ E then ENNReal.ofReal (2 - K.ρ) else 0) := by
  have h2 : ENNReal.ofReal K.ρ ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hρ
  unfold vrate
  by_cases ha' : K.Armed s'
  · rw [ite_eq_left ha']
    by_cases ha : K.Armed s
    · rw [ite_eq_left ha]
      exact le_self_add
    · rw [ite_eq_right ha, ite_eq_left ⟨ha, (h ha').resolve_left ha⟩]
      calc (2 : ℝ≥0∞) = ENNReal.ofReal (K.ρ + (2 - K.ρ)) := by simp
        _ ≤ _ := ENNReal.ofReal_add_le
  · rw [ite_eq_right ha']
    by_cases ha : K.Armed s
    · rw [ite_eq_left ha]
      exact h2.trans le_self_add
    · rw [ite_eq_right ha]
      exact le_self_add

theorem rate_le {s s' : St} {dV dC dK : ℝ≥0∞} (hV : K.vrate s' ≤ K.vrate s + dV)
    (hC : K.contactCount s' ≤ K.contactCount s + dC) (hK : K.kf s' ≤ K.kf s + dK) :
    K.rate s' ≤ K.rate s + (dV + 64 * dC + dK) := by
  unfold rate
  calc K.vrate s' + 64 * K.contactCount s' + K.kf s'
      ≤ (K.vrate s + dV) + 64 * (K.contactCount s + dC) + (K.kf s + dK) :=
        add_le_add (add_le_add hV (mul_le_mul_of_nonneg_left hC bot_le)) hK
    _ = _ := by ring

theorem cw_congr {s s' : St} (hfr : ∀ (f : FIn) u, K.Fr s' (f.input K.p) u ↔ K.Fr s (f.input K.p) u)
    (hk : ∀ f : FIn, s'.known f.outC = s.known f.outC) (f : FIn) : K.cw s' f = K.cw s f := by
  have hFC : K.FC s' f ↔ K.FC s f := by simp only [FC, hfr, hk]
  have hLat : K.Lat s' f ↔ K.Lat s f := by simp only [Lat, FE, hfr, hk]
  simp only [cw, hFC, hLat]

/-- The FORS aggregates follow the contact weights and the guess records. -/
theorem fors_same {s s' : St} (hcw : ∀ f, K.cw s' f = K.cw s f) (hg : s'.guesses = s.guesses) :
    K.ng s' = K.ng s ∧ K.kf s' = K.kf s ∧ K.pp s' = K.pp s ∧ K.latent s' = K.latent s := by
  have hR : ∀ f, Recd s' f ↔ Recd s f := fun f => by simp only [Recd, hg]
  have h1 : K.ng s' = K.ng s := by simp only [ng, hcw, hR]
  have h3 : K.pp s' = K.pp s := by simp only [pp, hcw, hR]
  exact ⟨h1, by simp only [kf, hcw, hR], h3, by simp only [latent, h1, h3]⟩

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/FreshAnswer.lean
section

@[expose] public section

/-! One fresh answer and the linear potential, input class by input class: an input of no WOTS
or FORS shape pays its first-order hazard; a FORS leaf query adds a contact weight of mean
`2^-128`, paid as a contact without guess record, or as pairs and one more recorded contact. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

theorem rate_eq_of {s s' : St} (hA : K.Armed s' ↔ K.Armed s) (hC : K.contactCount s' = K.contactCount s)
    (hK : K.kf s' = K.kf s) : K.rate s' = K.rate s := by
  simp only [rate, vrate, hA, hC, hK]

/-- A store of an input that is no FORS leaf query keeps every FORS aggregate. -/
theorem fors_same_store {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (hF : ∀ f : FIn, x ≠ f.input K.p) :
    K.ng (s.store x u) = K.ng s ∧ K.kf (s.store x u) = K.kf s ∧ K.pp (s.store x u) = K.pp s ∧
      K.latent (s.store x u) = K.latent s :=
  K.fors_same (K.cw_congr (fun f v => by
      rw [K.fr_store u hx hi]; exact ⟨fun h => h.resolve_right fun h' => hF f h'.1.symm, Or.inl⟩)
    (fun _ => rfl)) rfl

/-- A sum over FORS leaf queries that changes at one query only, from zero. -/
theorem sum_single (F F' : FIn → ℝ≥0∞) (f : FIn) (h : ∀ g, g ≠ f → F' g = F g) (h0 : F f = 0) :
    ∑ g, F' g = ∑ g, F g + F' f := by
  rw [← Finset.add_sum_erase _ F' (Finset.mem_univ f), ← Finset.add_sum_erase _ F (Finset.mem_univ f), h0,
    zero_add, add_comm, Finset.sum_congr rfl fun g hg => h g (Finset.ne_of_mem_erase hg)]

/-- A double sum over FORS leaf queries that changes on the row and the column of one query only. -/
theorem sum_double_le (G G' : FIn → FIn → ℝ≥0∞) (f : FIn) (h : ∀ g h, g ≠ f → h ≠ f → G' g h = G g h) :
    ∑ g, ∑ h, G' g h ≤ ∑ g, ∑ h, G g h + ∑ h, G' f h + ∑ g, G' g f := by
  have hpt : ∀ g h, G' g h ≤ G g h + (if g = f then G' f h else 0) + (if h = f then G' g f else 0) := by
    intro g h'
    by_cases hg : g = f
    · subst hg
      rw [ite_eq_left rfl]
      exact le_add_right le_add_self
    · by_cases hh : h' = f
      · subst hh
        rw [ite_eq_left rfl]
        exact le_add_self
      · rw [h g h' hg hh]
        exact le_add_right le_self_add
  calc ∑ g, ∑ h, G' g h ≤ ∑ g, ∑ h, (G g h + (if g = f then G' f h else 0) + (if h = f then G' g f else 0)) :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => hpt g h
    _ = ∑ g, ∑ h, G g h + ∑ g, ∑ h, (if g = f then G' f h else 0) + ∑ g, ∑ h, (if h = f then G' g f else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        have e1 : ∑ g, ∑ h, (if g = f then G' f h else 0) = ∑ h, G' f h := by
          rw [Finset.sum_eq_single f]
          · simp
          · intro g _ hg
            simp [hg]
          · simp
        have e2 : ∑ g, ∑ h, (if h = f then G' g f else 0) = ∑ g, G' g f :=
          Finset.sum_congr rfl fun g _ => by rw [Finset.sum_ite_eq' Finset.univ f, ite_eq_left (Finset.mem_univ _)]
        rw [e1, e2]

/-- The contact weight of a new query with truncated answer `t`. -/
noncomputable def cwNew (s : St) (f : FIn) (t : Digest) : ℝ≥0∞ :=
  if s.known f.outC = none then ν else if s.known f.outC = some t then 1 else 0

theorem meanD_cwNew (s : St) (f : FIn) (C : ℝ≥0∞) : meanD (fun t => cwNew s f t * C) = ν * C := by
  unfold cwNew
  cases hk : s.known f.outC with
  | none => simp only [ite_true, meanD_const]
  | some w =>
      simp only [reduceCtorEq, ite_false, Option.some.injEq, ite_mul, one_mul, zero_mul]
      rw [meanD_ite_eq w (fun t => w = t) (fun t => eq_comm)]

theorem cw_of_not_fe {s : St} {f : FIn} (h : ¬K.FE s f) : K.cw s f = 0 := by
  have h1 : ¬K.FC s f := fun ⟨u, w, hu, _⟩ => h ⟨u, hu⟩
  have h2 : ¬K.Lat s f := fun hl => h hl.1
  simp only [cw, h1, h2, ite_false]

/-- **Other inputs.** An input of no WOTS or FORS shape (an encoding input of a message other than
16 bytes is of none) pays at most its first-order hazard. -/
theorem step_other (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none) (hi : K.initial x = none)
    (hAB : ∀ l, Retained K.p l → (∀ i, ¬K.IsA l i x) ∧ ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ l msg ctr, Retained K.p l → msg.length = 16 → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr)
    (hF : ∀ f : FIn, x ≠ f.input K.p) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 ≤ K.pot y s + ν * K.kindUnit x := by
  have h := K.mean_store y hx 0 (fun t => (if ¬K.Bad s ∧ Fatal (K.tg.kind x) s.known t then 1 else 0) +
    ∑ c : Coordinate, if K.tg.kind x = .hidden c ∧ s.known c = none then ν else 0) (fun u => ?_)
  · rw [add_zero] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [meanD_add, meanD_const]
    refine le_trans (add_le_add (meanD_mono fun t => ?_) le_rfl) (K.fo_mean s x)
    by_cases h1 : Fatal (K.tg.kind x) s.known t
    · rw [ite_eq_left h1]
      split_ifs <;> simp
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
  · set s' := s.store x u with hs'
    have hsame : ∀ l, Retained K.p l → K.SameLeaf s s' l := fun l hl =>
      K.sameLeaf_store u hx hi l (hAB l hl).1 (hAB l hl).2 (fun msg ctr hlen => hE l msg ctr hl hlen)
    obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsame
    obtain ⟨-, hKF, -, hLt⟩ := K.fors_same_store u hx hi hF
    have hL : K.latent s' ≤ K.latent s + 0 := by rw [add_zero, hLt]
    have hreal := realized_store K.tg K.initial s x u hx hi
    rw [K.trunc_eq] at hreal
    have hD := K.done_le (s := s) (s' := s') (Fatal (K.tg.kind x) s.known (truncateHash u)) (by
      rintro (hr | hw)
      · rcases hreal.1 hr with hr | hf
        · exact Or.inl (Or.inl hr)
        · exact Or.inr hf
      · exact Or.inl (Or.inr (hW.1 hw)))
    have hP := K.pend_store u hx hi
    have hU := K.ua_le_of_subset (K.uaSet_store_of_not u hx hi fun l i hl => (hAB l hl).1 i)
    have hR : K.rate s' ≤ K.rate s + 0 := by rw [add_zero, K.rate_eq_of hA hC hKF]
    have := K.pot_le (cr := 0) (dU := 0) y hD hP hL (by rw [add_zero, add_zero]; exact hU) hR
    refine this.trans (le_of_eq ?_)
    simp only [mul_zero, add_zero]

/-- **FORS leaf queries.** A fresh query adds a contact weight of mean `2^-128`: one unit of it
without a guess record, and otherwise the weighted recorded contacts it may pair with and one more
recorded contact at the remaining budget. -/
theorem step_fleaf (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxF : x = f.input K.p) (hk : K.tg.kind x = .none) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 ≤
      K.pot y s + ν * (if Recd s f then (y : ℝ≥0∞) * ν + K.kf s else 1) := by
  set C : ℝ≥0∞ := if Recd s f then (y : ℝ≥0∞) * ν + K.kf s else 1 with hCdef
  have hnotA : ∀ l i, ¬K.IsA l i x := fun l i hA => isA_ne_fleaf hA f hxF
  have hnotB : ∀ l i v, ¬K.IsB l i v x := fun l i v hB => isB_ne_fleaf hB f hxF
  have hnotFE : ¬K.FE s f := by
    rintro ⟨w, hw, -⟩
    rw [← hxF, hx] at hw
    cases hw
  have hxg : ∀ g : FIn, x = g.input K.p ↔ g = f := fun g => by
    rw [hxF]
    exact ⟨fun h => (fleaf_inj h).symm, fun h => h ▸ rfl⟩
  have h := K.mean_store y hx 0 (fun t => cwNew s f t * C) (fun u => ?_)
  · rw [add_zero, meanD_cwNew] at h
    exact h
  · set s' := s.store x u with hs'
    set t := truncateHash u with ht
    have hsame : ∀ l, Retained K.p l → K.SameLeaf s s' l := fun l _ =>
      K.sameLeaf_store u hx hi l (hnotA l) (hnotB l) (fun msg ctr _ he => enc_ne_fleaf (he.symm.trans hxF))
    obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsame
    have hRs : ∀ g, Recd s' g ↔ Recd s g := fun g => Iff.rfl
    have hfrg : ∀ (g : FIn) v, g ≠ f → (K.Fr s' (g.input K.p) v ↔ K.Fr s (g.input K.p) v) := fun g v hg => by
      rw [K.fr_store u hx hi]
      exact ⟨fun h => h.resolve_right fun h' => hg ((hxg g).1 h'.1.symm), Or.inl⟩
    have hcw : ∀ g, g ≠ f → K.cw s' g = K.cw s g := fun g hg => by
      have hFC : K.FC s' g ↔ K.FC s g := by simp only [FC, hfrg g _ hg]; rfl
      have hLat : K.Lat s' g ↔ K.Lat s g := by simp only [Lat, FE, hfrg g _ hg]; rfl
      simp only [cw, hFC, hLat]
    have hcwf : K.cw s' f = cwNew s f t := by
      have hfr : K.Fr s' (f.input K.p) u := (K.fr_store u hx hi).2 (Or.inr ⟨hxF.symm, rfl⟩)
      have huniq : ∀ v, K.Fr s' (f.input K.p) v → v = u := fun v hv => by
        rcases (K.fr_store u hx hi).1 hv with hv | ⟨-, rfl⟩
        · exact absurd ⟨v, hv⟩ hnotFE
        · rfl
      have hkn : s'.known = s.known := rfl
      unfold cw cwNew
      cases hko : s.known f.outC with
      | none =>
          have h1 : ¬K.FC s' f := fun ⟨_, w, _, hw, _⟩ => by rw [hkn, hko] at hw; cases hw
          have h2 : K.Lat s' f := ⟨⟨u, hfr⟩, by rw [hkn, hko]⟩
          simp only [h1, h2, ite_false, ite_true]
      | some w =>
          have h2 : ¬K.Lat s' f := fun hl => by
            have h3 := hl.2
            rw [hkn, hko] at h3
            cases h3
          by_cases hw : t = w
          · have h1 : K.FC s' f := ⟨u, w, hfr, by rw [hkn, hko], hw⟩
            simp only [h1, ite_true, reduceCtorEq, ite_false, hw]
          · have h1 : ¬K.FC s' f := fun ⟨v, w', hv, hw', hvw⟩ => by
              rw [huniq v hv, hkn, hko] at *
              cases hw'
              exact hw hvw
            have hne : ¬(some w = some t) := fun e => hw (Option.some.inj e).symm
            simp only [h1, h2, ite_false, reduceCtorEq, hne]
    have hcw0 : K.cw s f = 0 := K.cw_of_not_fe hnotFE
    set N := cwNew s f t with hN
    -- the three FORS sums
    have hng : K.ng s' = K.ng s + (if Recd s f then 0 else N) := by
      unfold ng
      rw [sum_single (fun g => if Recd s g then 0 else K.cw s g) (fun g => if Recd s' g then 0 else K.cw s' g) f
        (fun g hg => by simp only [hRs, hcw g hg]) (by simp only [hcw0, ite_self]), hRs, hcwf]
    have hkf : K.kf s' = K.kf s + (if Recd s f then N else 0) := by
      unfold kf
      rw [sum_single (fun g => if Recd s g then K.cw s g else 0) (fun g => if Recd s' g then K.cw s' g else 0) f
        (fun g hg => by simp only [hRs, hcw g hg]) (by simp only [hcw0, ite_self]), hRs, hcwf]
    have hrow : ∑ h, (if Recd s' f ∧ Recd s' h ∧ f.Rel h then K.cw s' f * K.cw s' h else 0) ≤
        (if Recd s f then N else 0) * K.kf s := by
      unfold kf
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hc : Recd s' f ∧ Recd s' h ∧ f.Rel h
      · rw [ite_eq_left hc, ite_eq_left (show Recd s f from hc.1), ite_eq_left (show Recd s h from hc.2.1), hcwf,
          hcw h (fun e => hc.2.2.2 (by rw [e]))]
      · rw [ite_eq_right hc]
        exact bot_le
    have hcol : ∑ g, (if Recd s' g ∧ Recd s' f ∧ g.Rel f then K.cw s' g * K.cw s' f else 0) ≤
        (if Recd s f then N else 0) * K.kf s := by
      unfold kf
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hc : Recd s' g ∧ Recd s' f ∧ g.Rel f
      · rw [ite_eq_left hc, ite_eq_left (show Recd s f from hc.2.1), ite_eq_left (show Recd s g from hc.1), hcwf,
          hcw g (fun e => hc.2.2.2 (by rw [e])), mul_comm]
      · rw [ite_eq_right hc]
        exact bot_le
    have hpp : K.pp s' ≤ K.pp s + 2 * ((if Recd s f then N else 0) * K.kf s) := by
      unfold pp
      refine (sum_double_le (fun g h => if Recd s g ∧ Recd s h ∧ g.Rel h then K.cw s g * K.cw s h else 0)
        (fun g h => if Recd s' g ∧ Recd s' h ∧ g.Rel h then K.cw s' g * K.cw s' h else 0) f
        (fun g h hg hh => by simp only [hRs, hcw g hg, hcw h hh])).trans ?_
      rw [two_mul, ← add_assoc]
      exact add_le_add (add_le_add le_rfl hrow) hcol
    have hD : K.done s' ≤ K.done s + 0 := by
      rw [add_zero]
      unfold done
      have hb : K.Bad s' → K.Bad s := by
        rintro (hr | hw)
        · exact Or.inl ((realized_store_of_none K.tg K.initial s x u hx hi hk).1 hr)
        · exact Or.inr (hW.1 hw)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hb h1) h2
      · exact bot_le
      · exact le_rfl
    have hP : K.pend s' ≤ K.pend s + 0 := by rw [add_zero, K.pend_store_none u hx hi hk]
    have hU : ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + 0 ≤ ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + 0 := by
      rw [add_zero, add_zero]
      exact K.ua_le_of_subset (K.uaSet_store_of_not u hx hi fun l i _ => hnotA l i)
    have hL : K.latent s' ≤ K.latent s + ((if Recd s f then 0 else N) + (if Recd s f then N else 0) * K.kf s) := by
      unfold latent
      rw [hng]
      have h2 : K.pp s' / 2 ≤ K.pp s / 2 + (if Recd s f then N else 0) * K.kf s := by
        calc K.pp s' / 2 ≤ (K.pp s + 2 * ((if Recd s f then N else 0) * K.kf s)) / 2 :=
              ENNReal.div_le_div_right hpp 2
          _ = _ := by
              rw [ENNReal.add_div, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      calc K.ng s + (if Recd s f then 0 else N) + K.pp s' / 2
          ≤ K.ng s + (if Recd s f then 0 else N) + (K.pp s / 2 + (if Recd s f then N else 0) * K.kf s) :=
            add_le_add le_rfl h2
        _ = _ := by ring
    have hR : K.rate s' ≤ K.rate s + (0 + 64 * 0 + (if Recd s f then N else 0)) := by
      refine K.rate_le (by rw [add_zero]; exact le_of_eq (by simp only [vrate, hA])) (by rw [add_zero, hC])
        (le_of_eq hkf)
    have := K.pot_le (cr := 0) y hD hP hL hU hR
    refine this.trans (le_of_eq ?_)
    rw [hCdef]
    split_ifs <;> ring

/-! ### Helpers for one changed leaf -/

theorem leafCount_le_of {s s' : St} {l : OtsKey} (hc : ∀ i, K.ContactB s' l i = K.ContactB s l i)
    (hb : K.BadLeaf s l → K.BadLeaf s' l) : K.leafCount s' l ≤ K.leafCount s l := by
  unfold leafCount
  by_cases h' : K.BadLeaf s' l
  · rw [ite_eq_left h']
    exact bot_le
  · rw [ite_eq_right h', ite_eq_right (fun h => h' (hb h))]
    simp only [hc, le_refl]

theorem armedAt_of_le {s s' : St} {l : OtsKey} (hc : ∀ i, K.ContactB s' l i = K.ContactB s l i)
    (hm : ∀ i, K.Marker s' l i ↔ K.Marker s l i) (hb : K.BadLeaf s l → K.BadLeaf s' l)
    (h : K.ArmedAt s' l) : K.ArmedAt s l := by
  obtain ⟨hn, hr⟩ := h
  refine ⟨fun h => hn (hb h), ?_⟩
  simpa only [hc, hm] using hr

theorem vrate_le_self (hρ : K.ρ ≤ 2) {s s' : St} (h : K.Armed s' → K.Armed s) : K.vrate s' ≤ K.vrate s := by
  have := K.vrate_le hρ False (fun h' => Or.inl (h h'))
  simpa using this

theorem meanD_sum {ι : Type} (S : Finset ι) (f : ι → Digest → ℝ≥0∞) :
    meanD (fun t => ∑ j ∈ S, f j t) = ∑ j ∈ S, meanD (f j) := by
  simp only [meanD]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem meanD_mul (c : ℝ≥0∞) (f : Digest → ℝ≥0∞) : meanD (fun t => c * f t) = c * meanD f := by
  simp only [meanD, ← Finset.mul_sum]
  ring

theorem markSet_card (l : OtsKey) (i : ChainIndex) : ((K.markSet l i).card : ℝ≥0∞) ≤ 63 := by
  have h1 := decodingDigests_card_le (unitNeighbors (K.w l) i)
  have h2 := unitNeighbors_card_le (K.w l) i
  rw [unitNeighborBound_eq] at h2
  have : (K.markSet l i).card ≤ 63 := h1.trans h2
  exact_mod_cast this

theorem markAll_card (l : OtsKey) : ((K.markAll l).card : ℝ≥0∞) ≤ 4032 := by
  have h1 := decodingDigests_card_le (allUnitNeighbors (K.w l))
  have h2 := allUnitNeighbors_card_le (K.w l)
  rw [neighborBound_eq] at h2
  have : (K.markAll l).card ≤ 4032 := h1.trans h2
  exact_mod_cast this

set_option maxRecDepth 2000 in
theorem markSet_subset (l : OtsKey) (i : ChainIndex) {t : Digest} (h : t ∈ K.markSet l i) : t ∈ K.markAll l := by
  obtain ⟨word, hw, hd⟩ := mem_decodingDigests.1 h
  exact mem_decodingDigests.2 ⟨word, mem_allUnitNeighbors.2 ⟨i, mem_unitNeighbors.1 hw⟩, hd⟩

/-! ### Inputs two steps below the word -/

/-- **Two steps below the word.** One more credit, and a two-edge completion when the answer is
the payload of a contact. -/
theorem step_A (hρ : K.ρ ≤ 2) (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none)
    (hi : K.initial x = none) {l : OtsKey} {i : ChainIndex} (hl : Retained K.p l) (hA : K.IsA l i x)
    (hk : K.tg.kind x = .none) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 ≤
      K.pot y s + (ν / 2 + ν * (if K.Bad s then 0 else ((K.ContactB s l i).encard : ℝ≥0∞))) := by
  have h := K.mean_store y hx 0 (fun t => ν / 2 + if ¬K.Bad s ∧ t ∈ K.ContactB s l i then 1 else 0)
    (fun u => ?_)
  · rw [add_zero] at h
    refine h.trans (le_of_eq ?_)
    rw [meanD_add, meanD_const, meanD_ite]
    by_cases hb : K.Bad s
    · simp [hb]
    · simp [hb]
  · set s' := s.store x u with hs'
    set t := truncateHash u with ht
    have hnotB : ∀ l' i' v', ¬K.IsB l' i' v' x := fun l' i' v' hB => isA_not_isB hA hB
    have hnotE : ∀ (l' : OtsKey) msg ctr, x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr :=
      fun l' msg ctr => isA_ne_enc hA l' msg ctr
    have hnotF : ∀ f : FIn, x ≠ f.input K.p := isA_ne_fleaf hA
    have hsame : ∀ l', Retained K.p l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (fun i' hA' => hne (isA_unique hA' hA).1) (hnotB l')
        (fun msg ctr _ => hnotE l' msg ctr)
    have hCB : ∀ i', K.ContactB s' l i' = K.ContactB s l i' := fun i' => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun v hv => absurd hv.1 (hnotB l i' v)
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, _, he⟩, _⟩ => hnotE l msg ctr he, Or.inl⟩
    have hAA : ∀ i' w, w ∈ K.AAns s' l i' → w ∈ K.AAns s l i' ∨ (i' = i ∧ w = t) := fun i' w hw => by
      rw [K.aAns_store u hx hi] at hw
      split_ifs at hw with hA'
      · rcases hw with rfl | hw
        · exact Or.inr ⟨(isA_unique hA' hA).2, rfl⟩
        · exact Or.inl hw
      · exact Or.inl hw
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    have hbad : K.BadLeaf s' l → K.BadLeaf s l ∨ t ∈ K.ContactB s l i := by
      rintro (⟨i₀, w, hw1, hw2⟩ | ⟨i₀, hne, hm⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
      · rw [hCB] at hw1
        rcases hAA i₀ w hw2 with hw2 | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl ⟨i₀, w, hw1, hw2⟩)
        · exact Or.inr hw1
      · rw [hCB] at hne
        exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, (hMk i₀).1 hm⟩))
      · rw [hCB] at h1 h2
        exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
    obtain ⟨-, hKF, -, hLt⟩ := K.fors_same_store u hx hi hnotF
    have hL : K.latent s' ≤ K.latent s + 0 := by rw [add_zero, hLt]
    have hreal := realized_store_of_none K.tg K.initial s x u hx hi hk
    have hD := K.done_le (s := s) (s' := s') (t ∈ K.ContactB s l i) (by
      rintro (hr | hw)
      · exact Or.inl (Or.inl (hreal.1 hr))
      · rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
        · exact Or.inl (Or.inr hw)
        · rcases hbad hb with hb | ht
          · exact Or.inl (Or.inr ⟨l, hl, hb⟩)
          · exact Or.inr ht)
    have hP : K.pend s' ≤ K.pend s + 0 := by rw [add_zero, K.pend_store_none u hx hi hk]
    have hU := K.ua_le_insert x (K.uaSet_store u hx hi)
    have hV := K.vrate_le_self hρ (s := s) (s' := s') fun ha => by
      rcases K.armed_of_same l hsame ha with ha | ⟨hl', ha⟩
      · exact ha
      · exact ⟨l, hl', K.armedAt_of_le hCB hMk hmono ha⟩
    have hC := K.contactCount_of_same l hsame 0 fun _ => by rw [add_zero]; exact K.leafCount_le_of hCB hmono
    have hR := K.rate_le (dV := 0) (dK := 0) (by rw [add_zero]; exact hV) hC (by rw [hKF, add_zero])
    have := K.pot_le (cr := 0) y hD hP hL (by rw [add_zero]; exact hU) hR
    refine this.trans (le_of_eq ?_)
    simp only [mul_zero, add_zero]
    ring

theorem ite_or_le (P : Prop) [Decidable P] (Q : ChainIndex → Prop) [DecidablePred Q] :
    (if P ∨ ∃ i, Q i then (1 : ℝ≥0∞) else 0) ≤ (if P then 1 else 0) + ∑ i, if Q i then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left (Or.inl hP), ite_eq_left hP]
    exact le_self_add
  · by_cases hQ : ∃ i, Q i
    · obtain ⟨i, hi⟩ := hQ
      rw [ite_eq_left (Or.inr ⟨i, hi⟩), ite_eq_right hP, zero_add]
      calc (1 : ℝ≥0∞) = if Q i then 1 else 0 := by rw [ite_eq_left hi]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if Q i then (1 : ℝ≥0∞) else 0) (fun _ _ => bot_le)
            (Finset.mem_univ i)
    · rw [ite_eq_right (by tauto)]
      exact bot_le

/-! ### Encoding inputs -/

/-- **Encoding inputs at a retained key**, of a 16-byte message. The first-order hit, a marker at a
contacted chain, and the arming by a new marker. -/
theorem step_enc (hρ : K.ρ ≤ 2) (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none)
    (hi : K.initial x = none) {l : OtsKey} {msg : HashInput} {ctr : Counter} (hl : Retained K.p l)
    (hlen : msg.length = 16) (hxE : x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 ≤ K.pot y s + (ν * K.kindUnit x +
      ν * (if K.Bad s then 0 else 63 * ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0)) +
      ν * (((y : ℝ≥0∞) * ν) * (if K.Armed s then 0 else 4032 * ENNReal.ofReal (2 - K.ρ)))) := by
  set PI := ∑ c : Coordinate, if K.tg.kind x = .hidden c ∧ s.known c = none then ν else 0 with hPI
  have h := K.mean_store y hx 0 (fun t => ((if ¬K.Bad s ∧ Fatal (K.tg.kind x) s.known t then 1 else 0) + PI) +
      (if K.Bad s then 0 else ∑ i, if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then 1 else 0) +
      ((y : ℝ≥0∞) * ν) * (if ¬K.Armed s ∧ t ∈ K.markAll l then ENNReal.ofReal (2 - K.ρ) else 0))
    (fun u => ?_)
  · rw [add_zero] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [meanD_add, meanD_add, meanD_add, meanD_const, meanD_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine le_trans (add_le_add (meanD_mono fun t => ?_) le_rfl) (K.fo_mean s x)
      by_cases h1 : Fatal (K.tg.kind x) s.known t
      · rw [ite_eq_left h1]
        split_ifs <;> simp
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    · by_cases hb : K.Bad s
      · simp only [hb, ite_true, meanD_const, mul_zero, le_refl]
      · simp only [hb, ite_false]
        rw [meanD_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hne : (K.ContactB s l i).Nonempty
        · rw [ite_eq_left hne, mul_one]
          refine (meanD_ite_le _ (K.markSet l i) (fun t ht => ht.2) 1).trans ?_
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (K.markSet_card l i) bot_le
        · rw [ite_eq_right hne, mul_zero, mul_zero]
          have h0 : (fun t => if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then (1 : ℝ≥0∞) else 0) =
              fun _ => 0 := funext fun t => ite_eq_right fun h => hne h.1
          rw [h0, meanD_const]
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      by_cases ha : K.Armed s
      · simp [ha, meanD_const]
      · simp only [ha, ite_false, not_false_eq_true, true_and]
        refine (meanD_ite_le _ (K.markAll l) (fun t ht => ht) _).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.markAll_card l) bot_le) bot_le
  · set s' := s.store x u with hs'
    set t := truncateHash u with ht
    have hnotA : ∀ l' i', ¬K.IsA l' i' x := fun l' i' hA => isA_ne_enc hA l msg ctr hxE
    have hnotB : ∀ l' i' v, ¬K.IsB l' i' v x := fun l' i' v hB => isB_ne_enc hB l msg ctr hxE
    have hnotF : ∀ f : FIn, x ≠ f.input K.p := fun _ he =>
      enc_ne_fleaf (hxE.symm.trans he)
    have hsame : ∀ l', Retained K.p l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (hnotA l') (hnotB l')
        (fun msg' ctr' _ he => hne (enc_inj (hxE.symm.trans he)).1.symm)
    have hCB : ∀ i', K.ContactB s' l i' = K.ContactB s l i' := fun i' => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun v hv => absurd hv.1 (hnotB l i' v)
    have hAAeq : ∀ i', K.AAns s' l i' = K.AAns s l i' := fun i' => by
      rw [K.aAns_store u hx hi, ite_eq_right (hnotA l i')]
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' ∨ t ∈ K.markSet l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.imp_right fun h' => h'.2, fun h => h.imp_right fun h' => ⟨⟨msg, ctr, hlen, hxE⟩, h'⟩⟩
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    have hbad : K.BadLeaf s' l → K.BadLeaf s l ∨ ∃ i, (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i := by
      rintro (⟨i₀, hw⟩ | ⟨i₀, hne, hm⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
      · rw [hCB, hAAeq] at hw
        exact Or.inl (Or.inl ⟨i₀, hw⟩)
      · rw [hCB] at hne
        rcases (hMk i₀).1 hm with hm | hm
        · exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, hm⟩))
        · exact Or.inr ⟨i₀, hne, hm⟩
      · rw [hCB] at h1 h2
        exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
    have harm : K.ArmedAt s' l → K.ArmedAt s l ∨ t ∈ K.markAll l := by
      rintro ⟨hn, hr⟩
      have hn' : ¬K.BadLeaf s l := fun h => hn (hmono h)
      rcases hr with ⟨i₀, hm⟩ | ⟨i₀, hc⟩
      · rcases (hMk i₀).1 hm with hm | hm
        · exact Or.inl ⟨hn', Or.inl ⟨i₀, hm⟩⟩
        · exact Or.inr (K.markSet_subset l i₀ hm)
      · rw [hCB] at hc
        exact Or.inl ⟨hn', Or.inr ⟨i₀, hc⟩⟩
    obtain ⟨-, hKF, -, hLt⟩ := K.fors_same_store u hx hi hnotF
    have hL : K.latent s' ≤ K.latent s + 0 := by rw [add_zero, hLt]
    have hreal := realized_store K.tg K.initial s x u hx hi
    rw [K.trunc_eq] at hreal
    have hD := K.done_le (s := s) (s' := s')
      (Fatal (K.tg.kind x) s.known t ∨ ∃ i, (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i) (by
      rintro (hr | hw)
      · rcases hreal.1 hr with hr | hf
        · exact Or.inl (Or.inl hr)
        · exact Or.inr (Or.inl hf)
      · rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
        · exact Or.inl (Or.inr hw)
        · rcases hbad hb with hb | hm
          · exact Or.inl (Or.inr ⟨l, hl, hb⟩)
          · exact Or.inr (Or.inr hm))
    have hP := K.pend_store u hx hi
    have hU := K.ua_le_of_subset (K.uaSet_store_of_not u hx hi fun l' i' _ => hnotA l' i')
    have hV := K.vrate_le hρ (s := s) (s' := s') (t ∈ K.markAll l) fun ha => by
      rcases K.armed_of_same l hsame ha with ha | ⟨hl', ha⟩
      · exact Or.inl ha
      · rcases harm ha with ha | hm
        · exact Or.inl ⟨l, hl', ha⟩
        · exact Or.inr hm
    have hC := K.contactCount_of_same l hsame 0 fun _ => by rw [add_zero]; exact K.leafCount_le_of hCB hmono
    have hR := K.rate_le (dK := 0) hV hC (by rw [hKF, add_zero])
    have := K.pot_le (cr := 0) (dU := 0) y hD hP hL (by rw [add_zero, add_zero]; exact hU) hR
    refine this.trans (add_le_add le_rfl ?_)
    simp only [mul_zero, add_zero]
    refine add_le_add ?_ le_rfl
    have hdD : (if ¬K.Bad s ∧ (Fatal (K.tg.kind x) s.known t ∨ ∃ i, (K.ContactB s l i).Nonempty ∧
        t ∈ K.markSet l i) then (1 : ℝ≥0∞) else 0) ≤ (if ¬K.Bad s ∧ Fatal (K.tg.kind x) s.known t then 1 else 0) +
        (if K.Bad s then 0 else ∑ i, if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then 1 else 0) := by
      by_cases hb : K.Bad s
      · simp [hb]
      · simp only [hb, not_false_eq_true, true_and, ite_false]
        exact ite_or_le _ _
    calc _ ≤ ((if ¬K.Bad s ∧ Fatal (K.tg.kind x) s.known t then 1 else 0) +
          (if K.Bad s then 0 else ∑ i, if (K.ContactB s l i).Nonempty ∧ t ∈ K.markSet l i then 1 else 0)) + PI :=
          add_le_add hdD le_rfl
      _ = _ := by ring

/-! ### Inputs one step below the word -/

/-- **One step below the word.** A frontier answer is a two-edge event when the payload is an
observed answer, a WOTS event at a marked or second chain, and otherwise a new contact at a
clean leaf, arming the state. An observed payload uses up one credit. -/
theorem step_B (hρ : K.ρ ≤ 2) (y : ℕ) {s : St} {x : HashInput} (hx : s.cache x = none)
    (hi : K.initial x = none) {l : OtsKey} {i : ChainIndex} {v : Digest} (hl : Retained K.p l)
    (hB : K.IsB l i v x) (hk : K.tg.kind x = .none) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y r.2 + (if v ∈ K.AAns s l i then ν / 2 else 0) ≤ K.pot y s +
      ν * (if K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
        then (if K.Bad s then 0 else 1)
        else ((y : ℝ≥0∞) * ν) * ((if K.Armed s then 0 else ENNReal.ofReal (2 - K.ρ)) + 64)) := by
  set BL := K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
    with hBL
  set c : ℝ≥0∞ := if BL then (if K.Bad s then 0 else 1)
    else ((y : ℝ≥0∞) * ν) * ((if K.Armed s then 0 else ENNReal.ofReal (2 - K.ρ)) + 64) with hc
  have h := K.mean_store y hx (if v ∈ K.AAns s l i then ν / 2 else 0)
    (fun t => if t = K.front l i then c else 0) (fun u => ?_)
  · refine h.trans (le_of_eq ?_)
    rw [meanD_ite_eq _ (fun t => t = K.front l i) (fun t => Iff.rfl)]
  · set s' := s.store x u with hs'
    set t := truncateHash u with ht
    have hnotA : ∀ l' i', ¬K.IsA l' i' x := fun l' i' hA => isA_not_isB hA hB
    have hnotE : ∀ (l' : OtsKey) msg ctr, x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr :=
      fun l' msg ctr => isB_ne_enc hB l' msg ctr
    have hnotF : ∀ f : FIn, x ≠ f.input K.p := isB_ne_fleaf hB
    have hsame : ∀ l', Retained K.p l' → l' ≠ l → K.SameLeaf s s' l' := fun l' _ hne =>
      K.sameLeaf_store u hx hi l' (hnotA l') (fun i' v' hB' => hne (isB_unique hB' hB).1)
        (fun msg ctr _ => hnotE l' msg ctr)
    have hAAeq : ∀ i', K.AAns s' l i' = K.AAns s l i' := fun i' => by
      rw [K.aAns_store u hx hi, ite_eq_right (hnotA l i')]
    have hMk : ∀ i', K.Marker s' l i' ↔ K.Marker s l i' := fun i' => by
      rw [K.marker_store u hx hi]
      exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, _, he⟩, _⟩ => hnotE l msg ctr he, Or.inl⟩
    have hCBne : ∀ i', i' ≠ i → K.ContactB s' l i' = K.ContactB s l i' := fun i' hne => by
      rw [K.contactB_store u hx hi]
      exact Set.union_eq_left.2 fun w hw => absurd (isB_unique hw.1 hB).2.1 hne
    have hCBi : K.ContactB s' l i = K.ContactB s l i ∪ {w | w = v ∧ t = K.front l i} := by
      rw [K.contactB_store u hx hi]
      congr 1
      ext w
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(isB_unique h1 hB).2.2, h2⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ hB, h2⟩⟩
    have hvCB : v ∉ K.ContactB s l i := fun h => not_mem_bPay hx hB (K.contactB_subset_bPay l i h)
    have hmono : K.BadLeaf s l → K.BadLeaf s' l := K.badLeaf_store_of u hx hi
    obtain ⟨-, hKF, -, hLt⟩ := K.fors_same_store u hx hi hnotF
    have hL : K.latent s' ≤ K.latent s + 0 := by rw [add_zero, hLt]
    have hreal := realized_store_of_none K.tg K.initial s x u hx hi hk
    have hP : K.pend s' ≤ K.pend s + 0 := by rw [add_zero, K.pend_store_none u hx hi hk]
    have hUsub : K.UAset s' ⊆ K.UAset s := K.uaSet_store_of_not u hx hi fun l' i' _ => hnotA l' i'
    have hU : ν / 2 * ((K.UAset s').encard : ℝ≥0∞) + (if v ∈ K.AAns s l i then ν / 2 else 0) ≤
        ν / 2 * ((K.UAset s).encard : ℝ≥0∞) + 0 := by
      split_ifs with hobs
      · obtain ⟨y₁, u₁, hA₁, hfr₁, ht₁⟩ := hobs
        refine (K.ua_strict hUsub (y := y₁) ?_ ?_).trans (le_of_eq (add_zero _).symm)
        · exact ⟨l, i, u₁, hl, hA₁, hfr₁, ht₁ ▸ not_mem_bPay hx hB⟩
        · rintro ⟨l₂, i₂, u₂, -, hA₂, hfr₂, hnot⟩
          obtain ⟨rfl, rfl⟩ := isA_unique hA₁ hA₂
          have hfr₁' := K.fr_store_of u hx hi hfr₁
          have hu : u₂ = u₁ := Option.some.inj (hfr₂.1.symm.trans hfr₁'.1)
          apply hnot
          rw [K.bPay_store u hx hi, hu, ht₁]
          exact Or.inr hB
      · rw [add_zero, add_zero]
        exact K.ua_le_of_subset hUsub
    by_cases hfront : t = K.front l i
    · have hCBi' : K.ContactB s' l i = insert v (K.ContactB s l i) := by
        rw [hCBi]
        ext w
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, hfront, and_true]
        exact or_comm
      have hbl : K.BadLeaf s' l ↔ BL := by
        constructor
        · rintro (⟨i₀, w, hw1, hw2⟩ | ⟨i₀, hne, hm⟩ | ⟨i₁, i₂, hne, h1, h2⟩)
          · rw [hAAeq] at hw2
            by_cases hii : i₀ = i
            · rw [hii] at hw1 hw2
              rw [hCBi'] at hw1
              rcases hw1 with rfl | hw1
              · exact Or.inr (Or.inl hw2)
              · exact Or.inl (Or.inl ⟨i, w, hw1, hw2⟩)
            · rw [hCBne i₀ hii] at hw1
              exact Or.inl (Or.inl ⟨i₀, w, hw1, hw2⟩)
          · rw [hMk] at hm
            by_cases hii : i₀ = i
            · rw [hii] at hm
              exact Or.inr (Or.inr (Or.inl hm))
            · rw [hCBne i₀ hii] at hne
              exact Or.inl (Or.inr (Or.inl ⟨i₀, hne, hm⟩))
          · by_cases h1i : i₁ = i
            · rw [h1i] at hne
              rw [hCBne i₂ (Ne.symm hne)] at h2
              exact Or.inr (Or.inr (Or.inr ⟨i₂, Ne.symm hne, h2⟩))
            · by_cases h2i : i₂ = i
              · rw [hCBne i₁ h1i] at h1
                exact Or.inr (Or.inr (Or.inr ⟨i₁, h1i, h1⟩))
              · rw [hCBne i₁ h1i] at h1
                rw [hCBne i₂ h2i] at h2
                exact Or.inl (Or.inr (Or.inr ⟨i₁, i₂, hne, h1, h2⟩))
        · rintro (hb | hobs | hm | ⟨i', hne, h'⟩)
          · exact hmono hb
          · exact Or.inl ⟨i, v, by rw [hCBi']; exact Set.mem_insert _ _, by rw [hAAeq]; exact hobs⟩
          · exact Or.inr (Or.inl ⟨i, ⟨v, by rw [hCBi']; exact Set.mem_insert _ _⟩, (hMk i).2 hm⟩)
          · exact Or.inr (Or.inr ⟨i, i', Ne.symm hne, ⟨v, by rw [hCBi']; exact Set.mem_insert _ _⟩,
              by rw [hCBne i' hne]; exact h'⟩)
      by_cases hBLc : BL
      · have hb' : K.BadLeaf s' l := hbl.2 hBLc
        have hD := K.done_le (s := s) (s' := s') True (fun _ => Or.inr trivial)
        have hV := K.vrate_le_self hρ (s := s) (s' := s') fun ha => by
          rcases K.armed_of_same l hsame ha with ha | ⟨-, hn, -⟩
          · exact ha
          · exact absurd hb' hn
        have hC := K.contactCount_of_same l hsame 0 fun _ => by
          rw [add_zero]
          unfold leafCount
          rw [ite_eq_left hb']
          exact bot_le
        have hR := K.rate_le (dV := 0) (dK := 0) (by rw [add_zero]; exact hV) hC (by rw [hKF, add_zero])
        have := K.pot_le y hD hP hL hU hR
        refine this.trans (add_le_add le_rfl (le_of_eq ?_))
        rw [ite_eq_left hfront, hc, ite_eq_left hBLc]
        by_cases hb : K.Bad s <;> simp [hb]
      · have hnb' : ¬K.BadLeaf s' l := fun h => hBLc (hbl.1 h)
        have hnb : ¬K.BadLeaf s l := fun h => hBLc (Or.inl h)
        have hD := K.done_le (s := s) (s' := s') False (by
          rintro (hr | hw)
          · exact Or.inl (Or.inl (hreal.1 hr))
          · rcases K.wotsBad_of_same l hsame hw with hw | ⟨-, hb⟩
            · exact Or.inl (Or.inr hw)
            · exact absurd hb hnb')
        have hV := K.vrate_le hρ (s := s) (s' := s') True fun _ => Or.inr trivial
        have hleaf : K.leafCount s' l = K.leafCount s l + 1 := by
          unfold leafCount
          rw [ite_eq_right hnb', ite_eq_right hnb, Fintype.sum_eq_add_sum_compl i,
            Fintype.sum_eq_add_sum_compl i (f := fun i₀ => ((K.ContactB s l i₀).encard : ℝ≥0∞)), hCBi',
            Set.encard_insert_of_notMem hvCB, ENat.toENNReal_add, ENat.toENNReal_one,
            Finset.sum_congr rfl fun i₀ hi₀ => by rw [hCBne i₀ (by simpa using hi₀)]]
          ring
        have hC := K.contactCount_of_same l hsame 1 fun _ => le_of_eq hleaf
        have hR := K.rate_le (dK := 0) hV hC (by rw [hKF, add_zero])
        have := K.pot_le y hD hP hL hU hR
        refine this.trans (add_le_add le_rfl (le_of_eq ?_))
        rw [ite_eq_left hfront, hc, ite_eq_right hBLc]
        by_cases ha : K.Armed s <;> simp [ha]
    · have hCBi' : K.ContactB s' l i = K.ContactB s l i := by
        rw [hCBi]
        ext w
        simp [hfront]
      have hsameAll : ∀ l', Retained K.p l' → K.SameLeaf s s' l' := fun l' hl' => by
        by_cases hll : l' = l
        · rw [hll]
          refine ⟨fun i' => ?_, hAAeq, hMk⟩
          by_cases hii : i' = i
          · rw [hii]
            exact hCBi'
          · exact hCBne i' hii
        · exact hsame l' hl' hll
      obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsameAll
      have hD := K.done_le (s := s) (s' := s') False (by
        rintro (hr | hw)
        · exact Or.inl (Or.inl (hreal.1 hr))
        · exact Or.inl (Or.inr (hW.1 hw)))
      have hR : K.rate s' ≤ K.rate s + 0 := by rw [add_zero, K.rate_eq_of hA hC hKF]
      have := K.pot_le y hD hP hL hU hR
      refine this.trans (add_le_add le_rfl (le_of_eq ?_))
      rw [ite_eq_right hfront]
      simp

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/Invariant.lean
section

@[expose] public section

/-! The invariant of the linear potential, the steps that do not store a fresh answer (reveals,
canonical continuations, guesses at cached inputs, cached reads), and the closing arithmetic of
each input class under the numeric conditions. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

attribute [local instance] Classical.propDecidable

/-- The numeric conditions on the plain rate `ρ`, for `x = total / 2^128`. -/
structure Numeric (ρ x : ℝ) : Prop where
  low : 3 / 2 ≤ ρ
  high : ρ ≤ 2
  enc : 1 + 4032 * (2 - ρ) * x ≤ ρ
  contact : 1 + 66 * x ≤ ρ
  small : 64 * x ≤ 1

theorem ν_eq_ofReal : ν = ENNReal.ofReal ((2 : ℝ) ^ 128)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp [ν]

theorem budget_ofReal (y : ℕ) : (y : ℝ≥0∞) * ν = ENNReal.ofReal ((y : ℝ) / 2 ^ 128) := by
  rw [ν_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

theorem budget_le_x {y total : ℕ} (hy : y ≤ total) :
    (y : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((total : ℝ) / 2 ^ 128) := by
  rw [budget_ofReal]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast hy) (by positivity))

theorem payment_eq (ρ : ℝ) : ENNReal.ofReal (ρ / 2 ^ 128) = ν * ENNReal.ofReal ρ := by
  rw [ν_eq_ofReal, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity)]

theorem mul_ofReal_le {Y : ℝ≥0∞} {x c : ℝ} (hY : Y ≤ ENNReal.ofReal x) (hx : 0 ≤ x) (_hc : 0 ≤ c) :
    Y * ENNReal.ofReal c ≤ ENNReal.ofReal (x * c) := by
  rw [ENNReal.ofReal_mul hx]
  exact mul_le_mul_of_nonneg_right hY bot_le

section Arith

variable {ρ x : ℝ} (hN : Numeric ρ x) (hx : 0 ≤ x) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal x)
include hN hx hY

theorem arith_contact : 1 + Y * (ENNReal.ofReal (2 - ρ) + 64) ≤ ENNReal.ofReal ρ := by
  have h64 : ENNReal.ofReal (2 - ρ) + 64 = ENNReal.ofReal (66 - ρ) := by
    rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by simp, ← ENNReal.ofReal_add (by linarith [hN.high]) (by norm_num)]
    ring_nf
  rw [h64]
  calc 1 + Y * ENNReal.ofReal (66 - ρ) ≤ ENNReal.ofReal 1 + ENNReal.ofReal (x * (66 - ρ)) :=
        add_le_add (by simp) (mul_ofReal_le hY hx (by linarith [hN.high]))
    _ = ENNReal.ofReal (1 + x * (66 - ρ)) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx (by linarith [hN.high]))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.contact, hN.low])

theorem arith_pair : 1 + Y ≤ ENNReal.ofReal ρ := by
  calc 1 + Y ≤ ENNReal.ofReal 1 + ENNReal.ofReal x := add_le_add (by simp) hY
    _ = ENNReal.ofReal (1 + x) := (ENNReal.ofReal_add (by norm_num) hx).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [hN.contact])

theorem arith_small : 64 * Y ≤ 1 := by
  calc 64 * Y ≤ ENNReal.ofReal 64 * ENNReal.ofReal x := mul_le_mul_of_nonneg_left hY bot_le |>.trans_eq'
        (by simp)
    _ = ENNReal.ofReal (64 * x) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hN.small
    _ = 1 := by simp

theorem arith_enc : 1 + Y * (4032 * ENNReal.ofReal (2 - ρ)) ≤ ENNReal.ofReal ρ := by
  have h : (4032 : ℝ≥0∞) * ENNReal.ofReal (2 - ρ) = ENNReal.ofReal (4032 * (2 - ρ)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h]
  calc 1 + Y * ENNReal.ofReal (4032 * (2 - ρ)) ≤ ENNReal.ofReal 1 + ENNReal.ofReal (x * (4032 * (2 - ρ))) :=
        add_le_add (by simp) (mul_ofReal_le hY hx (by linarith [hN.high]))
    _ = ENNReal.ofReal (1 + x * (4032 * (2 - ρ))) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx (by linarith [hN.high]))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.enc])

end Arith

theorem one_le_ofReal {ρ : ℝ} (h : 1 ≤ ρ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ρ := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

theorem ofReal_le_two {ρ : ℝ} (h : ρ ≤ 2) : ENNReal.ofReal ρ ≤ 2 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal h

namespace Ctx

variable (K : Ctx)

/-! ### The invariant -/

/-- Coordinates known from the start with fixed values: the chain values at and above the
prepared word of a retained key. A FORS leaf row has no such value. -/
def Anchor (c : Coordinate) : Prop := AboveWord K.p K.R c

/-- **Invariant.** The prepared cache is kept, the anchors hold their values, and every fresh
parsed input whose incoming coordinate is still unexposed carries its guess record. -/
structure Inv (s : St) : Prop where
  prepared : Prepared K.initial s
  anchored : ∀ c, K.Anchor c → s.known c = some (K.F c)
  guessed : ∀ x u q, K.Fr s x u → HiddenGraph.parse K.p (candidateActive K.p) x = some q →
    s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses

variable {K} in
theorem Inv.expose {s : St} (h : K.Inv s) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.Inv (s.expose c v) where
  prepared := h.prepared
  anchored c' hc' := by
    have hne : c' ≠ c := by
      rintro rfl
      rw [h.anchored c' hc'] at hc
      cases hc
    have hk : (s.expose c v).known c' = s.known c' := by simp [DebtState.expose, hne]
    rw [hk]
    exact h.anchored c' hc'
  guessed x u q hfr hp hk := by
    refine h.guessed x u q hfr hp ?_
    by_cases hne : q.1.inputCoordinate = c
    · rw [hne]
      exact hc
    · have hk' : (s.expose c v).known q.1.inputCoordinate = s.known q.1.inputCoordinate := by
        simp [DebtState.expose, hne]
      rw [← hk']
      exact hk

variable {K} in
theorem Inv.record {s : St} (h : K.Inv s) (g : Coordinate × Digest) : K.Inv (s.record g) where
  prepared := h.prepared
  anchored := h.anchored
  guessed x u q hfr hp hk := List.mem_cons_of_mem _ (h.guessed x u q hfr hp hk)

variable {K} in
theorem Inv.store {s : St} (h : K.Inv s) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (hguess : ∀ q, HiddenGraph.parse K.p (candidateActive K.p) x = some q →
      s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses) :
    K.Inv (s.store x u) where
  prepared := prepared_store K.initial s h.prepared x u hx
  anchored := h.anchored
  guessed y w q hfr hp hk := by
    have hi := initial_none_of_fresh K.initial s h.prepared x hx
    rcases (K.fr_store u hx hi).1 hfr with hfr | ⟨rfl, -⟩
    · exact h.guessed y w q hfr hp hk
    · exact hguess q hp hk

/-! ### Steps without a fresh answer -/

theorem pot_succ (y : ℕ) (s : St) : K.pot (y + 1) s = K.pot y s + ν * K.rate s := by
  unfold pot
  push_cast
  ring

theorem pot_mono {y y' : ℕ} (h : y ≤ y') (s : St) : K.pot y s ≤ K.pot y' s := by
  unfold pot
  gcongr

theorem vrate_ge (hρ : K.ρ ≤ 2) (s : St) : ENNReal.ofReal K.ρ ≤ K.vrate s := by
  unfold vrate
  split_ifs
  · exact ofReal_le_two hρ
  · exact le_rfl

theorem vrate_le_rate (s : St) : K.vrate s ≤ K.rate s := by
  unfold rate
  rw [add_assoc]
  exact le_self_add

/-- A cached read: the step pays the digest baseline from the rate. -/
theorem pot_same (hρ : K.ρ ≤ 2) (_hρ1 : 1 ≤ K.ρ) (y : ℕ) (s : St) (d : ℝ≥0∞) (hd : d ≤ 1) :
    K.pot y s + ν * (d * ENNReal.ofReal K.ρ) ≤ K.pot (y + 1) s := by
  rw [K.pot_succ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
  calc d * ENNReal.ofReal K.ρ ≤ 1 * ENNReal.ofReal K.ρ := mul_le_mul_of_nonneg_right hd bot_le
    _ = ENNReal.ofReal K.ρ := one_mul _
    _ ≤ _ := (K.vrate_ge hρ s).trans (K.vrate_le_rate s)

theorem bad_expose (s : St) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.Bad (s.expose c v) → K.Bad s ∨ v ∈ debts K.tg K.initial s c := by
  rintro (hr | hw)
  · rcases (realized_expose K.tg K.initial s c v hc).1 hr with hr | hv
    · exact Or.inl (Or.inl hr)
    · exact Or.inr hv
  · exact Or.inl (Or.inr hw)

theorem sum_nu_digest : ∑ _v : Digest, ν = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_digest_ennreal, mul_comm, ν_mul_space]

theorem sum_nu_ite (t : Digest) : ∑ v : Digest, ν * (if t = v then (1 : ℝ≥0∞) else 0) = ν := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ t, ite_eq_left (Finset.mem_univ _)]

theorem cw_congr1 {s s' : St} (f : FIn) (hfr : ∀ u, K.Fr s' (f.input K.p) u ↔ K.Fr s (f.input K.p) u)
    (hk : s'.known f.outC = s.known f.outC) : K.cw s' f = K.cw s f := by
  have hFC : K.FC s' f ↔ K.FC s f := by simp only [FC, hfr, hk]
  have hLat : K.Lat s' f ↔ K.Lat s f := by simp only [Lat, FE, hfr, hk]
  simp only [cw, hFC, hLat]

theorem cw_expose_ne (s : St) (c : Coordinate) (v : Digest) (f : FIn) (hf : f.outC ≠ c) :
    K.cw (s.expose c v) f = K.cw s f :=
  K.cw_congr1 f (fun _ => Iff.rfl) (by simp [DebtState.expose, hf])

/-- **Exposure keeps a contact weight in the mean.** -/
theorem mean_cw (s : St) (c : Coordinate) (hc : s.known c = none) (f : FIn) :
    ∑ v : Digest, ν * K.cw (s.expose c v) f = K.cw s f := by
  by_cases hf : f.outC = c
  · have hFC : ¬K.FC s f := fun ⟨_, w, _, hw, _⟩ => by rw [hf, hc] at hw; cases hw
    have hkv : ∀ v, (s.expose c v).known f.outC = some v := fun v => by
      rw [hf]
      simp [DebtState.expose]
    have hLat' : ∀ v, ¬K.Lat (s.expose c v) f := fun v hl => by
      have h3 := hl.2
      rw [hkv v] at h3
      cases h3
    by_cases hfe : K.FE s f
    · obtain ⟨u, hu⟩ := hfe
      have hLat : K.Lat s f := ⟨⟨u, hu⟩, by rw [hf, hc]⟩
      have hcw : K.cw s f = ν := by simp only [cw, hFC, hLat, ite_false, ite_true]
      have hcw' : ∀ v, K.cw (s.expose c v) f = if truncateHash u = v then 1 else 0 := fun v => by
        have hFC' : K.FC (s.expose c v) f ↔ truncateHash u = v := by
          constructor
          · rintro ⟨u', w, hu', hw, ht⟩
            have hfr : K.Fr s (f.input K.p) u' := hu'
            have heq : u' = u := by
              have h1 := hfr.1
              have h2 := hu.1
              rw [h1] at h2
              exact Option.some.inj h2
            rw [hkv v] at hw
            cases hw
            rw [← heq]
            exact ht
          · intro ht
            exact ⟨u, v, hu, hkv v, ht⟩
        by_cases ht : truncateHash u = v
        · simp only [cw, hFC'.2 ht, ite_true, ht]
        · simp only [cw, (not_congr hFC').2 ht, hLat' v, ite_false, ht]
      rw [hcw]
      simp only [hcw']
      exact sum_nu_ite _
    · have h0 : K.cw s f = 0 := by
        have h2 : ¬K.Lat s f := fun hl => hfe hl.1
        simp only [cw, hFC, h2, ite_false]
      have h0' : ∀ v, K.cw (s.expose c v) f = 0 := fun v => by
        have h1 : ¬K.FC (s.expose c v) f := fun ⟨u, w, hu, _⟩ => hfe ⟨u, hu⟩
        simp only [cw, h1, hLat' v, ite_false]
      simp only [h0, h0', mul_zero, Finset.sum_const_zero]
  · simp only [K.cw_expose_ne s c _ f hf]
    rw [← Finset.sum_mul, sum_nu_digest, one_mul]

/-- Exposure keeps the product of the weights of FORS leaf queries writing different coordinates in
the mean. -/
theorem mean_cw2 (s : St) (c : Coordinate) (hc : s.known c = none) (f g : FIn) (hfg : f.outC ≠ g.outC) :
    ∑ v : Digest, ν * (K.cw (s.expose c v) f * K.cw (s.expose c v) g) = K.cw s f * K.cw s g := by
  by_cases hg : g.outC = c
  · have hf : f.outC ≠ c := fun h => hfg (h.trans hg.symm)
    simp only [K.cw_expose_ne s c _ f hf]
    calc ∑ v : Digest, ν * (K.cw s f * K.cw (s.expose c v) g) = K.cw s f * ∑ v : Digest, ν * K.cw (s.expose c v) g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [K.mean_cw s c hc g]
  · simp only [K.cw_expose_ne s c _ g hg]
    calc ∑ v : Digest, ν * (K.cw (s.expose c v) f * K.cw s g) = (∑ v : Digest, ν * K.cw (s.expose c v) f) * K.cw s g := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [K.mean_cw s c hc f]

theorem mean_ng (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑ v : Digest, ν * K.ng (s.expose c v) = K.ng s := by
  unfold ng
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hr : Recd s f
  · have h' : ∀ v, Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_true, mul_zero, Finset.sum_const_zero]
  · have h' : ∀ v, ¬Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_false]
    exact K.mean_cw s c hc f

theorem mean_kf (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑ v : Digest, ν * K.kf (s.expose c v) = K.kf s := by
  unfold kf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hr : Recd s f
  · have h' : ∀ v, Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_true]
    exact K.mean_cw s c hc f
  · have h' : ∀ v, ¬Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_false, mul_zero, Finset.sum_const_zero]

theorem mean_pp (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑ v : Digest, ν * K.pp (s.expose c v) = K.pp s := by
  unfold pp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hr : Recd s f ∧ Recd s g ∧ f.Rel g
  · have h' : ∀ v, Recd (s.expose c v) f ∧ Recd (s.expose c v) g ∧ f.Rel g := fun _ => hr
    rw [ite_eq_left hr]
    rw [Finset.sum_congr rfl fun v _ => by rw [ite_eq_left (h' v)]]
    exact K.mean_cw2 s c hc f g (FIn.outC_ne_of_rel hr.2.2)
  · have h' : ∀ v, ¬(Recd (s.expose c v) f ∧ Recd (s.expose c v) g ∧ f.Rel g) := fun _ => hr
    rw [ite_eq_right hr]
    rw [Finset.sum_congr rfl fun v _ => by rw [ite_eq_right (h' v), mul_zero]]
    exact Finset.sum_const_zero

/-- **Reveal.** Sampling an unexposed coordinate settles its debts with exactly their share, and
keeps every contact weight in the mean. -/
theorem pot_expose_mean (y : ℕ) (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.pot y (s.expose c v) ≤ K.pot y s := by
  set E := ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν with hE
  have hlhs : ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.pot y (s.expose c v) =
      ∑ v : Digest, ν * K.pot y (s.expose c v) := by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun v _ => by rw [probOutput_digest]
  rw [hlhs]
  have hUA : ∀ v, K.UAset (s.expose c v) = K.UAset s := fun _ => rfl
  have hV : ∀ v, K.vrate (s.expose c v) = K.vrate s := fun _ => rfl
  have hCC : ∀ v, K.contactCount (s.expose c v) = K.contactCount s := fun _ => rfl
  have hpoint : ∀ v, K.pot y (s.expose c v) ≤
      (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) + K.pend (s.expose c v) +
        K.latent (s.expose c v) + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * (K.vrate s + 64 * K.contactCount s) + (y : ℝ≥0∞) * ν * K.kf (s.expose c v) := by
    intro v
    have hD := K.done_le (s := s) (s' := s.expose c v) (v ∈ debts K.tg K.initial s c) (K.bad_expose s c v hc)
    have hD' : K.done (s.expose c v) ≤ K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0 :=
      hD.trans (add_le_add le_rfl (by split_ifs <;> simp_all [-SampleableType.prEvent_uniformSample]))
    unfold pot rate
    rw [hUA, hV, hCC]
    calc K.done (s.expose c v) + K.pend (s.expose c v) + K.latent (s.expose c v) +
          ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
          (y : ℝ≥0∞) * ν * (K.vrate s + 64 * K.contactCount s + K.kf (s.expose c v))
        ≤ (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) + K.pend (s.expose c v) +
          K.latent (s.expose c v) + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
          (y : ℝ≥0∞) * ν * (K.vrate s + 64 * K.contactCount s + K.kf (s.expose c v)) :=
          add_le_add (add_le_add (add_le_add (add_le_add hD' le_rfl) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  have hP : ∀ v, K.pend (s.expose c v) + E = K.pend s := fun v => (K.pend_expose s c v hc).symm
  have hind : ∑ v : Digest, ν * (if v ∈ debts K.tg K.initial s c then (1 : ℝ≥0∞) else 0) = E := by
    rw [← Finset.mul_sum]
    have := meanD_ite (fun v => v ∈ debts K.tg K.initial s c) (1 : ℝ≥0∞)
    rw [meanD] at this
    rw [this, mul_one, hE, mul_comm]
    rfl
  have hconst : ∀ a : ℝ≥0∞, ∑ _v : Digest, ν * a = a := fun a => by
    rw [← Finset.sum_mul, sum_nu_digest, one_mul]
  have hpend : ∑ v : Digest, ν * K.pend (s.expose c v) + E = K.pend s := by
    calc ∑ v : Digest, ν * K.pend (s.expose c v) + E = ∑ v : Digest, ν * (K.pend (s.expose c v) + E) := by
          rw [Finset.sum_congr rfl fun v _ => mul_add ν _ E, Finset.sum_add_distrib, hconst]
      _ = ∑ v : Digest, ν * K.pend s := Finset.sum_congr rfl fun v _ => by rw [hP v]
      _ = _ := hconst _
  have hdone : ∑ v : Digest, ν * (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) = K.done s + E := by
    rw [Finset.sum_congr rfl fun v _ => mul_add ν _ _, Finset.sum_add_distrib, hconst, hind]
  have hpp2 : ∑ v : Digest, ν * (K.pp (s.expose c v) / 2) = K.pp s / 2 := by
    calc ∑ v : Digest, ν * (K.pp (s.expose c v) / 2) = (∑ v : Digest, ν * K.pp (s.expose c v)) / 2 := by
          simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [K.mean_pp s c hc]
  have hlat : ∑ v : Digest, ν * K.latent (s.expose c v) = K.latent s := by
    unfold latent
    rw [Finset.sum_congr rfl fun v _ => mul_add ν _ _, Finset.sum_add_distrib, K.mean_ng s c hc, hpp2]
  have hkf : ∑ v : Digest, ν * ((y : ℝ≥0∞) * ν * K.kf (s.expose c v)) = (y : ℝ≥0∞) * ν * K.kf s := by
    rw [← K.mean_kf s c hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  calc ∑ v : Digest, ν * K.pot y (s.expose c v)
      ≤ ∑ v : Digest, ν * ((K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) + K.pend (s.expose c v) +
        K.latent (s.expose c v) + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * (K.vrate s + 64 * K.contactCount s) + (y : ℝ≥0∞) * ν * K.kf (s.expose c v)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpoint v) bot_le
    _ = ∑ v : Digest, ν * (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) +
        ∑ v : Digest, ν * K.pend (s.expose c v) + ∑ v : Digest, ν * K.latent (s.expose c v) +
        ∑ _v : Digest, ν * (ν / 2 * ((K.UAset s).encard : ℝ≥0∞)) +
        ∑ _v : Digest, ν * ((y : ℝ≥0∞) * ν * (K.vrate s + 64 * K.contactCount s)) +
        ∑ v : Digest, ν * ((y : ℝ≥0∞) * ν * K.kf (s.expose c v)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = K.pot y s := by
        rw [hdone, hlat, hkf, hconst, hconst]
        unfold pot rate
        rw [← hpend]
        ring

/-- A guess record that is no new record of a fresh FORS leaf query keeps the FORS aggregates. -/
theorem fors_record (s : St) (g : Coordinate × Digest)
    (h : ∀ f : FIn, g = (f.inC, f.v) → K.FE s f → g ∈ s.guesses) :
    K.ng (s.record g) = K.ng s ∧ K.kf (s.record g) = K.kf s ∧ K.pp (s.record g) = K.pp s ∧
      K.latent (s.record g) = K.latent s := by
  have hcw : ∀ f, K.cw (s.record g) f = K.cw s f := fun f => K.cw_congr1 f (fun _ => Iff.rfl) rfl
  have hR : ∀ f, K.cw s f ≠ 0 → (Recd (s.record g) f ↔ Recd s f) := fun f hf => by
    have hfe : K.FE s f := by
      by_contra hne
      exact hf (K.cw_of_not_fe hne)
    simp only [Recd, DebtState.record, List.mem_cons]
    constructor
    · rintro (heq | hm)
      · rw [heq]
        exact h f heq.symm hfe
      · exact hm
    · exact Or.inr
  have hng : K.ng (s.record g) = K.ng s := by
    unfold ng
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hcw f]
    by_cases hf : K.cw s f = 0
    · simp [hf]
    · simp only [hR f hf]
  have hkf : K.kf (s.record g) = K.kf s := by
    unfold kf
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hcw f]
    by_cases hf : K.cw s f = 0
    · simp [hf]
    · simp only [hR f hf]
  have hpp : K.pp (s.record g) = K.pp s := by
    unfold pp
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
    rw [hcw f, hcw f']
    by_cases hf : K.cw s f = 0
    · simp [hf]
    · by_cases hf' : K.cw s f' = 0
      · simp [hf']
      · simp only [hR f hf, hR f' hf']
  exact ⟨hng, hkf, hpp, by simp only [latent, hng, hpp]⟩

/-- **Guess record.** Recording a guess at an unexposed coordinate adds at most one debt. -/
theorem pot_record (y : ℕ) (s : St) (g : Coordinate × Digest) (hg : s.known g.1 = none)
    (hF : ∀ f : FIn, g = (f.inC, f.v) → K.FE s f → g ∈ s.guesses) :
    K.pot y (s.record g) ≤ K.pot y s + ν := by
  obtain ⟨-, hkf, -, hlat⟩ := K.fors_record s g hF
  have hD : K.done (s.record g) ≤ K.done s := by
    have := K.done_le (s := s) (s' := s.record g) False (by
      rintro (hr | hw)
      · exact Or.inl (Or.inl ((realized_record K.tg K.initial s g hg).1 hr))
      · exact Or.inl (Or.inr hw))
    simpa using this
  have hR : K.rate (s.record g) = K.rate s := by
    unfold rate
    rw [hkf]
    rfl
  have hUA : K.UAset (s.record g) = K.UAset s := rfl
  unfold pot
  rw [hR, hUA, hlat]
  calc K.done (s.record g) + K.pend (s.record g) + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * K.rate s
      ≤ K.done s + (K.pend s + ν) + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
          (y : ℝ≥0∞) * ν * K.rate s := by
        gcongr
        exact K.pend_record s g
    _ = _ := by ring

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/Rate.lean
section

@[expose] public section

/-! The rate pays every fresh answer: for each input class, the expected increase of the
potential after one fresh answer, plus the guess it records, is at most the rate of one unit of
budget under the numeric conditions. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

attribute [local instance] Classical.propDecidable

theorem three_halves_le {ρ : ℝ} (h : 3 / 2 ≤ ρ) : (1 : ℝ≥0∞) + 2⁻¹ ≤ ENNReal.ofReal ρ := by
  have h1 : (1 : ℝ≥0∞) + 2⁻¹ = ENNReal.ofReal (3 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 2⁻¹ by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [h1]
  exact ENNReal.ofReal_le_ofReal h

namespace Ctx

variable (K : Ctx)

/-! ### Lower bounds on the rate -/

theorem rate_ge (s : St) : K.vrate s + 64 * K.contactCount s ≤ K.rate s := by
  unfold rate
  exact le_self_add

theorem rate_ge_kf (s : St) : K.vrate s + K.kf s ≤ K.rate s := by
  unfold rate
  rw [add_right_comm]
  exact le_self_add

theorem vrate_armed {s : St} (h : K.Armed s) : K.vrate s = 2 := by
  unfold vrate
  rw [ite_eq_left h]

theorem leafCount_le_contactCount (s : St) {l : OtsKey} (hl : Retained K.p l) :
    K.leafCount s l ≤ K.contactCount s := by
  unfold contactCount
  calc K.leafCount s l = if Retained K.p l then K.leafCount s l else 0 := by rw [ite_eq_left hl]
    _ ≤ _ := Finset.single_le_sum (f := fun l => if Retained K.p l then K.leafCount s l else 0)
        (fun _ _ => bot_le) (Finset.mem_univ l)

theorem encard_le_leafCount (s : St) {l : OtsKey} (hnb : ¬K.BadLeaf s l) (i : ChainIndex) :
    ((K.ContactB s l i).encard : ℝ≥0∞) ≤ K.leafCount s l := by
  unfold leafCount
  rw [ite_eq_right hnb]
  exact Finset.single_le_sum (f := fun i => ((K.ContactB s l i).encard : ℝ≥0∞)) (fun _ _ => bot_le)
    (Finset.mem_univ i)

theorem nonempty_le_leafCount (s : St) {l : OtsKey} (hnb : ¬K.BadLeaf s l) :
    ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0) ≤ K.leafCount s l := by
  unfold leafCount
  rw [ite_eq_right hnb]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hne
  · rw [← ENat.toENNReal_one, ENat.toENNReal_le]
    exact Set.one_le_encard_iff_nonempty.2 hne
  · exact bot_le

theorem not_badLeaf {s : St} (hb : ¬K.Bad s) {l : OtsKey} (hl : Retained K.p l) : ¬K.BadLeaf s l :=
  fun h => hb (Or.inr ⟨l, hl, h⟩)

theorem armed_of_contact {s : St} {l : OtsKey} (hl : Retained K.p l) (hnb : ¬K.BadLeaf s l) {i : ChainIndex}
    (hne : (K.ContactB s l i).Nonempty) : K.Armed s :=
  ⟨l, hl, hnb, Or.inr ⟨i, hne⟩⟩

theorem armed_of_marker {s : St} {l : OtsKey} (hl : Retained K.p l) (hnb : ¬K.BadLeaf s l) {i : ChainIndex}
    (hm : K.Marker s l i) : K.Armed s :=
  ⟨l, hl, hnb, Or.inl ⟨i, hm⟩⟩

/-! ### The arithmetic of each class -/

section Arith

variable {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal xr)
include hN

theorem rate_ge_rho (s : St) : ENNReal.ofReal K.ρ ≤ K.rate s :=
  (K.vrate_ge hN.high s).trans (K.vrate_le_rate s)

theorem one_le_rate (s : St) : (1 : ℝ≥0∞) ≤ K.rate s :=
  (one_le_ofReal (by linarith [hN.low])).trans (K.rate_ge_rho hN s)

theorem arithA (s : St) {l : OtsKey} (hl : Retained K.p l) (i : ChainIndex) {g : ℝ≥0∞} (hg : g ≤ 1) :
    g + 2⁻¹ + (if K.Bad s then 0 else ((K.ContactB s l i).encard : ℝ≥0∞)) ≤ K.rate s := by
  have hbase : g + 2⁻¹ ≤ ENNReal.ofReal K.ρ := (add_le_add hg le_rfl).trans (three_halves_le hN.low)
  by_cases hb : K.Bad s
  · rw [ite_eq_left hb, add_zero]
    exact hbase.trans (K.rate_ge_rho hN s)
  · rw [ite_eq_right hb]
    have hnb := K.not_badLeaf hb hl
    by_cases hne : (K.ContactB s l i).Nonempty
    · have ha := K.armed_of_contact hl hnb hne
      have hcc := (K.encard_le_leafCount s hnb i).trans (K.leafCount_le_contactCount s hl)
      calc g + 2⁻¹ + ((K.ContactB s l i).encard : ℝ≥0∞) ≤ 1 + 1 + K.contactCount s :=
            add_le_add (add_le_add hg (by norm_num)) hcc
        _ ≤ 2 + 64 * K.contactCount s := by
            rw [one_add_one_eq_two]
            gcongr
            exact le_mul_of_one_le_left bot_le (by norm_num)
        _ = K.vrate s + 64 * K.contactCount s := by rw [K.vrate_armed ha]
        _ ≤ _ := K.rate_ge s
    · have h0 : K.ContactB s l i = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      rw [h0, Set.encard_empty, ENat.toENNReal_zero, add_zero]
      exact hbase.trans (K.rate_ge_rho hN s)

include hxr hY in
theorem arithB (s : St) {l : OtsKey} (hl : Retained K.p l) (i : ChainIndex) (v : Digest) {g : ℝ≥0∞}
    (hg : g ≤ 1) :
    g + (if K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
        then (if K.Bad s then 0 else 1)
        else Y * ((if K.Armed s then 0 else ENNReal.ofReal (2 - K.ρ)) + 64)) ≤
      K.rate s + (if v ∈ K.AAns s l i then 2⁻¹ else 0) := by
  by_cases hBL : K.BadLeaf s l ∨ v ∈ K.AAns s l i ∨ K.Marker s l i ∨ ∃ i', i' ≠ i ∧ (K.ContactB s l i').Nonempty
  · rw [ite_eq_left hBL]
    by_cases hb : K.Bad s
    · rw [ite_eq_left hb, add_zero]
      exact hg.trans ((K.one_le_rate hN s).trans le_self_add)
    · rw [ite_eq_right hb]
      by_cases hobs : v ∈ K.AAns s l i
      · rw [ite_eq_left hobs]
        calc g + 1 ≤ 1 + 1 := add_le_add hg le_rfl
          _ = (1 + 2⁻¹) + 2⁻¹ := by rw [add_assoc, ENNReal.inv_two_add_inv_two]
          _ ≤ ENNReal.ofReal K.ρ + 2⁻¹ := add_le_add (three_halves_le hN.low) le_rfl
          _ ≤ _ := add_le_add (K.rate_ge_rho hN s) le_rfl
      · rw [ite_eq_right hobs, add_zero]
        have hnb := K.not_badLeaf hb hl
        have ha : K.Armed s := by
          rcases hBL with hbl | hv | hm | ⟨i', -, hne⟩
          · exact absurd hbl hnb
          · exact absurd hv hobs
          · exact K.armed_of_marker hl hnb hm
          · exact K.armed_of_contact hl hnb hne
        calc g + 1 ≤ 1 + 1 := add_le_add hg le_rfl
          _ = K.vrate s := by rw [K.vrate_armed ha, one_add_one_eq_two]
          _ ≤ _ := K.vrate_le_rate s
  · rw [ite_eq_right hBL]
    have hobs : v ∉ K.AAns s l i := fun h => hBL (Or.inr (Or.inl h))
    rw [ite_eq_right hobs, add_zero]
    by_cases ha : K.Armed s
    · rw [ite_eq_left ha, zero_add]
      calc g + Y * 64 ≤ 1 + 1 := add_le_add hg (by rw [mul_comm]; exact arith_small hN hxr hY)
        _ = K.vrate s := by rw [K.vrate_armed ha, one_add_one_eq_two]
        _ ≤ _ := K.vrate_le_rate s
    · rw [ite_eq_right ha]
      calc g + Y * (ENNReal.ofReal (2 - K.ρ) + 64) ≤ 1 + Y * (ENNReal.ofReal (2 - K.ρ) + 64) :=
            add_le_add hg le_rfl
        _ ≤ ENNReal.ofReal K.ρ := arith_contact hN hxr hY
        _ ≤ _ := K.rate_ge_rho hN s

include hxr hY in
theorem arithEnc (s : St) {l : OtsKey} (hl : Retained K.p l) {g : ℝ≥0∞} (hg : g ≤ 1) :
    g + (if K.Bad s then 0 else 63 * ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0)) +
      Y * (if K.Armed s then 0 else 4032 * ENNReal.ofReal (2 - K.ρ)) ≤ K.rate s := by
  by_cases hb : ¬K.Bad s ∧ ∃ i, (K.ContactB s l i).Nonempty
  · obtain ⟨hb, i, hne⟩ := hb
    have hnb := K.not_badLeaf hb hl
    have ha := K.armed_of_contact hl hnb hne
    rw [ite_eq_right hb, ite_eq_left ha, mul_zero, add_zero]
    have hcc := (K.nonempty_le_leafCount s hnb).trans (K.leafCount_le_contactCount s hl)
    calc g + 63 * ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0)
        ≤ 1 + 64 * K.contactCount s := add_le_add hg (mul_le_mul' (by norm_num) hcc)
      _ ≤ 2 + 64 * K.contactCount s := add_le_add (by norm_num) le_rfl
      _ = K.vrate s + 64 * K.contactCount s := by rw [K.vrate_armed ha]
      _ ≤ _ := K.rate_ge s
  · have hzero : (if K.Bad s then 0 else 63 * ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0))
        = 0 := by
      split_ifs with hb'
      · rfl
      · have : ∀ i, ¬(K.ContactB s l i).Nonempty := fun i hne => hb ⟨hb', i, hne⟩
        simp [this]
    rw [hzero, add_zero]
    by_cases ha : K.Armed s
    · rw [ite_eq_left ha, mul_zero, add_zero]
      exact hg.trans (K.one_le_rate hN s)
    · rw [ite_eq_right ha]
      calc g + Y * (4032 * ENNReal.ofReal (2 - K.ρ)) ≤ 1 + Y * (4032 * ENNReal.ofReal (2 - K.ρ)) :=
            add_le_add hg le_rfl
        _ ≤ ENNReal.ofReal K.ρ := PotentialA.arith_enc hN hxr hY
        _ ≤ _ := K.rate_ge_rho hN s

include hxr hY in
/-- A fresh FORS leaf query: its guess, and its contact weight with the pairs and the remaining budget
when it carries a record, or one unit otherwise. -/
theorem arithF (s : St) {f : FIn} {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    g + (if Recd s f then Y + K.kf s else 1) ≤ K.rate s := by
  by_cases hr : Recd s f
  · rw [ite_eq_left hr]
    calc g + (Y + K.kf s) ≤ (1 + Y) + K.kf s := by
          rw [← add_assoc]
          exact add_le_add (add_le_add hg le_rfl) le_rfl
      _ ≤ ENNReal.ofReal K.ρ + K.kf s := add_le_add (arith_pair hN hxr hY) le_rfl
      _ ≤ K.vrate s + K.kf s := add_le_add (K.vrate_ge hN.high s) le_rfl
      _ ≤ _ := K.rate_ge_kf s
  · have hg0 : g = 0 := hrec.resolve_right hr
    rw [hg0, ite_eq_right hr, zero_add]
    exact K.one_le_rate hN s

end Arith

/-! ### Second-order shapes -/

theorem secondOrder_of_isA {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) :
    SecondOrderInput K.p K.R x := by
  obtain ⟨st, pay, hst, rfl⟩ := h
  refine Or.inl ⟨l.1, l.2.1, l.2.2, i, st, pay, rfl, fun h' => ?_⟩
  have : (K.w l i).val ≤ st.val := h'.2
  omega

theorem secondOrder_of_isB {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) :
    SecondOrderInput K.p K.R x := by
  obtain ⟨st, hst, rfl⟩ := h
  refine Or.inl ⟨l.1, l.2.1, l.2.2, i, st, v, rfl, fun h' => ?_⟩
  have : (K.w l i).val ≤ st.val := h'.2
  omega

/-! ### One fresh answer, paid by the rate -/

section Fresh

variable {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) {y' : ℕ} (hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal xr)

include hN in
theorem fresh_other {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none)
    (hAB : ∀ l, Retained K.p l → (∀ i, ¬K.IsA l i x) ∧ ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ l msg ctr, Retained K.p l → msg.length = 16 → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr)
    (hF : ∀ f : FIn, x ≠ f.input K.p)
    {w : ℝ≥0∞} (hw : w + K.kindUnit x ≤ ENNReal.ofReal K.ρ) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * w ≤ K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_other y' hx hi hAB hE hF
  rw [K.pot_succ]
  calc _ ≤ K.pot y' s + ν * K.kindUnit x + ν * w := add_le_add h le_rfl
    _ = K.pot y' s + ν * (w + K.kindUnit x) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.trans (K.rate_ge_rho hN s)) bot_le)

include hN in
theorem fresh_A {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {l : OtsKey}
    {i : ChainIndex} (hl : Retained K.p l) (hA : K.IsA l i x) (hk : K.tg.kind x = .none) {g : ℝ≥0∞}
    (hg : g ≤ 1) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g ≤ K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_A hN.high y' hx hi hl hA hk
  have ha := K.arithA hN s hl i hg
  rw [K.pot_succ]
  calc _ ≤ K.pot y' s + (ν / 2 + ν * (if K.Bad s then 0 else ((K.ContactB s l i).encard : ℝ≥0∞))) + ν * g :=
        add_le_add h le_rfl
    _ = K.pot y' s + ν * (g + 2⁻¹ + (if K.Bad s then 0 else ((K.ContactB s l i).encard : ℝ≥0∞))) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)

include hN hxr hY in
theorem fresh_B {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {l : OtsKey}
    {i : ChainIndex} {v : Digest} (hl : Retained K.p l) (hB : K.IsB l i v x) (hk : K.tg.kind x = .none)
    {g : ℝ≥0∞} (hg : g ≤ 1) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g ≤ K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_B hN.high y' hx hi hl hB hk
  have ha := K.arithB hN hxr hY s hl i v hg
  set cr : ℝ≥0∞ := if v ∈ K.AAns s l i then ν / 2 else 0 with hcr
  have hcrtop : cr ≠ ⊤ := by
    rw [hcr]
    split_ifs
    · exact ENNReal.div_ne_top ν_ne_top (by norm_num)
    · exact ENNReal.zero_ne_top
  have hcr' : ν * (if v ∈ K.AAns s l i then 2⁻¹ else 0) = cr := by
    rw [hcr]
    split_ifs
    · rw [div_eq_mul_inv]
    · rw [mul_zero]
  refine (ENNReal.add_le_add_iff_right hcrtop).1 ?_
  rw [K.pot_succ]
  calc _ = (∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + cr) + ν * g := by ring
    _ ≤ _ + ν * g := add_le_add h le_rfl
    _ = K.pot y' s + ν * (g + _) := by ring
    _ ≤ K.pot y' s + ν * (K.rate s + (if v ∈ K.AAns s l i then 2⁻¹ else 0)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)
    _ = _ := by rw [mul_add, hcr', add_assoc]

include hN hxr hY in
theorem fresh_enc {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {l : OtsKey}
    {msg : HashInput} {ctr : Counter} (hl : Retained K.p l) (hlen : msg.length = 16)
    (hxE : x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) {g : ℝ≥0∞} (hg : g + K.kindUnit x ≤ 1) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g ≤ K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_enc hN.high y' hx hi hl hlen hxE
  have ha := K.arithEnc hN hxr hY s hl hg
  rw [K.pot_succ]
  calc _ ≤ _ + ν * g := add_le_add h le_rfl
    _ = K.pot y' s + ν * (g + K.kindUnit x +
        (if K.Bad s then 0 else 63 * ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0)) +
        (y' : ℝ≥0∞) * ν * (if K.Armed s then 0 else 4032 * ENNReal.ofReal (2 - K.ρ))) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)

include hN hxr hY in
theorem fresh_fleaf {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {f : FIn}
    (hxF : x = f.input K.p) (hk : K.tg.kind x = .none) {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g ≤ K.pot (y' + 1) s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_fleaf y' hx hi hxF hk
  have ha := K.arithF hN hxr hY s hg hrec
  rw [K.pot_succ]
  calc _ ≤ _ + ν * g := add_le_add h le_rfl
    _ = K.pot y' s + ν * (g + _) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)

end Fresh

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/Step.lean
section

@[expose] public section

/-! One step of the cost-level comparison against the linear potential: every input class of a
fresh answer, guesses at parsed inputs, canonical continuations, reveals, draws and ticks. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost EncodingCode

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-! The message-digest input has no address: it is told apart from a tweakable hash input by its
length, 84 bytes against `48 + payload` (`messageDigestInput_ne_tweakableHashInput`). -/

theorem msg_ne_chain {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {l : OtsKey}
    {i : ChainIndex} {st : ChainStep} {v : Digest} : x ≠ chainInput p l i st v := by
  obtain ⟨p', root, message, randomness, call, rfl⟩ := hx
  exact messageDigestInput_ne_tweakableHashInput p' p root message randomness call _
    (by rw [bytesLE_length]; omega)

/-- An encoding input of any message but a 32-byte one. An 84-byte message-digest input
`R ‖ PK.seed' ‖ root' ‖ M ‖ BE_32(call)` spells the encoding input `p ‖ ADRS ‖ M ‖ BE_32(c)` when
`R = p` and `PK.seed' ‖ root'` spells the address, so the length is needed; the potential's encoding
class has 16-byte messages only. -/
theorem msg_ne_enc {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {l : OtsKey}
    {m : HashInput} {c : Counter} (hm : m.length ≠ 32) : x ≠ Wots.encodingInput p l.1 l.2.1 l.2.2 m c := by
  obtain ⟨p', root, message, randomness, call, rfl⟩ := hx
  exact messageDigestInput_ne_tweakableHashInput p' p root message randomness call _
    (by simp only [List.length_append, bytesBE_length]; omega)

theorem msg_ne_fleaf {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {f : FIn} :
    x ≠ f.input p := by
  obtain ⟨p', root, message, randomness, call, rfl⟩ := hx
  exact messageDigestInput_ne_tweakableHashInput p' p root message randomness call _
    (by rw [bytesLE_length]; omega)

theorem input_chain (p : PublicParameter) (l : OtsKey) (i : ChainIndex) (st : ChainStep) (v : Digest) :
    HiddenGraph.input p (Address.chain l.1 l.2.1 l.2.2 i st, v) = chainInput p l i st v := rfl

theorem input_fleaf (p : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf) (v : Digest) :
    HiddenGraph.input p (Address.fleaf index κ leaf, v) = (FIn.mk index κ leaf v).input p := rfl

/-- A FORS leaf query is determined by the coordinate it reads and its payload. -/
theorem fin_eq_of_inC {f : FIn} {index : Index} {κ : FTree} {leaf : FLeaf} {v : Digest}
    (h : ((Address.fleaf index κ leaf).inputCoordinate, v) = (f.inC, f.v)) :
    f = FIn.mk index κ leaf v := by
  obtain ⟨index', κ', leaf', v'⟩ := f
  have hc : Coordinate.fors index κ leaf 0 = Coordinate.fors index' κ' leaf' 0 := congrArg Prod.fst h
  have hv : v = v' := congrArg Prod.snd h
  rw [Coordinate.fors.injEq] at hc
  obtain ⟨rfl, rfl, rfl, -⟩ := hc
  rw [hv]

namespace Ctx

variable (K : Ctx)

theorem kindUnit_le_one (x : HashInput) : K.kindUnit x ≤ 1 := by
  unfold kindUnit
  split_ifs <;> simp

theorem kindUnit_none {x : HashInput} (h : K.tg.kind x = .none) : K.kindUnit x = 0 := by
  unfold kindUnit
  rw [ite_eq_left h]

section Fresh

variable {xr : ℝ} (hN : Numeric K.ρ xr) (hxr : 0 ≤ xr) {y' : ℕ} (hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal xr)
  (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)

include hN hxr hY hsec in
/-- **A fresh answer without a guess.** -/
theorem fresh_zero {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 ≤ K.pot (y' + 1) s := by
  by_cases hA : ∃ l i, Retained K.p l ∧ K.IsA l i x
  · obtain ⟨l, i, hl, hA⟩ := hA
    simpa using K.fresh_A hN hinv hx hl hA (hsec x (K.secondOrder_of_isA hA)) (g := 0) bot_le
  by_cases hB : ∃ l i v, Retained K.p l ∧ K.IsB l i v x
  · obtain ⟨l, i, v, hl, hB⟩ := hB
    simpa using K.fresh_B hN hxr hY hinv hx hl hB (hsec x (K.secondOrder_of_isB hB)) (g := 0) bot_le
  by_cases hE : ∃ l msg ctr, Retained K.p l ∧ msg.length = 16 ∧
      x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr
  · obtain ⟨l, msg, ctr, hl, hlen, hxE⟩ := hE
    simpa using K.fresh_enc hN hxr hY hinv hx hl hlen hxE (g := 0) (by rw [zero_add]; exact K.kindUnit_le_one x)
  by_cases hF : ∃ f : FIn, x = f.input K.p
  · obtain ⟨f, hxF⟩ := hF
    simpa using K.fresh_fleaf hN hxr hY hinv hx hxF
      (hsec x (Or.inr ⟨f.index, f.κ, f.leaf, f.v, hxF⟩)) (g := 0) bot_le (Or.inl rfl)
  have h := K.fresh_other hN (y' := y') hinv hx
    (fun l hl => ⟨fun i h => hA ⟨l, i, hl, h⟩, fun i v h => hB ⟨l, i, v, hl, h⟩⟩)
    (fun l msg ctr hl hlen h => hE ⟨l, msg, ctr, hl, hlen, h⟩) (fun f h => hF ⟨f, h⟩) (w := 0)
    (by rw [zero_add]; exact (K.kindUnit_le_one x).trans (one_le_ofReal (by linarith [hN.low])))
  simpa using h

include hN in
/-- **A fresh message-digest query** pays the baseline from the rate. -/
theorem fresh_digest (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none) {s : St} (hinv : K.Inv s)
    {x : HashInput} (hx : s.cache x = none) (hd : ForsSigner.IsMsgInput x) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * ENNReal.ofReal K.ρ ≤ K.pot (y' + 1) s := by
  refine K.fresh_other hN hinv hx (fun l _ => ⟨fun i h => ?_, fun i v h => ?_⟩)
    (fun l msg ctr _ hlen h => msg_ne_enc hd (by omega) h) (fun f h => msg_ne_fleaf hd h)
    (by rw [K.kindUnit_none (hmsg x hd), add_zero])
  · obtain ⟨st, pay, -, h⟩ := h
    exact msg_ne_chain hd h
  · obtain ⟨st, -, h⟩ := h
    exact msg_ne_chain hd h

include hN hxr hY hsec in
/-- **A guess at a fresh parsed input.** The guess pays one unit, the answer its class. -/
theorem guess_fresh {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive K.p) x = some q) (hk : s.known q.1.inputCoordinate = none) :
    ∑' r, Pr{let y ← readOutside x (s.record (q.1.inputCoordinate, q.2))}[y = r] * K.pot y' r.2 ≤
      K.pot (y' + 1) s := by
  obtain ⟨rfl, hact⟩ := (parse_some_iff _ _ x q).1 hp
  obtain ⟨addr, v⟩ := q
  have hinv₁ := hinv.record (addr.inputCoordinate, v)
  have hx₁ : (s.record (addr.inputCoordinate, v)).cache (HiddenGraph.input K.p (addr, v)) = none := hx
  suffices main : ∑' r, Pr{let x ← (readOutside (HiddenGraph.input K.p (addr, v))
        (s.record (addr.inputCoordinate, v)))}[x = r] * K.pot y' r.2 + ν * 1 ≤
        K.pot (y' + 1) (s.record (addr.inputCoordinate, v)) ∧
      (∀ f : FIn, (addr.inputCoordinate, v) = (f.inC, f.v) → K.FE s f → (addr.inputCoordinate, v) ∈ s.guesses) by
    have hrec := K.pot_record (y' + 1) s (addr.inputCoordinate, v) hk main.2
    rw [mul_one] at main
    exact (ENNReal.add_le_add_iff_right ν_ne_top).1 (main.1.trans hrec)
  cases addr with
  | chain lay tree leaf chain step =>
      have hl : Retained K.p (lay, tree, leaf) := hact
      have hKF : ∀ f : FIn, ((Address.chain lay tree leaf chain step).inputCoordinate, v) = (f.inC, f.v) →
          K.FE s f → ((Address.chain lay tree leaf chain step).inputCoordinate, v) ∈ s.guesses :=
        fun f hg _ => by
          have := congrArg Prod.fst hg
          cases this
      refine ⟨?_, hKF⟩
      have hnot : ¬(K.w (lay, tree, leaf) chain).val ≤ step.val := by
        intro hle
        have hanc : K.Anchor (Address.chain lay tree leaf chain step).inputCoordinate := ⟨hl, hle⟩
        rw [hinv.anchored _ hanc] at hk
        cases hk
      have hsecx : SecondOrderInput K.p K.R (chainInput K.p (lay, tree, leaf) chain step v) :=
        Or.inl ⟨lay, tree, leaf, chain, step, v, rfl, fun h => hnot h.2⟩
      have hkind := hsec _ hsecx
      rw [input_chain (l := (lay, tree, leaf))] at hx₁ ⊢
      by_cases h1 : step.val + 1 = (K.w (lay, tree, leaf) chain).val
      · exact K.fresh_B hN hxr hY hinv₁ hx₁ hl ⟨step, h1, rfl⟩ hkind le_rfl
      by_cases h2 : step.val + 2 = (K.w (lay, tree, leaf) chain).val
      · exact K.fresh_A hN hinv₁ hx₁ hl ⟨step, v, h2, rfl⟩ hkind le_rfl
      refine K.fresh_other hN hinv₁ hx₁ (fun l' _ => ⟨fun i' hA => ?_, fun i' v' hB => ?_⟩)
        (fun l' msg ctr _ _ => chainInput_ne_enc) (fun _ => chainInput_ne_fleaf)
        (by rw [K.kindUnit_none hkind, add_zero]; exact one_le_ofReal (by linarith [hN.low]))
      · obtain ⟨st', pay', hst', heq⟩ := hA
        obtain ⟨rfl, rfl, rfl, -⟩ := chainInput_inj heq
        exact h2 hst'
      · obtain ⟨st', hst', heq⟩ := hB
        obtain ⟨rfl, rfl, rfl, -⟩ := chainInput_inj heq
        exact h1 hst'
  | fleaf index κ leaf =>
      have hKF : ∀ f : FIn, ((Address.fleaf index κ leaf).inputCoordinate, v) = (f.inC, f.v) →
          K.FE s f → ((Address.fleaf index κ leaf).inputCoordinate, v) ∈ s.guesses := by
        intro f hg hfe
        exfalso
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        have h1 := hfr.1
        change s.cache (HiddenGraph.input K.p (Address.fleaf _ _ _, _)) = some w at h1
        rw [hx] at h1
        cases h1
      refine ⟨?_, hKF⟩
      have hkind := hsec _ (Or.inr ⟨index, κ, leaf, v, rfl⟩)
      rw [input_fleaf] at hx₁ ⊢
      exact K.fresh_fleaf hN hxr hY hinv₁ hx₁ rfl hkind le_rfl (Or.inr List.mem_cons_self)

end Fresh

/-- **A guess at a cached parsed input** records a guess that is already pending. -/
theorem guess_cached {xr : ℝ} (hN : Numeric K.ρ xr) (y' : ℕ) {s : St} (hinv : K.Inv s) {x : HashInput}
    {u : HashOutput} (hc : s.cache x = some u) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive K.p) x = some q) (hk : s.known q.1.inputCoordinate = none) :
    K.pot y' (s.record (q.1.inputCoordinate, q.2)) ≤ K.pot (y' + 1) s := by
  obtain ⟨rfl, -⟩ := (parse_some_iff _ _ x q).1 hp
  have hKF : ∀ f : FIn, (q.1.inputCoordinate, q.2) = (f.inC, f.v) → K.FE s f →
      (q.1.inputCoordinate, q.2) ∈ s.guesses := by
    intro f hg hfe
    obtain ⟨addr, v⟩ := q
    cases addr with
    | chain lay tree' leaf' chain step =>
        have := congrArg Prod.fst hg
        cases this
    | fleaf index κ leaf =>
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        exact hinv.guessed _ w _ hfr hp hk
  calc K.pot y' (s.record (q.1.inputCoordinate, q.2)) ≤ K.pot y' s + ν := K.pot_record y' s _ hk hKF
    _ ≤ K.pot y' s + ν * K.rate s := add_le_add le_rfl (by
        calc ν = ν * 1 := (mul_one ν).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (K.one_le_rate hN s) bot_le)
    _ = _ := (K.pot_succ y' s).symm

end Ctx

end FORS.Security.PotentialA
end

end
