module

public import LeanSphincs.Proof.Unified.CoreWeightStep
public import LeanSphincs.Proof.Unified.TermP
public import LeanSphincs.Proof.CoverPotential.FairCoin
public import LeanSphincs.Proof.SmallBudget.Contact.Bound

@[expose] public section

/-! Unarmed FORS contact potential (`UnarmedA4`): bounds `A4Unarmed` (the FORS contact event `A4ev`
restricted to recorded queries `f ∉ F_arm` made while `¬K.Armed s ∧ ¬NearAny (unsignedPV L P) d`).

Key properties:
1. `priceW_witnessNearAt_le`: for any `f : FIn`, `priceW (witnessNearAt f) d ≤ (2^forsHeight)⁻¹ * priceNear d`.
2. `reveal_idx_le_all`: a signing call lands at `localIdx f.index` (revealing a leaf at `f.index` or
   producing a signature at `localIdx f.index`) with probability at most `idxRate + hitMass`.
3. `coinRiskF_le_det`: deterministic bound on `coinRiskF` via `LiveCachedInv` and `(livePairs L P).length ≤ Lmax`.
4. `psiU` starts at `0`, dominates `finalA4Unarmed` at completion, is a zero-payment supermartingale on
   new pairs, signing, non-fleaf ordinary queries, and armed fleaf queries (`f ∈ F_arm`), and on an
   unarmed fleaf query (`f ∉ F_arm`, `¬NearAny (unsignedPV L P) d`) requests at most
   `ν * min 1 (baseCoefU ... y)`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner ForsPotential
  HiddenReveal HiddenBridge PotentialA leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### `unsignedPV`, `newPairsPV`, `NearAll`, `NearAny`, `NearAt`, `witnessNearAt`, `priceNear` -/

/-- Pair-views in `P` whose `(message, randomness)` pair is still unsigned in `L`. -/
noncomputable def unsignedPV (L : QueryLog SigningSpec) (P : List PV) : List PV :=
  P.filter fun pv => decide (Unsigned L pv.1)

/-- Pair-views newly landed during signing message `m`. -/
noncomputable def newPairsPV (parameter : PublicParameter) (data : PublicData) (m : Message)
    (s s' : State) : List PV :=
  (newPairs parameter data m s s').map fun q => (q, pview parameter data s' q)

/-- A view is near-covered if it is missing at most one FORS tree under `d`. -/
def NearAll (v : View) (d : Multiset View) : Prop :=
  ∃ κ : FTree, NearSub v κ d

/-- Some pair-view in `P` is near-covered under `d`. -/
def NearAny (P : List PV) (d : Multiset View) : Prop :=
  ∃ pv ∈ P, NearAll pv.2 d

/-- A view is near-covered specifically at `f = (f.index, f.κ, f.leaf)`. -/
def NearAt (f : FIn) (v : View) (d : Multiset View) : Prop :=
  v.1 = localIdx f.index ∧ v.2 f.κ = f.leaf ∧ NearSub v f.κ d

/-- Some pair-view in `P` is near-covered specifically at `f`. -/
def NearAtAny (f : FIn) (P : List PV) (d : Multiset View) : Prop :=
  ∃ pv ∈ P, NearAt f pv.2 d

/-- Indicator witness for `NearAt f`. -/
noncomputable def witnessNearAt (f : FIn) (v : View) (d : Multiset View) : ℝ≥0∞ :=
  if NearAt f v d then 1 else 0

/-- Unconditional near witness (without sibling requirement): number of trees `κ` at which `target` is near covered. -/
noncomputable def witnessNearU (target : View) (D : Multiset View) : ℝ≥0∞ :=
  ∑ κ, if NearSub target κ D then 1 else 0

theorem witnessNearU_le (target : View) (D : Multiset View) : witnessNearU target D ≤ forsTrees := by
  unfold witnessNearU
  calc ∑ κ, (if NearSub target κ D then (1 : ℝ≥0∞) else 0) ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = forsTrees := by simp

theorem witnessNearU_props : WitnessProps witnessNearU := by
  intro v
  refine ⟨fun small large hle => ?_, fun D => ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (witnessNearU_le v D)⟩
  unfold witnessNearU
  refine Finset.sum_le_sum fun κ _ => ?_
  by_cases h : NearSub v κ small
  · rw [ite_eq_left h, ite_eq_left (nearSub_mono hle h)]
  · rw [ite_eq_right h]; exact zero_le

theorem nearSub_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    NearSub (l, τ) κ d ↔ ∀ κ', κ' = κ ∨ H0.CoverF (τ κ') ((H0Avg.marksAt l d).map fun m => m κ') := by
  unfold NearSub TreeCovered H0.CoverF
  simp only [H0.mem_marks_map]
  constructor
  · intro h κ'
    by_cases hκ : κ' = κ
    · exact Or.inl hκ
    · exact Or.inr (h κ' hκ)
  · intro h κ' hκ
    rcases h κ' with h0 | h1
    · exact absurd h0 hκ
    · exact h1

/-- Per-tree factor of the unconditional near value: 1 at `κ`, cover fraction elsewhere. -/
noncomputable def nearFactorU (κ κ' : FTree) (Xs : Multiset FLeaf) : ℝ≥0∞ :=
  freshAvg Finset.univ fun t : FLeaf => if κ' = κ ∨ H0.CoverF t Xs then 1 else 0

theorem nearFactorU_self (κ : FTree) (Xs : Multiset FLeaf) : nearFactorU κ κ Xs = 1 := by
  unfold nearFactorU
  simp only [true_or, ite_true]
  exact freshAvg_const _ Finset.univ_nonempty 1

theorem nearFactorU_of_ne {κ κ' : FTree} (h : κ' ≠ κ) (Xs : Multiset FLeaf) :
    nearFactorU κ κ' Xs = H0.φF Xs := by
  unfold nearFactorU H0.φF
  congr 1
  funext t
  by_cases hc : H0.CoverF t Xs
  · rw [ite_eq_left (Or.inr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => h'.elim h hc), ite_eq_right hc]

theorem nearFactorU_le_one (κ κ' : FTree) (Xs : Multiset FLeaf) : nearFactorU κ κ' Xs ≤ 1 := by
  unfold nearFactorU
  calc freshAvg Finset.univ (fun t : FLeaf => if κ' = κ ∨ H0.CoverF t Xs then (1 : ℝ≥0∞) else 0)
      ≤ freshAvg Finset.univ (fun _ : FLeaf => (1 : ℝ≥0∞)) :=
        freshAvg_mono _ fun t _ => by split_ifs <;> simp
    _ = 1 := by rw [freshAvg_const _ Finset.univ_nonempty]

/-- Unconditional per-index near value: `∑ κ, ∏ κ' ≠ κ, φF (...)`. -/
noncomputable def yNU (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ∑ κ, ∏ κ', nearFactorU κ κ' (Ms.map fun m => m κ')

theorem yNU_le (Ms : Multiset (FTree → FLeaf)) : yNU Ms ≤ forsTrees := by
  unfold yNU
  calc ∑ κ, ∏ κ', nearFactorU κ κ' (Ms.map fun m => m κ') ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => Finset.prod_le_one fun κ' _ => nearFactorU_le_one κ κ' _
    _ = forsTrees := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem avgN_sum_finU {U : Type} [Fintype U] [Nonempty U] {β : Type} [DecidableEq β] (s : Finset β)
    (φ : β → Multiset U → ℝ≥0∞) (n : ℕ) (X : Multiset U) :
    H0Avg.avgN (fun Y => ∑ b ∈ s, φ b Y) n X = ∑ b ∈ s, H0Avg.avgN (φ b) n X := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact H0Avg.avgN_const 0 n X
  | insert b s hb ih =>
      have h1 : (fun Y => ∑ b' ∈ insert b s, φ b' Y) = fun Y => φ b Y + ∑ b' ∈ s, φ b' Y :=
        funext fun Y => Finset.sum_insert hb
      rw [h1, H0Avg.avgN_add, ih, Finset.sum_insert hb]

theorem avgN_yNU (n : ℕ) :
    H0Avg.avgN yNU n 0 = ∑ _κ : FTree, ENNReal.ofReal (H0.Ψ1R n) ^ (forsTrees - 1) := by
  unfold yNU
  rw [avgN_sum_finU]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [H0Avg.avgN_prod_coords (nearFactorU κ) n 0]
  simp only [Multiset.map_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ)]
  have h1 : H0Avg.avgN (nearFactorU κ κ) n 0 = 1 := by
    rw [show nearFactorU κ κ = fun _ => 1 from funext (nearFactorU_self κ)]
    exact H0Avg.avgN_const 1 n 0
  have h2 : ∀ κ' ∈ Finset.univ.erase κ, H0Avg.avgN (nearFactorU κ κ') n 0 = ENNReal.ofReal (H0.Ψ1R n) := by
    intro κ' hκ'
    rw [show nearFactorU κ κ' = H0.φF from funext (nearFactorU_of_ne (Finset.ne_of_mem_erase hκ'))]
    exact H0.avgN_φF n
  rw [h1, one_mul, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

theorem priceNearU_decomp (d : Multiset View) :
    priceW witnessNearU d = ∑ l : Fin (2 ^ subtreeHeight), H0.κE * yNU (H0Avg.marksAt l d) := by
  unfold priceW
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, H0Avg.freshAvg_prod]
  have hw : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf), witnessNearU (l, τ) d =
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ ∨ H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0) κ' (τ κ') := by
    intro l τ
    unfold witnessNearU
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : NearSub (l, τ) κ d
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun κ' _ => ite_eq_left ((nearSub_iff l τ κ d).1 h κ')).symm
    · rw [ite_eq_right h]
      rw [nearSub_iff] at h
      push Not at h
      obtain ⟨κ', hκ'⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ κ') (ite_eq_right (by
        rintro (h1 | h1)
        · exact hκ'.1 h1
        · exact hκ'.2 h1))).symm
  simp only [hw]
  have hy : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg Finset.univ fun τ : FTree → FLeaf =>
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ ∨ H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0) κ' (τ κ')) = yNU (H0Avg.marksAt l d) := by
    intro l
    unfold yNU
    rw [H0.freshAvg_sum']
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [H0Avg.freshAvg_pi_prod (fun κ' (t : FLeaf) => if κ' = κ ∨ H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ')
        then (1 : ℝ≥0∞) else 0)]
    refine Finset.prod_congr rfl fun κ' _ => ?_
    unfold nearFactorU
    rfl
  simp only [hy]
  unfold freshAvg H0.κE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Total near-cover price `priceW witnessNearU d`. -/
noncomputable def priceNear (d : Multiset View) : ℝ≥0∞ :=
  priceW witnessNearU d

theorem forsTrees_pos' : 0 < forsTrees := Params.forsTrees_pos

theorem nearAll_of_coverAll {v : View} {d : Multiset View} (h : CoverAll v d) : NearAll v d :=
  ⟨⟨0, forsTrees_pos'⟩, fun κ' _ => h κ'⟩

theorem nearAll_monoD {v : View} {d₁ d₂ : Multiset View} (hle : d₁ ≤ d₂) (h : NearAll v d₁) :
    NearAll v d₂ :=
  let ⟨κ, hκ⟩ := h; ⟨κ, nearSub_mono hle hκ⟩

theorem nearAny_monoP {P₁ P₂ : List PV} (hsub : ∀ x ∈ P₁, x ∈ P₂) {d : Multiset View}
    (h : NearAny P₁ d) : NearAny P₂ d :=
  let ⟨pv, hpv, hn⟩ := h; ⟨pv, hsub pv hpv, hn⟩

theorem nearAny_monoD {P : List PV} {d₁ d₂ : Multiset View} (hle : d₁ ≤ d₂) (h : NearAny P d₁) :
    NearAny P d₂ :=
  let ⟨pv, hpv, hn⟩ := h; ⟨pv, hpv, nearAll_monoD hle hn⟩

theorem nearAt_imp_nearAll {f : FIn} {v : View} {d : Multiset View} (h : NearAt f v d) :
    NearAll v d :=
  ⟨f.κ, h.2.2⟩

theorem nearAtAny_imp_nearAny {f : FIn} {P : List PV} {d : Multiset View} (h : NearAtAny f P d) :
    NearAny P d :=
  let ⟨pv, hpv, hn⟩ := h; ⟨pv, hpv, nearAt_imp_nearAll hn⟩

theorem nearAt_of_same_marks {f : FIn} {v : View} {d₁ d₂ : Multiset View}
    (hmarks : H0Avg.marksAt (localIdx f.index) d₂ = H0Avg.marksAt (localIdx f.index) d₁)
    (h : NearAt f v d₂) : NearAt f v d₁ := by
  refine ⟨h.1, h.2.1, ?_⟩
  exact (nearSub_iff v.1 v.2 f.κ d₁).2 fun κ'' => by
    by_cases hκ'' : κ'' = f.κ
    · exact Or.inl hκ''
    · have h2 := ((nearSub_iff v.1 v.2 f.κ d₂).1 h.2.2 κ'').resolve_left hκ''
      rw [h.1, hmarks, ← h.1] at h2
      exact Or.inr h2

theorem priceNear_mono {d₁ d₂ : Multiset View} (hle : d₁ ≤ d₂) : priceNear d₁ ≤ priceNear d₂ :=
  (priceW_props witnessNearU_props).1 d₁ d₂ hle

theorem priceNear_ne_top (d : Multiset View) : priceNear d ≠ ⊤ :=
  (priceW_props witnessNearU_props).2 d

theorem priceW_witnessNearAt_le (f : FIn) (d : Multiset View) :
    priceW (witnessNearAt f) d ≤ ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * priceNear d := by
  unfold priceNear priceW
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  have hleaf : freshAvg (Finset.univ : Finset FLeaf) (fun t => if t = f.leaf then (1 : ℝ≥0∞) else 0) =
      ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold freshAvg
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq' Finset.univ f.leaf,
      ite_eq_left (Finset.mem_univ _), mul_one]
  have hsplit : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf),
      witnessNearAt f (l, τ) d =
        (if l = localIdx f.index then (1 : ℝ≥0∞) else 0) *
          ∏ κ', (fun κ' (t : FLeaf) =>
            if κ' = f.κ then (if t = f.leaf then (1 : ℝ≥0∞) else 0)
            else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0) κ' (τ κ') := by
    intro l τ
    unfold witnessNearAt NearAt
    by_cases h1 : l = localIdx f.index ∧ τ f.κ = f.leaf ∧ NearSub (l, τ) f.κ d
    · rw [ite_eq_left h1, ite_eq_left h1.1, one_mul]
      refine (Finset.prod_eq_one fun κ' _ => ?_).symm
      dsimp only
      by_cases hκ : κ' = f.κ
      · subst hκ; rw [ite_eq_left rfl, ite_eq_left h1.2.1]
      · have hc := ((nearSub_iff l τ f.κ d).1 h1.2.2 κ').resolve_left hκ
        rw [ite_eq_right hκ, ite_eq_left hc]
    · rw [ite_eq_right h1]
      by_cases hl : l = localIdx f.index
      · rw [ite_eq_left hl, one_mul]
        by_cases hfl : τ f.κ = f.leaf
        · have hns : ¬NearSub (l, τ) f.κ d := fun h => h1 ⟨hl, hfl, h⟩
          rw [nearSub_iff] at hns
          push Not at hns
          obtain ⟨κ', hne, hnc⟩ := hns
          refine (Finset.prod_eq_zero (Finset.mem_univ κ') ?_).symm
          dsimp only; rw [ite_eq_right hne, ite_eq_right hnc]
        · refine (Finset.prod_eq_zero (Finset.mem_univ f.κ) ?_).symm
          dsimp only; rw [ite_eq_left rfl, ite_eq_right hfl]
      · rw [ite_eq_right hl, zero_mul]
  have hsplitW : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf),
      (if l = localIdx f.index then (1 : ℝ≥0∞) else 0) *
        (∏ κ', (fun κ' (t : FLeaf) =>
          if κ' = f.κ then (1 : ℝ≥0∞)
          else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0) κ' (τ κ')) ≤
      witnessNearU (l, τ) d := by
    intro l τ
    by_cases hns : NearSub (l, τ) f.κ d
    · refine le_trans ?_ (Finset.single_le_sum
        (f := fun κ => if NearSub (l, τ) κ d then (1 : ℝ≥0∞) else 0)
        (fun _ _ => bot_le) (Finset.mem_univ f.κ))
      rw [ite_eq_left hns]
      refine mul_le_one' (by split_ifs <;> simp) (Finset.prod_le_one fun κ' _ => by dsimp only; split_ifs <;> simp)
    · rw [nearSub_iff] at hns
      push Not at hns
      obtain ⟨κ', hne, hnc⟩ := hns
      have h0 : (∏ κ'', (fun κ'' (t : FLeaf) =>
          if κ'' = f.κ then (1 : ℝ≥0∞)
          else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ'') then 1 else 0) κ'' (τ κ'')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ κ') (by dsimp only; rw [ite_eq_right hne, ite_eq_right hnc])
      rw [h0, mul_zero]; exact bot_le
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, H0Avg.freshAvg_prod, H0Avg.freshAvg_prod]
  have hconst_mul : ∀ (U : Finset (Fin (2 ^ subtreeHeight))) (c : ℝ≥0∞) (G : Fin (2 ^ subtreeHeight) → ℝ≥0∞),
      freshAvg U (fun l => c * G l) = c * freshAvg U G := fun U c G => by
    unfold freshAvg; rw [← Finset.mul_sum, mul_left_comm]
  have hconst_mulτ : ∀ (c : ℝ≥0∞) (G : (FTree → FLeaf) → ℝ≥0∞),
      freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => c * G τ) =
        c * freshAvg (Finset.univ : Finset (FTree → FLeaf)) G := fun c G => by
    unfold freshAvg; rw [← Finset.mul_sum, mul_left_comm]
  have hinner : ∀ l : Fin (2 ^ subtreeHeight),
      freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => witnessNearAt f (l, τ) d) ≤
        ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => witnessNearU (l, τ) d) := by
    intro l
    simp_rw [hsplit l]
    rw [hconst_mulτ, H0Avg.freshAvg_pi_prod (fun κ' (t : FLeaf) =>
      if κ' = f.κ then (if t = f.leaf then (1 : ℝ≥0∞) else 0)
      else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0)]
    rw [Fintype.prod_eq_mul_prod_compl f.κ]
    simp only [ite_true]
    rw [hleaf]
    have hprod_eq : ∏ κ' ∈ ({f.κ}ᶜ : Finset FTree),
        freshAvg (Finset.univ : Finset FLeaf) (fun t =>
          if κ' = f.κ then (if t = f.leaf then (1 : ℝ≥0∞) else 0)
          else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0) =
        ∏ κ' : FTree, freshAvg (Finset.univ : Finset FLeaf) (fun t =>
          if κ' = f.κ then (1 : ℝ≥0∞)
          else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0) := by
      rw [Fintype.prod_eq_mul_prod_compl f.κ]
      simp only [ite_true, H0Avg.freshAvg_const', one_mul]
      refine Finset.prod_congr rfl fun κ' hκ' => ?_
      have hne : κ' ≠ f.κ := by simpa using hκ'
      simp only [ite_eq_right hne]
    rw [hprod_eq, ← H0Avg.freshAvg_pi_prod (fun κ' (t : FLeaf) =>
      if κ' = f.κ then (1 : ℝ≥0∞)
      else if H0.CoverF t ((H0Avg.marksAt l d).map fun m => m κ') then 1 else 0),
      mul_left_comm, ← hconst_mulτ]
    exact mul_le_mul_right (freshAvg_mono _ fun τ _ => hsplitW l τ) _
  calc freshAvg Finset.univ (fun l => freshAvg Finset.univ fun τ => witnessNearAt f (l, τ) d)
      ≤ freshAvg Finset.univ (fun l => ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
          freshAvg Finset.univ fun τ => witnessNearU (l, τ) d) :=
        freshAvg_mono _ fun l _ => hinner l
    _ = _ := hconst_mul _ _ _

/-! ### Index-level reveal probability `idxRate` and `OpensIdxS` -/

/-- Probability that a fresh uniform signature lands at a given subtree index: `2^{-b}`. -/
noncomputable def idxRate : ℝ≥0∞ := ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞)⁻¹

noncomputable def opensIdx (index : Index) (v : View) : ℝ≥0∞ :=
  if v.1 = localIdx index then 1 else 0

theorem opensIdx_le_one (index : Index) (v : View) : opensIdx index v ≤ 1 := by
  unfold opensIdx; split_ifs <;> simp

theorem freshAvg_opensIdx (index : Index) :
    freshAvg Finset.univ (opensIdx index) ≤ idxRate := by
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, H0Avg.freshAvg_prod]
  have hinner : ∀ l : Fin (2 ^ subtreeHeight),
      freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => opensIdx index (l, τ)) =
        if l = localIdx index then 1 else 0 := fun l => by
    unfold opensIdx
    exact H0Avg.freshAvg_const' (M := FTree → FLeaf) (if l = localIdx index then 1 else 0)
  simp only [hinner]
  unfold freshAvg idxRate
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq' Finset.univ (localIdx index),
    ite_eq_left (Finset.mem_univ _), mul_one]

/-- A signing call touches subtree index `index`: either it reveals some FORS coordinate at `index`
or it produces a signature whose cached landed digest has local index `localIdx index`. -/
def OpensIdxS (parameter : PublicParameter) (data : PublicData) (m : Message) (index : Index)
    (o1 : Run HashInput Coordinate (Option Signature) × State) : Prop :=
  (∃ κ leaf q, Coordinate.fors index κ leaf q ∈ o1.1.2.1) ∨
  (∃ sig, o1.1.1 = some (some sig) ∧ ∃ u, pcache parameter data m o1.2 sig.randomness = some u ∧
    (viewOf u).1 = localIdx index)

theorem opensF_imp_opensIdxS (parameter : PublicParameter) (data : PublicData) (m : Message) (f : FIn)
    (o1 : Run HashInput Coordinate (Option Signature) × State) (h : OpensF f o1.1.2.1) :
    OpensIdxS parameter data m f.index o1 :=
  let ⟨q, hq⟩ := h; Or.inl ⟨f.κ, f.leaf, q, hq⟩

theorem marksAt_add_single_of_ne {l : Fin (2 ^ subtreeHeight)} {d : Multiset View} {v : View}
    (hne : v.1 ≠ l) :
    H0Avg.marksAt l (d + {v}) = H0Avg.marksAt l d := by
  simp [H0Avg.marksAt, hne]

section RevealIdx

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (m : Message)

private theorem trial_boundU
    (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : Option (Option Signature) → List Coordinate → State → ℝ≥0∞)
    (hV0 : ∀ s', V none [] s' = 0)
    (hVstore : ∀ r rev s' y v, s'.cache y = none → V r rev s' ≤ V r rev (s'.store y v))
    (hVfin : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data m reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data m ρ call) = some (u call)) →
      Landed (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s'),
        V out.1.1 out.1.2.1 out.2 ≤ pairWeight parameter data m reference gf gp ρ u)
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data m reference state)
    (hinv : PairInv parameter data m state)
    (hpair : ∀ call, state.cache (GraphView.pblk parameter data m ρ call) =
      reference.cache (GraphView.pblk parameter data m ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data m reference s' → PairInv parameter data m s' →
      (∀ x, (∀ call, x ≠ GraphView.pblk parameter data m ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr{let x ← interp tg initial model cont b s'}[x = out] * V out.1.1 out.1.2.1 out.2 ≤ bound)
    (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl (blk parameter data m ρ))))) >>= fun first =>
          if Landed (blockIndex first) then finishCostSource parameter data m ρ
          else cont) budget state)}[x = out] * V out.1.1 out.1.2.1 out.2 ≤
      (state.cache (blk parameter data m ρ)).elim
        (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
          (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else bound))
        (fun u0 => if Landed (blockIndex u0) then poolValue parameter data m reference gp ρ
          else bound) := by
  have hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data m reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data m ρ call) = some (u call)) →
      Landed (blockIndex (u firstCall)) →
      ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data m ρ) b s'}[x = out] *
          V out.1.1 out.1.2.1 out.2 ≤
        pairWeight parameter data m reference gf gp ρ u := by
    intro s' u b hrel' hs' hl
    calc _ ≤ ∑' out, Pr{let x ← interp tg initial model (finishCostSource parameter data m ρ) b s'}[x = out] *
          pairWeight parameter data m reference gf gp ρ u := by
          refine tsum_le_tsum fun out => ?_
          by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s')
          · exact mul_le_mul_right (hVfin s' u b hrel' hs' hl out hout) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  rw [interp_ordinary]
  split_ifs with h1
  · rw [ordinaryStep_plain _ _ _ _ (hparse ρ firstCall)]
    rw [OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    cases hc : state.cache (blk parameter data m ρ) with
    | some u0 =>
        rw [readOutside_cached _ state u0 hc, OracleComp.tsum_prEvent_pure_mul]
        simp only [Option.elim]
        by_cases hl : Landed (blockIndex u0)
        · rw [ite_eq_left hl, ite_eq_left hl]
          obtain ⟨u, hu, hucall⟩ := pcache_of_isSome parameter data m state ρ ((hinv ρ).2 u0 hc hl)
          have hu0 : u firstCall = u0 := Option.some_inj.1 ((hucall firstCall).symm.trans hc)
          have href : reference.cache (blk parameter data m ρ) = some u0 := by rw [← hpair firstCall]; exact hc
          have hpcsame : pcache parameter data m reference ρ = pcache parameter data m state ρ := by
            unfold pcache; exact congrArg _ (funext fun call => (hpair call).symm)
          have hpv : poolValue parameter data m reference gp ρ = gp ρ (viewOf u) := by
            unfold poolValue; rw [hpcsame.trans hu]; simp only [Option.elim, hu0]; rw [ite_eq_left hl]
          have hpw : pairWeight parameter data m reference gf gp ρ u = gp ρ (viewOf u) := by
            unfold GraphView.pairWeight; rw [ite_eq_right (by rw [href]; simp)]
          rw [hpv, ← hpw]
          exact hfinish state u _ (fun ρ' _ => hrel ρ') hucall (by rw [hu0]; exact hl)
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih state hrel hinv (fun _ _ => rfl) _
    | none =>
        have hfresh : ∀ call, state.cache (GraphView.pblk parameter data m ρ call) = none := (hinv ρ).1 hc
        have href : reference.cache (blk parameter data m ρ) = none := by rw [← hpair firstCall]; exact hc
        rw [readOutside_fresh _ state hc, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim]
        refine le_trans (interp_presample_new tg initial model (GraphView.pblk parameter data m ρ)
          (GraphView.pblk_injective parameter data m ρ) (hkind ρ) firstCall
          (fun first => if Landed (blockIndex first) then finishCostSource parameter data m ρ
            else cont) (budget - 1) state hfresh (fun out => V out.1.1 out.1.2.1 out.2)
          (fun out y v hy => hVstore out.1.1 out.1.2.1 out.2 y v hy)) ?_
        rw [tsum_uniform_eq]
        have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
            (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        rw [hcard]
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => ?_)
        by_cases hl : Landed (blockIndex (u firstCall))
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hall : ∀ call, (storeAll (GraphView.pblk parameter data m ρ) u state).cache
              (GraphView.pblk parameter data m ρ call) = some (u call) :=
            fun call => storeAll_cache_self _ (GraphView.pblk_injective parameter data m ρ) u state call
          have hpw : pairWeight parameter data m reference gf gp ρ u = gf (viewOf u) := by
            unfold GraphView.pairWeight; rw [ite_eq_left href, ite_eq_left hl]
          rw [← hpw]
          exact hfinish _ u _ (relatedOff_storeAll parameter data m reference state hrel ρ u) hall hl
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact hih _ (related_storeAll parameter data m reference state hrel ρ hc u hl)
            (pairInv_storeAll parameter data m state hinv ρ u hl)
            (fun x hx => storeAll_cache_other _ _ _ _ fun call => Ne.symm (hx call)) _
  · rw [OracleComp.tsum_prEvent_pure_mul]
    change V none [] state ≤ _
    rw [hV0 state]
    exact bot_le

private theorem loop_boundU
    (hparse : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call))
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (V : Option (Option Signature) → List Coordinate → State → ℝ≥0∞)
    (hV0 : ∀ s', V none [] s' = 0)
    (hVnil : ∀ s', V (some none) [] s' = 0)
    (hVstore : ∀ r rev s' y v, s'.cache y = none → V r rev s' ≤ V r rev (s'.store y v))
    (hVfin : ∀ (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate)
      (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data m reference s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data m ρ call) = some (u call)) →
      Landed (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s'),
        V out.1.1 out.1.2.1 out.2 ≤ pairWeight parameter data m reference gf gp ρ u) :
    ∀ attempts, attempts ≤ 2 ^ digestBits → ∀ budget state ρ, Related parameter data m reference state →
      PairInv parameter data m state →
      (∀ i, i < attempts → ∀ call,
        state.cache (GraphView.pblk parameter data m ((nextRand ^ i) ρ) call) =
        reference.cache (GraphView.pblk parameter data m ((nextRand ^ i) ρ) call)) →
      ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m attempts ρ) budget state}[x = out] *
          V out.1.1 out.1.2.1 out.2 ≤
        walk nextRand ForsPrice.landing (stOf parameter data m reference)
          (poolValue parameter data m reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ _ _ _
      change ∑' out, Pr{let x ← interp tg initial model (pure none) budget state}[x = out] *
        V out.1.1 out.1.2.1 out.2 ≤ _
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      change V (some none) [] state ≤ _
      rw [hVnil state]
      exact bot_le
  | succ attempts ih =>
      intro hA budget state ρ hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Related parameter data m reference s' → PairInv parameter data m s' →
          (∀ x, (∀ call, x ≠ GraphView.pblk parameter data m ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m attempts (nextRand ρ)) b s'}[x = out] *
            V out.1.1 out.1.2.1 out.2 ≤
          walk nextRand ForsPrice.landing (stOf parameter data m reference)
            (poolValue parameter data m reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand ρ) := by
        intro s' hrel' hinv' hsame b
        refine ih (Nat.le_of_succ_le hA) b s' (nextRand ρ) hrel' hinv' fun i hi call => ?_
        have hpow : (nextRand ^ i) (nextRand ρ) = (nextRand ^ (i + 1)) ρ := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow, hsame _ fun call' => GraphView.pblk_ne_of_ne parameter data m
          (nextRand_pow_ne ρ (i + 1) (Nat.succ_pos i) (by omega)) call call']
        exact hahead (i + 1) (Nat.succ_lt_succ hi) call
      refine le_trans (trial_boundU tg initial model parameter data m hparse hkind reference ρ gf gp V hV0 hVstore
        (hVfin ρ) _ state hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget) ?_
      have h0 : state.cache (blk parameter data m ρ) = reference.cache (blk parameter data m ρ) :=
        hahead 0 (Nat.succ_pos attempts) firstCall
      rw [h0]
      cases hc : reference.cache (blk parameter data m ρ) with
      | none =>
          have hst : stOf parameter data m reference ρ = .fresh := by simp [stOf, hc]
          rw [walk_succ_fresh _ _ _ _ hst]
          simp only [Option.elim]
          set bound := walk nextRand ForsPrice.landing (stOf parameter data m reference)
            (poolValue parameter data m reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand ρ)
          have hsplit : (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
              (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else bound)) =
              (∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
                (if Landed (blockIndex (u firstCall)) then gf (viewOf u) else 0)) +
              bound * ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
                (if Landed (blockIndex (u firstCall)) then 0 else 1) := by
            rw [← ENNReal.tsum_mul_left, ← tsum_add]
            refine tsum_congr fun u => ?_
            split_ifs
            · simp [-SampleableType.prEvent_uniformSample]
            · simp [-SampleableType.prEvent_uniformSample, mul_comm]
          rw [hsplit, unlanded_mass, fresh_view_mean gf, mul_comm bound]
      | some u0 =>
          simp only [Option.elim]
          by_cases hl : Landed (blockIndex u0)
          · have hst : stOf parameter data m reference ρ = .hit := by simp [stOf, hc, hl]
            rw [walk_succ_hit _ _ _ _ hst, ite_eq_left hl]
          · have hst : stOf parameter data m reference ρ = .miss := by simp [stOf, hc, hl]
            rw [walk_succ_miss _ _ _ _ hst, ite_eq_right hl]

theorem reveal_idx_scan_all (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (attempts : ℕ) (hA : attempts ≤ 2 ^ digestBits)
    (budget : ℕ) (start : Randomness) (index : Index) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m attempts start) budget s}[x = o1] *
        (if OpensIdxS parameter data m index o1 then 1 else 0) ≤
      walk nextRand ForsPrice.landing (stOf parameter data m s) (fun _ => 1) idxRate 0 attempts start := by
  have hparse' : ∀ ρ call, model.Plain (GraphView.pblk parameter data m ρ call) := fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none := fun ρ call => hkind (m, ρ) call
  set g : View → ℝ≥0∞ := opensIdx index with hgdef
  set gp : Randomness → View → ℝ≥0∞ := fun _ => g with hgp
  set V : Option (Option Signature) → List Coordinate → State → ℝ≥0∞ :=
    fun r rev st => if (∃ κ leaf q, Coordinate.fors index κ leaf q ∈ rev) ∨
      (∃ sig, r = some (some sig) ∧ ∃ u, pcache parameter data m st sig.randomness = some u ∧
        (viewOf u).1 = localIdx index) then 1 else 0 with hV
  have hV0 : ∀ s', V none [] s' = 0 := fun _ => by
    simp only [hV, List.not_mem_nil, exists_false, false_or, reduceCtorEq, false_and, ite_false]
  have hVnil : ∀ s', V (some none) [] s' = 0 := fun _ => by
    simp only [hV, List.not_mem_nil, exists_false, false_or, Option.some.injEq, reduceCtorEq, false_and, ite_false]
  have hVstore : ∀ r rev st y v, st.cache y = none → V r rev st ≤ V r rev (st.store y v) := fun r rev st y v hy => by
    simp only [hV]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rcases h1 with hrev | ⟨sig, hres, u, hpc, heq⟩
      · exact Or.inl hrev
      · refine Or.inr ⟨sig, hres, u, ?_, heq⟩
        have hall := cached_of_pcache (p := (m, sig.randomness)) parameter data hpc
        refine pcache_of_cached (p := (m, sig.randomness)) parameter data fun call => ?_
        have hne : ForsPotential.pblk parameter data (m, sig.randomness) call ≠ y := fun h => by
          have hc := hall call; rw [h, hy] at hc; cases hc
        rw [store_cache_ne _ _ _ hne v]; exact hall call
    · exact bot_le
    · exact le_rfl
  have hVfin : ∀ ρ s' u b, RelatedOff parameter data m s s' ρ →
      (∀ call, s'.cache (GraphView.pblk parameter data m ρ call) = some (u call)) →
      Landed (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s'),
        V out.1.1 out.1.2.1 out.2 ≤ pairWeight parameter data m s g gp ρ u := by
    intro ρ s' u b _ hc _ out hout
    simp only [hV]
    split_ifs with hrev
    swap
    · exact bot_le
    have hhit : opensIdx index (viewOf u) = 1 := by
      unfold opensIdx
      rw [ite_eq_left]
      rcases hrev with ⟨κ, leaf, q, hmem⟩ | ⟨sig, hres, u', hpc', heq⟩
      · obtain ⟨hi, -⟩ := finish_reveals_ok tg initial model parameter data m ρ b s' u (hparse' ρ) hc out
          hout _ hmem index κ leaf q rfl
        unfold viewOf; rw [localDigestView_fst, hi]
      · have hmem := interp_result_mem tg initial model _ b s' out hout _ hres
        have hrand := finish_randomness parameter data m ρ _ hmem sig rfl
        subst hrand
        have hext := interp_extends tg initial model _ b s' out hout
        have hpc_eq : pcache parameter data m out.2 sig.randomness = some u :=
          pcache_of_cached (p := (m, sig.randomness)) parameter data fun call => hext.1 _ _ (hc call)
        rw [hpc_eq] at hpc'; cases hpc'
        exact heq
    unfold GraphView.pairWeight
    split_ifs
    · rw [hgdef, hhit]
    · simp only [hgp, hgdef, hhit, le_refl]
  have hbound := loop_boundU tg initial model parameter data m hparse' hkind' s g gp V hV0 hVnil hVstore hVfin
    attempts hA budget s start (fun _ => Or.inl rfl) hpi (fun _ _ _ => rfl)
  have hpool : ∀ ρ, poolValue parameter data m s gp ρ ≤ 1 := by
    intro ρ; unfold poolValue
    cases pcache parameter data m s ρ with
    | none => exact bot_le
    | some u =>
        simp only [Option.elim]
        split_ifs
        · exact opensIdx_le_one index _
        · exact bot_le
  refine le_trans (b := ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m attempts start) budget s}[x = out] *
      V out.1.1 out.1.2.1 out.2)
    (le_of_eq (tsum_congr fun o1 => by unfold OpensIdxS; simp only [hV]; split_ifs <;> rfl)) ?_
  simp only [hgdef] at hbound
  exact le_trans hbound (LoopWalk.walk_mono _ hpool (freshAvg_opensIdx index) le_rfl attempts start)

theorem reveal_idx_le_all (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (budget : ℕ) (index : Index) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = o1] *
        (if OpensIdxS parameter data m index o1 then 1 else 0) ≤
      idxRate + hitMass parameter data s m := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hcard : cinv * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = cinv := fun ρ => by
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [hpr]
  rw [ENNReal.tsum_mul_left, tsum_fintype]
  calc _ ≤ cinv * ∑ start : Randomness, (idxRate +
          walk nextRand ForsPrice.landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit start) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ =>
          le_trans (reveal_idx_scan_all tg initial model parameter data m hparse hkind hpi digestAttemptLimit
            (le_of_lt digestAttemptLimit_lt) budget start index)
            (walk_hit_split _ _ _ _))
    _ = idxRate + hitMass parameter data s m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, hcard,
          one_mul]
        rfl

end RevealIdx

/-! ### Deterministic bound on `offSum` via `LiveCachedInv` and `Lmax` -/

/-- Total cached digest blocks across all live messages plus remaining queries `y` is at most `Qtot`. -/
def LiveCachedInv (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ)
    (Ms : List Message) (L : QueryLog SigningSpec) (s : State) (y : ℕ) : Prop :=
  ((live L Ms).map fun m => cachedCount parameter data m s).sum + y ≤ Qtot

theorem liveCachedInv_ordinary (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ)
    {Ms : List Message} {L : QueryLog SigningSpec} {s s' : State} {y : ℕ}
    (h : LiveCachedInv parameter data Qtot Ms L s (y + 1))
    (hblk : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall)) :
    LiveCachedInv parameter data Qtot Ms L s' y := by
  have heq : ∀ m, cachedCount parameter data m s' = cachedCount parameter data m s := fun m => by
    unfold cachedCount; congr 1; ext ρ; simp [hblk (m, ρ)]
  unfold LiveCachedInv at h ⊢
  rw [List.map_congr_left fun m _ => heq m]; omega

theorem liveCachedInv_withPair (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ)
    {Ms : List Message} {L : QueryLog SigningSpec} {s : State} {y : ℕ}
    (hM : MInv parameter data s Ms)
    (h : LiveCachedInv parameter data Qtot Ms L s (y + 1))
    (p : Pair) (u : DigestCall → HashOutput) :
    LiveCachedInv parameter data Qtot (addMsg Ms p.1) L (withPair parameter data s p u) y := by
  have hoth : ∀ m, m ≠ p.1 → cachedCount parameter data m (withPair parameter data s p u) =
      cachedCount parameter data m s := fun m hne => by
    unfold cachedCount; congr 1; ext ρ
    have hst := stOf_withPair_other (parameter := parameter) (data := data) s p u hne
    have h1 := congrFun hst ρ
    unfold stOf at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases ha : (withPair parameter data s p u).cache (blk parameter data m ρ) <;>
      cases hb : s.cache (blk parameter data m ρ)
    · simp
    · simp only [ha, hb, Option.elim] at h1; split_ifs at h1
    · simp only [ha, hb, Option.elim] at h1; split_ifs at h1
    · simp
  have hself : cachedCount parameter data p.1 (withPair parameter data s p u) ≤
      cachedCount parameter data p.1 s + 1 := by
    unfold cachedCount
    have hsub : (Finset.univ.filter fun ρ => (withPair parameter data s p u).cache (blk parameter data p.1 ρ) ≠ none) ⊆
        insert p.2 (Finset.univ.filter fun ρ => s.cache (blk parameter data p.1 ρ) ≠ none) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hρ ⊢
      by_cases hρp : ρ = p.2
      · exact Or.inl hρp
      · right
        have hst := stOf_withPair_self (parameter := parameter) (data := data) s p u
        have h1 := congrFun hst ρ
        rw [Function.update_of_ne hρp] at h1
        unfold stOf at h1
        intro hnone; rw [hnone] at h1
        cases ha : (withPair parameter data s p u).cache (blk parameter data p.1 ρ) with
        | none => exact hρ ha
        | some w => simp only [ha, Option.elim] at h1; split_ifs at h1
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hsum_add : ((live L (addMsg Ms p.1)).map fun m => cachedCount parameter data m s).sum =
      ((live L Ms).map fun m => cachedCount parameter data m s).sum := by
    unfold addMsg
    split_ifs with hm
    · rfl
    · have hun : cachedCount parameter data p.1 s = 0 := by
        unfold cachedCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ _; push Not; by_contra hne; exact hm (hM.mem p.1 ρ hne)
      unfold live
      rw [List.filter_cons]
      split_ifs
      · simp [hun]
      · rfl
  have hnodup : (live L (addMsg Ms p.1)).Nodup := (addMsg_nodup hM.nodup p.1).filter _
  unfold LiveCachedInv at h ⊢
  by_cases hmem : p.1 ∈ live L (addMsg Ms p.1)
  · have hperm : (live L (addMsg Ms p.1)).Perm (p.1 :: (live L (addMsg Ms p.1)).erase p.1) :=
      List.perm_cons_erase hmem
    have hnot : p.1 ∉ (live L (addMsg Ms p.1)).erase p.1 := fun h0 =>
      ((List.Nodup.mem_erase_iff hnodup).1 h0).1 rfl
    have hsum1 : ((live L (addMsg Ms p.1)).map fun m =>
        cachedCount parameter data m (withPair parameter data s p u)).sum ≤
        ((live L (addMsg Ms p.1)).map fun m => cachedCount parameter data m s).sum + 1 := by
      rw [(hperm.map _).sum_eq, (hperm.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.map_congr_left fun m' hm => hoth m' fun e => by rw [e] at hm; exact hnot hm]
      omega
    omega
  · have heq : ((live L (addMsg Ms p.1)).map fun m =>
        cachedCount parameter data m (withPair parameter data s p u)).sum =
        ((live L (addMsg Ms p.1)).map fun m => cachedCount parameter data m s).sum :=
      congrArg List.sum (List.map_congr_left fun m' hm => hoth m' fun e => by rw [e] at hm; exact hmem hm)
    omega

theorem list_sum_le_of_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem liveCachedInv_sign {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput)
    (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ)
    {Ms : List Message} {L : QueryLog SigningSpec} {s : State} {y : ℕ}
    (h : LiveCachedInv parameter data Qtot Ms L s y) (m : Message) (budget : ℕ)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) :
    LiveCachedInv parameter data Qtot (addMsg Ms m) (L ++ [⟨m, r⟩]) out.2 y := by
  have hkept : ∀ m' ∈ restMsgs m L Ms,
      cachedCount parameter data m' out.2 = cachedCount parameter data m' s := fun m' hm' => by
    have hne : m' ≠ m := by unfold restMsgs at hm'; simpa using (List.mem_filter.1 hm').2
    unfold cachedCount; congr 1; ext ρ
    have hc := other_message_keptS tg initial model budget s out hout (m', ρ) hne firstCall
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (out.2.cache (ForsPotential.pblk parameter data (m', ρ) firstCall) ≠ none) ↔
      (s.cache (ForsPotential.pblk parameter data (m', ρ) firstCall) ≠ none)
    rw [hc]
  unfold LiveCachedInv at h ⊢
  rw [live_after, List.map_congr_left hkept]
  have hle : ((restMsgs m L Ms).map fun m' => cachedCount parameter data m' s).sum ≤
      ((live L Ms).map fun m' => cachedCount parameter data m' s).sum :=
    list_sum_le_of_sublist (List.filter_sublist.map _)
  omega

/-- Deterministic bound on `offMass s m` in terms of `cachedCount` and `landedCount`. -/
theorem offMass_le_counts (parameter : PublicParameter) (data : PublicData) (s : State) (m : Message) :
    offMass parameter data s m ≤
      ν * ((cachedCount parameter data m s : ℝ≥0∞) +
        ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (landedCount parameter data m s : ℝ≥0∞)) := by
  set st := stOf parameter data m s with hst
  have hA : ∀ (x : Randomness) (j : ℕ), 0 < j → j < digestAttemptLimit → (nextRand ^ j) x ≠ x :=
    fun x j h0 hj => nextRand_pow_ne x j h0 (lt_trans hj digestAttemptLimit_lt)
  have hsfh := LoopWalk.sum_fresh_hit_le (σ := nextRand) (p := ForsPrice.landing) ForsPrice.landing_le_one st digestAttemptLimit hA
  have hoth : ∀ r, walk nextRand ForsPrice.landing st (fun _ => 1) (if st r = .fresh then 0 else 1) 0 digestAttemptLimit r ≤
      (if st r = .fresh then walk nextRand ForsPrice.landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) +
        (if st r ≠ .fresh then 1 else 0) := fun r => by
    by_cases hr : st r = .fresh
    · simp [hr]
    · rw [ite_eq_right hr, ite_eq_right hr, zero_add, ite_eq_left hr]
      exact LoopWalk.walk_le ForsPrice.landing_le_one st (fun _ => le_rfl) le_rfl zero_le_one digestAttemptLimit r
  have hgv : gv nextRand ForsPrice.landing st (fun _ => 1) 0 1 digestAttemptLimit ≤
      (∑ r, if st r = .fresh then walk nextRand ForsPrice.landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) +
        ((Finset.univ.filter fun r => st r ≠ .fresh).card : ℝ≥0∞) := by
    unfold gv
    calc ∑ r, walk nextRand ForsPrice.landing st (fun _ => 1) (if st r = .fresh then 0 else 1) 0 digestAttemptLimit r
        ≤ ∑ r, ((if st r = .fresh then walk nextRand ForsPrice.landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) +
            (if st r ≠ .fresh then 1 else 0)) := Finset.sum_le_sum fun r _ => hoth r
      _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_boole]
  have hcache_eq : (Finset.univ.filter fun r => st r ≠ .fresh).card = cachedCount parameter data m s := by
    refine congrArg Finset.card ?_; ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst, stOf]
    cases s.cache (blk parameter data m ρ) with
    | none => simp
    | some w => simp only [Option.elim, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]; split_ifs <;> simp
  have hhit_eq : (Finset.univ.filter fun x => st x = .hit).card = landedCount parameter data m s := by
    refine congrArg Finset.card ?_; ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst, stOf]
    cases h : s.cache (blk parameter data m ρ) with
    | none => simp
    | some u => simp only [Option.elim, Option.some.injEq, exists_eq_left']; split_ifs with hl <;> simp [hl]
  have hM : (H0.scanM : ℝ≥0∞) * landing = 1 := by
    rw [H0.landing_eq_M, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hpos : (0 : ℝ) < (H0.scanM : ℝ) := by exact_mod_cast H0.scanM_pos
    rw [mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]
  have h1p : (H0.scanM : ℝ≥0∞) * (1 - landing) = ((H0.scanM - 1 : ℕ) : ℝ≥0∞) := by
    have hM1 : (1 : ℝ) ≤ (H0.scanM : ℝ) := by exact_mod_cast H0.scanM_pos
    rw [H0.landing_eq_M, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.cast_sub H0.scanM_pos, Nat.cast_one]
    have hpos : (0 : ℝ) < (H0.scanM : ℝ) := by linarith
    field_simp [hpos.ne']
  have hfresh_le : (∑ r, if st r = .fresh then walk nextRand landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) ≤
      ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (landedCount parameter data m s : ℝ≥0∞) := by
    calc _ = ((H0.scanM : ℝ≥0∞) * landing) *
            (∑ r, if st r = .fresh then walk nextRand landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) := by
            rw [hM, one_mul]
      _ = (H0.scanM : ℝ≥0∞) *
            (landing * ∑ r, if st r = .fresh then walk nextRand landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) := by
            rw [mul_assoc]
      _ ≤ (H0.scanM : ℝ≥0∞) * ((Finset.univ.filter fun x => st x = .hit).card * (1 - landing)) :=
            mul_le_mul_right hsfh _
      _ = ((H0.scanM : ℝ≥0∞) * (1 - landing)) * (landedCount parameter data m s : ℝ≥0∞) := by
            rw [hhit_eq]; ring
      _ = _ := by rw [h1p]
  have hcard_eq : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ν := by
    rw [GraphView.card_randomness]; unfold ν; norm_num
  unfold offMass
  rw [hcard_eq]
  refine mul_le_mul_right ?_ _
  calc gv nextRand landing st (fun _ => 1) 0 1 digestAttemptLimit
      ≤ (∑ r, if st r = .fresh then walk nextRand landing st (fun _ => 1) 0 0 digestAttemptLimit r else 0) +
          (cachedCount parameter data m s : ℝ≥0∞) := by rw [← hcache_eq]; exact hgv
    _ ≤ ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (landedCount parameter data m s : ℝ≥0∞) +
          (cachedCount parameter data m s : ℝ≥0∞) := add_le_add hfresh_le le_rfl
    _ = _ := add_comm _ _

theorem sum_landedCount_le_livePairs (parameter : PublicParameter) (data : PublicData)
    {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) :
    ((live L Ms).map fun m => landedCount parameter data m s).sum ≤ (livePairs L P).length := by
  have hnodup : (live L Ms).Nodup := hM.nodup.filter _
  have hsub : (live L Ms).toFinset.biUnion (fun m =>
      (Finset.univ.filter fun ρ : Randomness => ∃ u0, s.cache (blk parameter data m ρ) = some u0 ∧
        Landed (blockIndex u0)).image (fun ρ => (m, ρ))) ⊆ (livePairs L P).toFinset := by
    intro q hq
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq ⊢
    obtain ⟨m, hm, ρ, ⟨u0, hu0, hl0⟩, rfl⟩ := hq
    have hlive : MsgLive L m := by unfold live at hm; simpa using (List.mem_filter.1 hm).2
    have hland : LandedIn parameter data s (m, ρ) := ⟨u0, hu0, hl0⟩
    have hmemP : (m, ρ) ∈ P := (hP.mem (m, ρ)).2 hland
    unfold livePairs
    exact List.mem_filter.2 ⟨hmemP, by simpa using hlive⟩
  have hdisj : ((live L Ms).toFinset : Set Message).PairwiseDisjoint (fun m =>
      (Finset.univ.filter fun ρ : Randomness => ∃ u0, s.cache (blk parameter data m ρ) = some u0 ∧
        Landed (blockIndex u0)).image (fun ρ => (m, ρ))) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨ρ₁, _, rfl⟩ := h1
    obtain ⟨ρ₂, _, heq⟩ := h2
    exact hne (congrArg Prod.fst heq).symm
  calc ((live L Ms).map fun m => landedCount parameter data m s).sum
      = ∑ m ∈ (live L Ms).toFinset, landedCount parameter data m s := by
          rw [List.sum_toFinset _ hnodup]
    _ = ∑ m ∈ (live L Ms).toFinset,
          ((Finset.univ.filter fun ρ : Randomness => ∃ u0, s.cache (blk parameter data m ρ) = some u0 ∧
            Landed (blockIndex u0)).image (fun ρ => (m, ρ))).card := by
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold landedCount
          exact (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
    _ = ((live L Ms).toFinset.biUnion (fun m =>
          (Finset.univ.filter fun ρ : Randomness => ∃ u0, s.cache (blk parameter data m ρ) = some u0 ∧
            Landed (blockIndex u0)).image (fun ρ => (m, ρ)))).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (livePairs L P).toFinset.card := Finset.card_le_card hsub
    _ ≤ (livePairs L P).length := List.toFinset_card_le _

theorem coinRiskF_le_det (K : Ctx) (data : PublicData) {s : State} {P : List Pair} {Ms : List Message}
    {L : QueryLog SigningSpec} {Qtot Lmax y : ℕ}
    (hP : PInv K.p data s P) (hM : MInv K.p data s Ms)
    (hLC : LiveCachedInv K.p data Qtot Ms L s y) (hL : (livePairs L P).length ≤ Lmax) :
    coinRiskF K data s Ms L y ≤
      ν * ((Qtot : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (Lmax : ℝ≥0∞)) + (Qtot : ℝ≥0∞) * ν := by
  have hsum : ((live L Ms).map fun m => offMass K.p data s m).sum ≤
      ν * ((((live L Ms).map fun m => cachedCount K.p data m s).sum : ℕ) +
        ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * ((((live L Ms).map fun m => landedCount K.p data m s).sum : ℕ) : ℝ≥0∞)) := by
    have hlist : ∀ l : List Message,
        (l.map fun m => offMass K.p data s m).sum ≤
          ν * (((l.map fun m => cachedCount K.p data m s).sum : ℕ) +
            ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (((l.map fun m => landedCount K.p data m s).sum : ℕ) : ℝ≥0∞)) := by
      intro l
      induction l with
      | nil => simp
      | cons m tl ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          calc offMass K.p data s m + (tl.map fun m' => offMass K.p data s m').sum
              ≤ ν * ((cachedCount K.p data m s : ℝ≥0∞) +
                  ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (landedCount K.p data m s : ℝ≥0∞)) +
                ν * (((tl.map fun m' => cachedCount K.p data m' s).sum : ℕ) +
                  ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (((tl.map fun m' => landedCount K.p data m' s).sum : ℕ) : ℝ≥0∞)) :=
                add_le_add (offMass_le_counts K.p data s m) ih
            _ = _ := by ring
    exact hlist (live L Ms)
  have hrate : rateS ≤ 2 * ν := by
    unfold rateS
    have hcard_eq : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ν := by
      rw [GraphView.card_randomness]; unfold ν; norm_num
    rw [hcard_eq]
    calc ν * ((1 - landing) + 1) ≤ ν * (1 + 1) := mul_le_mul_right (add_le_add tsub_le_self le_rfl) _
      _ = 2 * ν := by rw [one_add_one_eq_two, mul_comm]
  have hy_le : y ≤ Qtot := by unfold LiveCachedInv at hLC; omega
  have hlc_le : ((live L Ms).map fun m => cachedCount K.p data m s).sum + y ≤ Qtot := hLC
  have hland_le : ((live L Ms).map fun m => landedCount K.p data m s).sum ≤ Lmax :=
    (sum_landedCount_le_livePairs K.p data hP hM).trans hL
  unfold coinRiskF
  calc ((live L Ms).map fun m => offMass K.p data s m).sum + (y : ℝ≥0∞) * rateS
      ≤ ν * ((((live L Ms).map fun m => cachedCount K.p data m s).sum : ℕ) +
          ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (Lmax : ℝ≥0∞)) + (y : ℝ≥0∞) * (2 * ν) :=
        add_le_add (hsum.trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast hland_le) _)) _))
          (mul_le_mul_right hrate _)
    _ = ν * (((((live L Ms).map fun m => cachedCount K.p data m s).sum + y : ℕ) : ℝ≥0∞) +
          ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (Lmax : ℝ≥0∞)) + (y : ℝ≥0∞) * ν := by push_cast; ring
    _ ≤ ν * ((Qtot : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (Lmax : ℝ≥0∞)) + (Qtot : ℝ≥0∞) * ν := by
        gcongr

/-! ### `A4Unarmed`, `finalA4Unarmed`, and the unarmed contact potential `psiU` -/

/-- Unarmed version of `RecordedPairA`: both queries are outside `F_arm`. -/
def RecordedPairU (K : Ctx) (T : Coordinate → Digest) (s : State) (F_arm : Set FIn) : Prop :=
  ∃ f g : FIn, f ∉ F_arm ∧ g ∉ F_arm ∧ f.Rel g ∧ K.FCT T s f ∧ Ctx.Recd s f ∧ K.FCT T s g ∧ Ctx.Recd s g

/-- Unarmed version of `A4ev`: only considers recorded contacts `f ∉ F_arm`. -/
def A4Unarmed (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (F_arm : Set FIn)
    (outcome : HiddenBridge.Outcome) (R : List Coordinate) : Prop :=
  (∃ f : FIn, f ∉ F_arm ∧ Ctx.Recd s f ∧ K.FCT T s f ∧ f.inC ∈ R) ∨
  (∃ f : FIn, f ∉ F_arm ∧ Ctx.Recd s f ∧ K.FCT T s f ∧
    SigningTranscript.Valid outcome.2.1 ∧
    ∃ digest, HiddenBridge.cachedDigest s.cache K.p root outcome.1.message outcome.1.signature.randomness = some digest ∧
      Landed (digestIndex digest) ∧
      Unsigned outcome.2.1 (outcome.1.message, outcome.1.signature.randomness) ∧
      (Lifetime.localDigestView digest).1 = localIdx f.index ∧
      (Lifetime.localDigestView digest).2 f.κ = f.leaf ∧
      ∀ κ', κ' ≠ f.κ → TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ') ∨
  RecordedPairU K T s F_arm

/-- Final probability of `A4Unarmed` against `completion s.known`. -/
noncomputable def finalA4Unarmed (K : Ctx) (root : Digest) (F_arm : Set FIn)
    (o : Option HiddenBridge.Outcome) (R : List Coordinate) (s : State) : ℝ≥0∞ :=
  o.elim 0 fun outcome =>
    Pr{let T ← completion s.known}[SigningTranscript.Valid outcome.2.1 ∧ A4Unarmed K root T s F_arm outcome R]

/-! ### Unarmed contact potential `psiU` -/

/-- Settled condition for `f` in `psiU`: either `f.inC ∈ R` or some unsigned pair in `P` is already near-covered at `f`. -/
def SettledU (f : FIn) (P : List PV) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) : Prop :=
  Settled R f ∨ NearAtAny f (unsignedPV L P) d

noncomputable def gU (P : List PV) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate)
    (C : ℝ≥0∞) (f : FIn) : ℝ≥0∞ :=
  if SettledU f P L d R then 1 else C

theorem gU_mono (P : List PV) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate)
    {C₁ C₂ : ℝ≥0∞} (h : C₁ ≤ C₂) (f : FIn) : gU P L d R C₁ f ≤ gU P L d R C₂ f := by
  unfold gU
  split_ifs
  · exact le_rfl
  · exact h

theorem gU_le_one (P : List PV) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate)
    {C : ℝ≥0∞} (h : C ≤ 1) (f : FIn) : gU P L d R C f ≤ 1 := by
  unfold gU
  split_ifs
  · exact le_rfl
  · exact h

/-- Weighted sum over unarmed recorded FORS leaf queries (`f ∉ F_arm`). -/
noncomputable def wsumU (K : Ctx) (F_arm : Set FIn) (g : FIn → ℝ≥0∞) (s : State) : ℝ≥0∞ :=
  K.wsum (fun f => if f ∈ F_arm then 0 else g f) s

theorem wsumU_mono_g (K : Ctx) (F_arm : Set FIn) {g₁ g₂ : FIn → ℝ≥0∞} (h : ∀ f, g₁ f ≤ g₂ f) (s : State) :
    wsumU K F_arm g₁ s ≤ wsumU K F_arm g₂ s :=
  wsum_mono_g K (fun f => by split_ifs; exact le_rfl; exact h f) s

/-- Later-partner weight restricted to `g ∉ F_arm`. -/
noncomputable def plwU (K : Ctx) (F_arm : Set FIn) (s : State) (f : FIn) : ℝ≥0∞ :=
  ∑ g, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then K.cw s g else 0

/-- Signature index-hit + failure risk: `(N - L.length) * (idxRate + failMass Fail)`. -/
noncomputable def sigIdxRisk (Fail : Finset (Fin (2 ^ subtreeHeight))) (L : QueryLog SigningSpec) : ℝ≥0∞ :=
  ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * (idxRate + failMass Fail)

/-- Future-digest near-cover risk at a single leaf: `(2^forsHeight)⁻¹ * potG ... witnessNearU ... [] ... y`. -/
noncomputable def nearFutRisk (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (y : ℕ) : ℝ≥0∞ :=
  ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
    potG K.p data witnessNearU wbar 0 Fail (fun _ => False) s [] Ms L d y

/-- Unarmed coefficient of `f` (excluding `plwU`). -/
noncomputable def baseCoefU (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (y : ℕ) : ℝ≥0∞ :=
  sigIdxRisk Fail L + coinRiskF K data s Ms L y + nearFutRisk K data wbar Fail s Ms L d y + (y : ℝ≥0∞) * ν

/-- Full capped coefficient of an unarmed contact `f`. -/
noncomputable def coefU (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (s : State) (F_arm : Set FIn) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (y : ℕ) (f : FIn) : ℝ≥0∞ :=
  min 1 (baseCoefU K data wbar Fail s Ms L d y + plwU K F_arm s f)

/-- The unarmed FORS contact potential `psiU`! -/
noncomputable def psiU (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (s : State) (F_arm : Set FIn) (P : List PV)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) (y : ℕ) : ℝ≥0∞ :=
  if signatureLimit < L.length then 0
  else wsumU K F_arm (fun f => gU P L d R (coefU K data wbar Fail s F_arm Ms L d y f) f) s

/-! ### Completion bound: `finalA4Unarmed ≤ psiU` -/

theorem finalA4Unarmed_le_psiU (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (s : State) (F_arm : Set FIn) (P : List PV)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate)
    (hD : DInv R d) (hPV : ∀ q, LandedIn K.p data s q → (q, pview K.p data s q) ∈ P)
    (o : Option HiddenBridge.Outcome)
    (ho : ∀ outcome, o = some outcome → outcome.2.1 = L)
    (y : ℕ) :
    finalA4Unarmed K data.root F_arm o R s ≤ psiU K data wbar Fail s F_arm P Ms L d R y := by
  cases o with
  | none => exact bot_le
  | some outcome =>
      have hL_eq : outcome.2.1 = L := ho outcome rfl
      by_cases hL : signatureLimit < L.length
      · unfold finalA4Unarmed
        simp only [Option.elim]
        refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) bot_le
        have hlen := h.1
        rw [hL_eq] at hlen
        simp only [SigningTranscript.Valid] at hlen
        omega
      · unfold psiU
        rw [ite_eq_right hL]
        unfold finalA4Unarmed
        simp only [Option.elim]
        have hpt : ∀ T, SigningTranscript.Valid outcome.2.1 ∧ A4Unarmed K data.root T s F_arm outcome R →
            (∃ f : FIn, f ∉ F_arm ∧ Ctx.Recd s f ∧ K.FCT T s f ∧ SettledU f P L d R) ∨
            (∃ f g : FIn, f ∉ F_arm ∧ g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧
              Ctx.Recd s f ∧ K.FCT T s f ∧ Ctx.Recd s g ∧ K.FCT T s g) := by
          rintro T ⟨_, hrev | hnear | hpair⟩
          · obtain ⟨f, hfa, hrec, hfct, hmem⟩ := hrev
            exact Or.inl ⟨f, hfa, hrec, hfct, Or.inl hmem⟩
          · obtain ⟨f, hfa, hrec, hfct, _, digest, hdig, hland, huns, hidx, hlf, hcov⟩ := hnear
            refine Or.inl ⟨f, hfa, hrec, hfct, Or.inr ?_⟩
            set q : Pair := (outcome.1.message, outcome.1.signature.randomness)
            have hpb : HiddenBridge.cachedDigest s.cache K.p data.root outcome.1.message
                outcome.1.signature.randomness = (pcache K.p data q.1 s q.2).map truncateMessageDigest := rfl
            rw [hpb] at hdig
            cases hpc : pcache K.p data q.1 s q.2 with
            | none => rw [hpc] at hdig; cases hdig
            | some u =>
                rw [hpc] at hdig
                have hdig' : truncateMessageDigest u = digest := by simpa using hdig
                subst hdig'
                have hlandIn : LandedIn K.p data s q :=
                  ⟨u firstCall, cached_of_pcache K.p data (p := q) hpc firstCall,
                    by rwa [Concrete.digestIndex_truncate] at hland⟩
                have hmemP : (q, pview K.p data s q) ∈ P := hPV q hlandIn
                have hv : pview K.p data s q = Lifetime.localDigestView (truncateMessageDigest u) :=
                  pview_of_pcache (q := q) hpc
                have hunsL : Unsigned L q := by rw [← hL_eq]; exact huns
                refine ⟨(q, pview K.p data s q), List.mem_filter.2 ⟨hmemP, by simpa using hunsL⟩, ?_⟩
                rw [hv]
                exact ⟨hidx, hlf, fun κ' hκ' => treeCovered_of_treeCov hD _ κ' (hcov κ' hκ')⟩
          · obtain ⟨f, g, hfa, hga, hrel, hf, hrf, hg, hrg⟩ := hpair
            have hne : (f.inC, f.v) ≠ (g.inC, g.v) := fun heq => by
              have hfg := FIn.key_inj heq; subst hfg; exact hrel.2 rfl
            rcases older_total hne hrf hrg with hlt | hlt
            · exact Or.inr ⟨f, g, hfa, hga, hrel, hlt, hrf, hf, hrg, hg⟩
            · exact Or.inr ⟨g, f, hga, hfa, ⟨hrel.1.symm, hrel.2.symm⟩, hlt, hrg, hg, hrf, hf⟩
        have hsum_bd : ∀ T, (if SigningTranscript.Valid outcome.2.1 ∧ A4Unarmed K data.root T s F_arm outcome R
            then (1 : ℝ≥0∞) else 0) ≤
            ∑ f : FIn, if Ctx.Recd s f ∧ f ∉ F_arm then
              (if K.FCT T s f then (if SettledU f P L d R then 1 else
                min 1 (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0)) else 0)
            else 0 := by
          intro T
          split_ifs with hA
          swap
          · exact bot_le
          rcases hpt T hA with ⟨f, hfa, hrec, hfct, hset⟩ | ⟨f, g, hfa, hga, hrel, hlat, hrf, hf, hrg, hg⟩
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ f))
            rw [ite_eq_left ⟨hrec, hfa⟩, ite_eq_left hfct, ite_eq_left hset]
          · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ f))
            rw [ite_eq_left ⟨hrf, hfa⟩, ite_eq_left hf]
            split_ifs
            · exact le_rfl
            · refine le_min le_rfl ?_
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ g))
              rw [ite_eq_left ⟨hga, hrel, hlat, hg⟩]
        rw [OracleComp.prEvent_eq_tsum_ite]
        calc ∑' T, (if SigningTranscript.Valid outcome.2.1 ∧ A4Unarmed K data.root T s F_arm outcome R
              then Pr{let x ← completion s.known}[x = T] else 0)
            = ∑' T, Pr{let x ← completion s.known}[x = T] *
              (if SigningTranscript.Valid outcome.2.1 ∧ A4Unarmed K data.root T s F_arm outcome R then 1 else 0) :=
              tsum_congr fun T => by split_ifs <;> simp
          _ ≤ ∑' T, Pr{let x ← completion s.known}[x = T] *
              (∑ f : FIn, if Ctx.Recd s f ∧ f ∉ F_arm then
                (if K.FCT T s f then (if SettledU f P L d R then 1 else
                  min 1 (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0)) else 0)
              else 0) := tsum_le_tsum fun T => mul_le_mul_right (hsum_bd T) _
          _ = ∑ f : FIn, ∑' T, Pr{let x ← completion s.known}[x = T] *
              (if Ctx.Recd s f ∧ f ∉ F_arm then
                (if K.FCT T s f then (if SettledU f P L d R then 1 else
                  min 1 (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0)) else 0)
              else 0) := by
              simp_rw [Finset.mul_sum]; rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          _ ≤ wsumU K F_arm (fun f => gU P L d R (coefU K data wbar Fail s F_arm Ms L d y f) f) s := by
              unfold wsumU Ctx.wsum
              refine Finset.sum_le_sum fun f _ => ?_
              by_cases hr : Ctx.Recd s f
              · rw [ite_eq_left hr]
                dsimp only
                by_cases hfa : f ∈ F_arm
                · rw [ite_eq_left hfa, zero_mul]
                  simp only [hr, hfa, not_true_eq_false, and_false, ite_false, mul_zero, tsum_zero, le_refl]
                · rw [ite_eq_right hfa]
                  simp only [hr, hfa, not_false_eq_true, and_self, ite_true]
                  by_cases hset : SettledU f P L d R
                  · unfold gU; simp_rw [ite_eq_left hset]; rw [one_mul]
                    have h1 := K.prob_fct s f
                    rw [OracleComp.prEvent_eq_tsum_ite] at h1
                    have hrew : (∑' T, Pr{let x ← completion s.known}[x = T] * (if K.FCT T s f then 1 else 0)) =
                        ∑' T, (if K.FCT T s f then Pr{let x ← completion s.known}[x = T] else 0) :=
                      tsum_congr fun T => by split_ifs <;> simp
                    rw [hrew]; exact h1.le
                  · unfold gU; simp_rw [ite_eq_right hset]
                    have hcap : ∀ T, (if K.FCT T s f then
                        min (1 : ℝ≥0∞) (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0) else 0) ≤
                        (if K.FCT T s f then 1 else 0) := fun T => by
                      split_ifs
                      · exact min_le_left _ _
                      · exact le_rfl
                    have hpair_bd : ∑' T, Pr{let x ← completion s.known}[x = T] *
                        (if K.FCT T s f then
                          min 1 (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0) else 0) ≤
                        plwU K F_arm s f * K.cw s f := by
                      calc _ ≤ ∑' T, Pr{let x ← completion s.known}[x = T] *
                            (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then
                              (if K.FCT T s f ∧ K.FCT T s g then (1 : ℝ≥0∞) else 0) else 0) := by
                            refine tsum_le_tsum fun T => mul_le_mul_right ?_ _
                            by_cases hf : K.FCT T s f
                            · rw [ite_eq_left hf]
                              refine (min_le_right _ _).trans (Finset.sum_le_sum fun g _ => ?_)
                              by_cases hg : g ∉ F_arm ∧ f.Rel g ∧ Later s f g
                              · rw [ite_eq_left hg]; by_cases hfg : K.FCT T s g
                                · rw [ite_eq_left ⟨hg.1, hg.2.1, hg.2.2, hfg⟩, ite_eq_left ⟨hf, hfg⟩]
                                · rw [ite_eq_right (fun h => hfg h.2.2.2), ite_eq_right (fun h => hfg h.2)]
                              · rw [ite_eq_right hg, ite_eq_right (fun h => hg ⟨h.1, h.2.1, h.2.2.1⟩)]
                            · rw [ite_eq_right hf]; exact bot_le
                        _ = ∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then
                              Pr{let T ← completion s.known}[K.FCT T s f ∧ K.FCT T s g] else 0 := by
                            simp_rw [Finset.mul_sum]
                            rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
                            refine Finset.sum_congr rfl fun g _ => ?_
                            by_cases hg : g ∉ F_arm ∧ f.Rel g ∧ Later s f g
                            · simp_rw [ite_eq_left hg]
                              rw [OracleComp.prEvent_eq_tsum_ite]
                              exact tsum_congr fun T => by split_ifs <;> simp
                            · simp only [ite_eq_right hg, mul_zero, tsum_zero]
                        _ = ∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then K.cw s f * K.cw s g else 0 := by
                            refine Finset.sum_congr rfl fun g _ => ?_
                            split_ifs with hg
                            · have hne : f.outC ≠ g.outC := fun e => by
                                unfold FIn.outC at e
                                have h1 : f.κ = g.κ ∧ f.leaf = g.leaf := by injection e; exact ⟨‹_›, ‹_›⟩
                                exact hg.2.1.2 (Prod.ext h1.1 h1.2)
                              exact K.prob_fct2 s f g hne
                            · rfl
                        _ = plwU K F_arm s f * K.cw s f := by
                            unfold plwU; rw [Finset.sum_mul]
                            refine Finset.sum_congr rfl fun g _ => ?_
                            split_ifs <;> ring
                    have hle1 : ∑' T, Pr{let x ← completion s.known}[x = T] *
                        (if K.FCT T s f then
                          min 1 (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g ∧ K.FCT T s g then 1 else 0) else 0) ≤
                        K.cw s f := by
                      have h1 := K.prob_fct s f
                      rw [OracleComp.prEvent_eq_tsum_ite] at h1
                      have hrew : (∑' T, Pr{let x ← completion s.known}[x = T] * (if K.FCT T s f then 1 else 0)) =
                          ∑' T, (if K.FCT T s f then Pr{let x ← completion s.known}[x = T] else 0) :=
                        tsum_congr fun T => by split_ifs <;> simp
                      calc _ ≤ ∑' T, Pr{let x ← completion s.known}[x = T] * (if K.FCT T s f then 1 else 0) :=
                            tsum_le_tsum fun T => by gcongr; exact hcap T
                        _ = _ := hrew
                        _ ≤ K.cw s f := h1.le
                    unfold coefU
                    rw [mul_comm _ (K.cw s f), mul_min_ennreal, mul_one]
                    exact le_min hle1 (hpair_bd.trans (by rw [mul_comm]; exact mul_le_mul_right le_add_self _))
              · rw [ite_eq_right hr]
                simp only [hr, false_and, ite_false, mul_zero, tsum_zero, le_refl]

/-! ### Step lemmas for `psiU`: new pair, ordinary query, signing call -/

/-- Helper: `K.cw` is unchanged by `storeAll` when none of the stored inputs is a FORS leaf input. -/
theorem cw_storeAll_other (K : Ctx) : ∀ {n : ℕ} (x : Fin n → HashInput) (u : Fin n → HashOutput) (s : State),
    Function.Injective x → (∀ i, s.cache (x i) = none) → (∀ i, K.initial (x i) = none) →
    (∀ i (f : FIn), x i ≠ f.input K.p) → ∀ f, K.cw (storeAll x u s) f = K.cw s f
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, x, u, s, hx, hc, hi, hF, f => by
      rw [storeAll_succ, cw_storeAll_other K (Fin.tail x) (Fin.tail u) _
        (fun a b e => Fin.succ_injective _ (hx e))
        (fun i => by
          show (s.store (x 0) (u 0)).cache (x i.succ) = none
          rw [store_cache_ne s (x 0) _ (fun e => Fin.succ_ne_zero i (hx e))]
          exact hc i.succ)
        (fun i => hi i.succ) (fun i => hF i.succ) f,
        K.cw_store_other (u 0) (hc 0) (hi 0) (hF 0 f)]

/-- `psiU` is a zero-payment supermartingale on a fresh message-digest pair! -/
theorem psiU_newPair {Cmax Lmax : ℕ} (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (hfair : FairS wbar Cmax Lmax)
    {s : State} {F_arm : Set FIn} {P : List PV} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {y : ℕ}
    (hP : PInv K.p data s (P.map Prod.fst)) (hM : MInv K.p data s Ms)
    (p : Pair) (hp0 : s.cache (pblk K.p data p firstCall) = none)
    (hprep : Prepared K.initial s)
    (hrate : MsgLive L p.1 → Rate K.p data wbar s p.1) :
    pairE (fun u => psiU K data wbar Fail (withPair K.p data s p u) F_arm (addPairPV P p u)
        (addMsg Ms p.1) L d R y) ≤
      psiU K data wbar Fail s F_arm P Ms L d R (y + 1) := by
  unfold psiU
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, pairE_const, le_refl]
  simp only [ite_eq_right hL]
  have hfresh : ∀ call, s.cache (pblk K.p data p call) = none := hP.first p hp0
  have hi : ∀ call, K.initial (pblk K.p data p call) = none := fun call =>
    initial_none_of_fresh K.initial s hprep _ (hfresh call)
  have hnf : ∀ (call : DigestCall) (f : FIn), pblk K.p data p call ≠ f.input K.p := fun call f =>
    msg_ne_fleaf (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hcw_eq : ∀ u f, K.cw (withPair K.p data s p u) f = K.cw s f := fun u f =>
    cw_storeAll_other K (pblk K.p data p) u s (pblk_call_injective K.p data p) hfresh hi hnf f
  have hplw_eq : ∀ u f, plwU K F_arm (withPair K.p data s p u) f = plwU K F_arm s f := fun u f => by
    unfold plwU
    refine Finset.sum_congr rfl fun g _ => ?_
    have hlat : Later (withPair K.p data s p u) f g ↔ Later s f g := by
      unfold Later withPair; rw [(storeAll_known _ _ _).2]
    simp only [hlat, hcw_eq u g]
  have hrec_eq : ∀ u f, Ctx.Recd (withPair K.p data s p u) f ↔ Ctx.Recd s f := fun u f => by
    unfold Ctx.Recd withPair; rw [(storeAll_known _ _ _).2]
  unfold wsumU Ctx.wsum
  simp only [hrec_eq, hcw_eq]
  have hswap : pairE (fun u => ∑ f : FIn, if Ctx.Recd s f then
        (if f ∈ F_arm then 0 else gU (addPairPV P p u) L d R
          (coefU K data wbar Fail (withPair K.p data s p u) F_arm (addMsg Ms p.1) L d y f) f) * K.cw s f else 0) =
      ∑ f : FIn, if Ctx.Recd s f then
        (if f ∈ F_arm then 0 else pairE (fun u => gU (addPairPV P p u) L d R
          (coefU K data wbar Fail (withPair K.p data s p u) F_arm (addMsg Ms p.1) L d y f) f)) * K.cw s f else 0 := by
    unfold pairE
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hrf : Ctx.Recd s f
    · rw [ite_eq_left hrf]
      by_cases hfa : f ∈ F_arm
      · simp [hfa]
      · rw [ite_eq_right hfa]
        simp only [ite_eq_left hrf, ite_eq_right hfa]
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun u => by ring
    · simp [hrf]
  rw [hswap]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hrf : Ctx.Recd s f
  · rw [ite_eq_left hrf, ite_eq_left hrf]
    by_cases hfa : f ∈ F_arm
    · simp [hfa]
    · rw [ite_eq_right hfa, ite_eq_right hfa]
      refine mul_le_mul_left (a := K.cw s f) ?_
      by_cases hset : SettledU f P L d R
      · unfold gU; rw [ite_eq_left hset]
        have hle1 : ∀ u, gU (addPairPV P p u) L d R
            (coefU K data wbar Fail (withPair K.p data s p u) F_arm (addMsg Ms p.1) L d y f) f ≤ 1 := fun u =>
          gU_le_one _ _ _ _ (min_le_left _ _) f
        exact (pairE_mono hle1).trans (by rw [pairE_const])
      · unfold gU; rw [ite_eq_right hset]
        have hpt : ∀ u, gU (addPairPV P p u) L d R
            (coefU K data wbar Fail (withPair K.p data s p u) F_arm (addMsg Ms p.1) L d y f) f ≤
            min 1 ((if Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d then 1 else 0) +
              (sigIdxRisk Fail L + coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y +
                nearFutRisk K data wbar Fail (withPair K.p data s p u) (addMsg Ms p.1) L d y +
                (y : ℝ≥0∞) * ν + plwU K F_arm s f)) := fun u => by
          unfold gU
          by_cases hset' : SettledU f (addPairPV P p u) L d R
          · rw [ite_eq_left hset']
            have hnew : Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d := by
              rcases hset' with hs | ⟨pv, hpv, hna⟩
              · exact absurd (Or.inl hs) hset
              · unfold addPairPV unsignedPV at hpv
                split_ifs at hpv with hl
                · rw [List.filter_cons] at hpv
                  split_ifs at hpv with hml
                  · rcases List.mem_cons.1 hpv with rfl | hpv'
                    · exact ⟨hl, hna⟩
                    · exact absurd (Or.inr ⟨pv, hpv', hna⟩) hset
                  · exact absurd (Or.inr ⟨pv, hpv, hna⟩) hset
                · exact absurd (Or.inr ⟨pv, hpv, hna⟩) hset
            rw [ite_eq_left hnew]
            exact le_min le_rfl le_self_add
          · rw [ite_eq_right hset']
            unfold coefU baseCoefU
            rw [hplw_eq u f]
            exact min_le_min le_rfl le_add_self
        refine (pairE_mono hpt).trans ?_
        refine (pairE_min_leF _).trans (min_le_min le_rfl ?_)
        rw [pairE_add, pairE_add, pairE_add, pairE_add, pairE_add, pairE_const, pairE_const, pairE_const]
        have hcoin := coinRiskF_newPair K data hM L p hp0 y
        have hnear_step : pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d
              then (1 : ℝ≥0∞) else 0) +
            pairE (fun u => nearFutRisk K data wbar Fail (withPair K.p data s p u) (addMsg Ms p.1) L d y) ≤
            nearFutRisk K data wbar Fail s Ms L d (y + 1) := by
          unfold nearFutRisk potG coreG
          simp only [false_or, hL, ite_false, List.map_nil, List.sum_nil, zero_add]
          have hhit_le : pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d
                then (1 : ℝ≥0∞) else 0) ≤
              ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) y := by
            have hrew : (fun u => if Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d
                then (1 : ℝ≥0∞) else 0) =
                fun u => if Landed (blockIndex (u firstCall)) then witnessNearAt f (viewOf u) d else 0 := funext fun u => by
              unfold witnessNearAt; split_ifs <;> simp_all
            rw [hrew, pairE_landed (fun v => witnessNearAt f v d) 0, mul_zero, add_zero]
            change priceW (witnessNearAt f) d ≤ _
            refine (priceW_witnessNearAt_le f d).trans (mul_le_mul_right ?_ _)
            unfold hValueG priceNear
            have hbase : excessW witnessNearU 0 d = priceW witnessNearU d := by unfold excessW; simp
            rw [← hbase]
            exact base_le_termO hfair.le_one (excessW_props witnessNearU_props ENNReal.zero_ne_top)
              s Ms L (fun _ => False) d (signatureLimit - L.length) y
          have hhv : pairE (fun u => hValueG K.p data witnessNearU wbar 0 (withPair K.p data s p u)
                (addMsg Ms p.1) L d (signatureLimit - L.length) y) ≤
              hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) := by
            unfold hValueG
            exact termO_newPair hfair.le_one (excessW_props witnessNearU_props ENNReal.zero_ne_top)
              hM p hp0 L (fun _ => False) hrate d (signatureLimit - L.length) y
          have hhv_mono : hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) y ≤
              hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) := by
            unfold hValueG
            exact termO_mono hfair.le_one (excessW_props witnessNearU_props ENNReal.zero_ne_top)
              s Ms L (fun _ => False) d (signatureLimit - L.length) (Nat.le_succ y)
          rw [pairE_const_mul, pairE_add, pairE_const, pairE_const_mul, pairE_add, pairE_const]
          calc _ ≤ ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                  ((y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                    failMass Fail) + ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * failMass Fail) :=
              add_le_add (hhit_le.trans (mul_le_mul_right hhv_mono _))
                (mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add hhv le_rfl) _) le_rfl) _)
            _ ≤ ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                  (((y + 1 : ℕ) : ℝ≥0∞) *
                    (hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                      failMass Fail) + ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * failMass Fail) := by
              rw [← mul_add]
              refine mul_le_mul_right ?_ _
              rw [Nat.cast_add, Nat.cast_one]
              calc hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                    ((y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                      failMass Fail) + ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * failMass Fail)
                  ≤ (hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) + failMass Fail) +
                    ((y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 s Ms L d (signatureLimit - L.length) (y + 1) +
                      failMass Fail) + ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * failMass Fail) :=
                    add_le_add le_self_add le_rfl
                _ = _ := by ring
        unfold baseCoefU
        calc _ = sigIdxRisk Fail L + pairE (fun u => coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y) +
              (pairE (fun u => if Landed (blockIndex (u firstCall)) ∧ NearAt f (viewOf u) d
                then (1 : ℝ≥0∞) else 0) +
               pairE (fun u => nearFutRisk K data wbar Fail (withPair K.p data s p u) (addMsg Ms p.1) L d y)) +
              (y : ℝ≥0∞) * ν + plwU K F_arm s f := by ring
          _ ≤ sigIdxRisk Fail L + coinRiskF K data s Ms L (y + 1) +
              nearFutRisk K data wbar Fail s Ms L d (y + 1) +
              ((y + 1 : ℕ) : ℝ≥0∞) * ν + plwU K F_arm s f := by
              refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl hcoin) hnear_step) ?_) le_rfl
              exact mul_le_mul_left (by exact_mod_cast Nat.le_succ y) _
  · rw [ite_eq_right hrf, ite_eq_right hrf]

/-- Helper: monotonicity of `wsumU ... (min 1 (C + plwU ...))` under enlarging `F_arm`, raising `C`,
and preserving `Recd`, `Later`, and `cw`. -/
private theorem wsumU_mono_state (K : Ctx) {F_arm F_arm' : Set FIn} (hFsub : F_arm ⊆ F_arm')
    {P : List PV} {L : QueryLog SigningSpec} {d : Multiset View} {R : List Coordinate}
    {C₁ C₂ : ℝ≥0∞} (hC : C₁ ≤ C₂) {s₁ s₂ : State}
    (hrec : ∀ f, Ctx.Recd s₁ f ↔ Ctx.Recd s₂ f)
    (hlat : ∀ f g, Later s₁ f g ↔ Later s₂ f g)
    (hcw : ∀ f, K.cw s₁ f = K.cw s₂ f) :
    wsumU K F_arm' (fun f => gU P L d R (min 1 (C₁ + plwU K F_arm' s₁ f)) f) s₁ ≤
      wsumU K F_arm (fun f => gU P L d R (min 1 (C₂ + plwU K F_arm s₂ f)) f) s₂ := by
  have hplw : ∀ f, plwU K F_arm' s₁ f ≤ plwU K F_arm s₂ f := fun f => by
    unfold plwU
    refine Finset.sum_le_sum fun g _ => ?_
    rw [hcw g]
    by_cases h1 : g ∉ F_arm' ∧ f.Rel g ∧ Later s₁ f g
    · have h2 : g ∉ F_arm ∧ f.Rel g ∧ Later s₂ f g := ⟨fun hm => h1.1 (hFsub hm), h1.2.1, (hlat f g).1 h1.2.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]; exact bot_le
  unfold wsumU Ctx.wsum
  refine Finset.sum_le_sum fun f _ => ?_
  dsimp only
  rw [hrec f, hcw f]
  by_cases hr : Ctx.Recd s₂ f
  · rw [ite_eq_left hr, ite_eq_left hr]
    by_cases hf1 : f ∈ F_arm'
    · rw [ite_eq_left hf1, zero_mul]; exact bot_le
    · have hf2 : f ∉ F_arm := fun hm => hf1 (hFsub hm)
      rw [ite_eq_right hf1, ite_eq_right hf2]
      exact mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl (add_le_add hC (hplw f))) f) _
  · rw [ite_eq_right hr, ite_eq_right hr]

private theorem plwU_expose_mean (K : Ctx) (F_arm : Set FIn) (s : State) (c : Coordinate)
    (hc : s.known c = none) (f : FIn) :
    ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * plwU K F_arm (s.expose c v) f =
      plwU K F_arm s f := by
  simp only [probOutput_digest]
  rw [tsum_fintype]
  unfold plwU
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g ∉ F_arm ∧ f.Rel g ∧ Later s f g
  · have h' : ∀ v, g ∉ F_arm ∧ f.Rel g ∧ Later (s.expose c v) f g := fun _ => h
    simp only [ite_eq_left (h' _), ite_eq_left h]
    exact K.mean_cw s c hc g
  · have h' : ∀ v, ¬(g ∉ F_arm ∧ f.Rel g ∧ Later (s.expose c v) f g) := fun _ => h
    simp only [ite_eq_right (h' _), ite_eq_right h, mul_zero, Finset.sum_const_zero]

private theorem wsumU_sample_le (K : Ctx) (F_arm : Set FIn) (P : List PV) (L : QueryLog SigningSpec)
    (d : Multiset View) (R : List Coordinate) (C : ℝ≥0∞) (s : State) (c : Coordinate) :
    ∑' r, Pr{let x ← sampleCoordinate c s}[x = r] *
        wsumU K F_arm (fun f => gU P L d R (min 1 (C + plwU K F_arm r.2 f)) f) r.2 ≤
      wsumU K F_arm (fun f => gU P L d R (min 1 (C + plwU K F_arm s f)) f) s := by
  cases hc : s.known c with
  | some v =>
      rw [sampleCoordinate_known c s v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [sampleCoordinate_unknown c s hc, OracleComp.tsum_prEvent_map_mul]
      unfold wsumU Ctx.wsum
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_le_sum fun f _ => ?_
      have hR : ∀ v, Ctx.Recd (s.expose c v) f ↔ Ctx.Recd s f := fun _ => Iff.rfl
      simp only [hR]
      by_cases hr : Ctx.Recd s f
      · simp_rw [ite_eq_left hr]
        by_cases hfa : f ∈ F_arm
        · simp only [ite_eq_left hfa, zero_mul, mul_zero, tsum_zero, le_refl]
        · simp_rw [ite_eq_right hfa]
          by_cases hcf : c = f.outC
          · subst hcf
            have hplw_eq : ∀ v, plwU K F_arm (s.expose f.outC v) f = plwU K F_arm s f := fun v => by
              unfold plwU
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hg : g ∉ F_arm ∧ f.Rel g ∧ Later s f g
              · have hne : g.outC ≠ f.outC := fun e => by
                  unfold FIn.outC at e
                  have h1 : g.κ = f.κ ∧ g.leaf = f.leaf := by injection e; exact ⟨‹_›, ‹_›⟩
                  exact hg.2.1.2 (Prod.ext h1.1.symm h1.2.symm)
                have hlat : Later (s.expose f.outC v) f g ↔ Later s f g := Iff.rfl
                simp only [hlat, ite_eq_left hg]
                exact K.cw_expose_ne s f.outC v g hne
              · have hlat : Later (s.expose f.outC v) f g ↔ Later s f g := Iff.rfl
                simp only [hlat, ite_eq_right hg]
            simp only [hplw_eq]
            have hpull : ∀ v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                (gU P L d R (min 1 (C + plwU K F_arm s f)) f * K.cw (s.expose f.outC v) f) =
                gU P L d R (min 1 (C + plwU K F_arm s f)) f *
                  (Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.cw (s.expose f.outC v) f) := fun _ => by ring
            simp_rw [hpull]
            rw [ENNReal.tsum_mul_left]
            simp only [probOutput_digest]
            rw [tsum_fintype, K.mean_cw s f.outC hc f]
          · have hcw_eq : ∀ v, K.cw (s.expose c v) f = K.cw s f := fun v =>
              K.cw_expose_ne s c v f (Ne.symm hcf)
            simp only [hcw_eq]
            have hpull : ∀ v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                (gU P L d R (min 1 (C + plwU K F_arm (s.expose c v) f)) f * K.cw s f) =
                (Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                  gU P L d R (min 1 (C + plwU K F_arm (s.expose c v) f)) f) * K.cw s f := fun _ => by ring
            simp_rw [hpull]
            rw [ENNReal.tsum_mul_right]
            refine mul_le_mul_left ?_ _
            unfold gU
            by_cases hset : SettledU f P L d R
            · simp only [ite_eq_left hset, mul_one, OracleComp.tsum_prEvent_eq_one, le_refl]
            · simp only [ite_eq_right hset]
              refine (tsum_min_leF _ _).trans (min_le_min le_rfl ?_)
              simp_rw [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul,
                plwU_expose_mean K F_arm s c hc f]
      · simp only [ite_eq_right hr, mul_zero, tsum_zero, le_refl]

/-- `psiU` through an ordinary query `x` (which is not a new digest pair):
- if `¬IsFleafIn K.p x` OR `armNow = true` (putting `f` into `F_arm`), zero payment;
- if `IsFleafIn K.p x` and `¬NearAny (unsignedPV L P) d`, payment is at most `ν * min 1 (baseCoefU ... y)`! -/
theorem psiU_ordinary (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hw : wbar ≤ 1)
    {s : State} {F_arm : Set FIn} {P : List PV} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} {y : ℕ}
    (hinv : K.Inv s) (hgc : GuessCached model s) (hrinv : ∀ c ∈ R, s.known c ≠ none)
    (hP : PInv K.p data s (P.map Prod.fst))
    (x : HashInput) (hnew : ¬∃ (q : Pair) (call : DigestCall), x = ForsPotential.pblk K.p data q call ∧
      s.cache (ForsPotential.pblk K.p data q firstCall) = none)
    (armNow : Bool)
    (hnotNear : armNow = false → (∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none) →
      ¬NearAny (unsignedPV L P) d) :
    let F_arm' := if armNow then
        (if h : ∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none then insert h.choose F_arm else F_arm)
      else F_arm
    ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
        psiU K data wbar Fail r.2 F_arm' P Ms L d R y ≤
      psiU K data wbar Fail s F_arm P Ms L d R (y + 1) +
        (if armNow = false ∧ ∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none then
          ν * min 1 (baseCoefU K data wbar Fail s Ms L d y) else 0) := by
  intro F_arm'
  unfold psiU
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, mul_zero, tsum_zero]; exact bot_le
  simp only [ite_eq_right hL]
  set C' := baseCoefU K data wbar Fail s Ms L d y with hC'
  set Cb := baseCoefU K data wbar Fail s Ms L d (y + 1) with hCb
  have hCC : C' + ν ≤ Cb := by
    rw [hC', hCb]; unfold baseCoefU
    have h1 : coinRiskF K data s Ms L y ≤ coinRiskF K data s Ms L (y + 1) :=
      coinRiskF_mono K data s Ms L (Nat.le_succ y)
    have h2 : nearFutRisk K data wbar Fail s Ms L d y ≤ nearFutRisk K data wbar Fail s Ms L d (y + 1) := by
      unfold nearFutRisk potG coreG
      simp only [false_or, hL, ite_false, List.map_nil, List.sum_nil, zero_add]
      refine mul_le_mul_right (add_le_add (mul_le_mul' (by exact_mod_cast Nat.le_succ y)
        (add_le_add (termO_mono hw (excessW_props witnessNearU_props ENNReal.zero_ne_top)
          s Ms L (fun _ => False) d (signatureLimit - L.length) (Nat.le_succ y)) le_rfl)) le_rfl) _
    calc sigIdxRisk Fail L + coinRiskF K data s Ms L y + nearFutRisk K data wbar Fail s Ms L d y + (y : ℝ≥0∞) * ν + ν
        = sigIdxRisk Fail L + coinRiskF K data s Ms L y + nearFutRisk K data wbar Fail s Ms L d y +
            ((y + 1 : ℕ) : ℝ≥0∞) * ν := by push_cast; ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl
  have hbase_le : ∀ r ∈ support (ordinaryStep model x s.known s),
      baseCoefU K data wbar Fail r.2 Ms L d y ≤ C' := by
    intro r hr
    have hext := ordinaryStep_extends model x s r hr
    have hblocks := same_blocks (parameter := K.p) (data := data) hext (ordinaryStep_cache_ne model x s r hr) hnew
    have hcalls : ∀ q : Pair, LandedIn K.p data s q → ∀ call,
        r.2.cache (pblk K.p data q call) = s.cache (pblk K.p data q call) := fun q hq call => by
      obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 (hP.all q hq call)
      rw [hw']; exact hext.1 _ w hw'
    rw [hC']; unfold baseCoefU
    refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) le_rfl
    · unfold coinRiskF; simp only [offMass_blocks hblocks, le_refl]
    · unfold nearFutRisk potG coreG
      simp only [false_or, hL, ite_false, List.map_nil, List.sum_nil, zero_add]
      refine mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add ?_ le_rfl) _) le_rfl) _
      unfold hValueG
      rw [termO_blocks wbar hblocks hcalls]
  have hFsub : F_arm ⊆ F_arm' := by
    dsimp only [F_arm']
    split_ifs
    · exact Set.subset_insert _ _
    · exact Set.Subset.rfl
    · exact Set.Subset.rfl
  have hpt : ∀ r ∈ support (ordinaryStep model x s.known s),
      wsumU K F_arm' (fun f => gU P L d R (coefU K data wbar Fail r.2 F_arm' Ms L d y f) f) r.2 ≤
        wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 := fun r hr =>
    wsumU_mono_g K F_arm' (fun f => gU_mono P L d R (min_le_min le_rfl (add_le_add (hbase_le r hr) le_rfl)) f) r.2
  refine le_trans (b := ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
      wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2)
    (tsum_le_tsum fun r => ?_) ?_
  · by_cases hr : r ∈ support (ordinaryStep model x s.known s)
    · exact mul_le_mul_right (hpt r hr) _
    · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
  -- Helper: GuessCached for FIn
  have hgcF : ∀ f : FIn, Ctx.Recd s f → s.cache (f.input K.p) ≠ none := fun f hrec => by
    obtain ⟨y0, a, v, hp, hg, hc⟩ := hgc (f.inC, f.v) hrec
    have heq := K.input_of_guess model hMp hMi hp hg.symm
    rwa [← heq]
  have hsample_step : ∀ addr : Address,
      ∑' r, Pr{let z ← (fun result => (model.combine addr result.1, result.2)) <$>
          sampleCoordinate (model.outgoing addr) s}[z = r] *
          wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤
        wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := fun addr => by
    rw [OracleComp.tsum_prEvent_map_mul]
    calc _ ≤ ∑' r, Pr{let z ← sampleCoordinate (model.outgoing addr) s}[z = r] *
          wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm r.2 f)) f) r.2 :=
          tsum_le_tsum fun r => mul_le_mul_right (wsumU_mono_state K hFsub (le_self_add.trans hCC)
            (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => rfl)) _
      _ ≤ _ := wsumU_sample_le K F_arm P L d R Cb s (model.outgoing addr)
  unfold ordinaryStep
  cases hparse : model.parse x with
  | none =>
      have hnotF : ∀ f : FIn, x ≠ f.input K.p := fun f heq => by
        rw [hMp, heq] at hparse
        have hsome : HiddenGraph.parse K.p (candidateActive) (f.input K.p) =
            some (Address.fleaf f.index f.κ f.leaf, f.v) :=
          (parse_some_iff K.p (candidateActive) (f.input K.p) (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨rfl, trivial⟩
        rw [hsome] at hparse; cases hparse
      have hsame : ∀ r ∈ support (readOutside x s),
          wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤
            wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
        intro r hr
        cases hcx : s.cache x with
        | some u =>
            rw [readOutside_cached x s u hcx, support_pure, Set.mem_singleton_iff] at hr
            subst hr
            exact wsumU_mono_state K hFsub (le_self_add.trans hCC) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => rfl)
        | none =>
            rw [readOutside_fresh x s hcx, support_map] at hr
            obtain ⟨u, _, rfl⟩ := hr
            have hi := initial_none_of_fresh K.initial s hinv.prepared x hcx
            exact wsumU_mono_state K hFsub (le_self_add.trans hCC) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
              (fun f => K.cw_store_other u hcx hi (hnotF f))
      simp only
      rcases unparsedStep_cases model x s.known s with hstep | ⟨answer, hstep⟩
      · rw [hstep]
        calc _ ≤ ∑' r, Pr{let z ← readOutside x s}[z = r] *
              wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
              refine tsum_le_tsum fun r => ?_
              by_cases hr : r ∈ support (readOutside x s)
              · exact mul_le_mul_right (hsame r hr) _
              · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
          _ = wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
              rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
          _ ≤ _ := le_self_add
      · rw [hstep, OracleComp.tsum_prEvent_pure_mul]
        exact (wsumU_mono_state K hFsub (le_self_add.trans hCC) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
          (fun _ => rfl)).trans le_self_add
  | some q =>
      obtain ⟨addr, v⟩ := q
      rw [hMp] at hparse
      obtain ⟨hx_eq, hact⟩ := (parse_some_iff K.p (candidateActive) x (addr, v)).1 hparse
      rw [hMi]
      cases addr with
      | chain lay tree leaf ci st =>
          have hnotF : ∀ f : FIn, x ≠ f.input K.p := fun f heq => by
            have hsome : HiddenGraph.parse K.p (candidateActive) (f.input K.p) =
                some (Address.fleaf f.index f.κ f.leaf, f.v) :=
              (parse_some_iff K.p (candidateActive) (f.input K.p) (Address.fleaf f.index f.κ f.leaf, f.v)).2 ⟨rfl, trivial⟩
            rw [← heq, hparse] at hsome; cases hsome
          have hnf_g : ∀ f : FIn, (f.inC, f.v) ≠ ((Address.chain lay tree leaf ci st).inputCoordinate, v) :=
            fun f h => by have := congrArg Prod.fst h; cases this
          have hstep_le : ∀ s1 : State, (∀ f, K.cw s1 f = K.cw s f) →
              (∀ f, Ctx.Recd s1 f ↔ Ctx.Recd s f) → (∀ f g, Later s1 f g ↔ Later s f g) →
              s1.cache x = s.cache x →
              ∑' r, Pr{let z ← readOutside x s1}[z = r] *
                  wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤
                wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
            intro s1 hcw1 hrec1 hlat1 hcx1
            have hpt1 : ∀ r ∈ support (readOutside x s1),
                wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤
                  wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
              intro r hr
              cases hcx : s1.cache x with
              | some u =>
                  rw [readOutside_cached x s1 u hcx, support_pure, Set.mem_singleton_iff] at hr
                  subst hr
                  exact wsumU_mono_state K hFsub (le_self_add.trans hCC) hrec1 hlat1 hcw1
              | none =>
                  rw [readOutside_fresh x s1 hcx, support_map] at hr
                  obtain ⟨u, _, rfl⟩ := hr
                  have hi := initial_none_of_fresh K.initial s hinv.prepared x (hcx1 ▸ hcx)
                  exact wsumU_mono_state K hFsub (le_self_add.trans hCC) hrec1 hlat1
                    (fun f => (K.cw_store_other u hcx hi (hnotF f)).trans (hcw1 f))
            calc _ ≤ ∑' r, Pr{let z ← readOutside x s1}[z = r] *
                  wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
                  refine tsum_le_tsum fun r => ?_
                  by_cases hr : r ∈ support (readOutside x s1)
                  · exact mul_le_mul_right (hpt1 r hr) _
                  · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
              _ = _ := by rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
          cases hk : s.known (Address.chain lay tree leaf ci st).inputCoordinate with
          | none =>
              simp_rw [hk]
              refine (hstep_le (s.record ((Address.chain lay tree leaf ci st).inputCoordinate, v))
                (fun f => K.cw_congr1 f (fun _ => Iff.rfl) rfl)
                (fun f => by simp only [Ctx.Recd, DebtState.record, List.mem_cons, hnf_g f, false_or])
                (fun f g => by unfold Later; simp only [DebtState.record, older_cons, hnf_g g, false_and, or_false])
                rfl).trans le_self_add
          | some w =>
              simp_rw [hk]
              by_cases hveq : v = w
              · simp_rw [ite_eq_left hveq]
                exact (hsample_step (Address.chain lay tree leaf ci st)).trans le_self_add
              · simp_rw [ite_eq_right hveq]
                exact (hstep_le s (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) rfl).trans le_self_add
      | fleaf index κ leaf =>
          set f0 : FIn := ⟨index, κ, leaf, v⟩ with hf0
          have hx_f0 : x = f0.input K.p := hx_eq
          cases hk : s.known f0.inC with
          | some w =>
              have hk' : s.known (Address.fleaf index κ leaf).inputCoordinate = some w := hk
              simp_rw [hk']
              by_cases hveq : v = w
              · simp_rw [ite_eq_left hveq]
                exact (hsample_step (Address.fleaf index κ leaf)).trans le_self_add
              · simp_rw [ite_eq_right hveq]
                cases hcx : s.cache x with
                | some u =>
                    rw [readOutside_cached x s u hcx, OracleComp.tsum_prEvent_pure_mul]
                    exact (wsumU_mono_state K hFsub (le_self_add.trans hCC) (fun _ => Iff.rfl)
                      (fun _ _ => Iff.rfl) (fun _ => rfl)).trans le_self_add
                | none =>
                    have hnrec : ¬Ctx.Recd s f0 := fun hrec => hgcF f0 hrec (by rw [← hx_f0, hcx])
                    have hi := initial_none_of_fresh K.initial s hinv.prepared x hcx
                    rw [readOutside_fresh x s hcx, OracleComp.tsum_prEvent_map_mul]
                    have hpt_u : ∀ u, wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' (s.store x u) f)) f)
                          (s.store x u) ≤
                        wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := fun u => by
                      have hcw_ne : ∀ f, f ≠ f0 → K.cw (s.store x u) f = K.cw s f := fun f hne =>
                        K.cw_store_other u hcx hi fun e => hne (fleaf_inj (hx_f0.symm.trans e)).symm
                      have hplw : ∀ f, plwU K F_arm' (s.store x u) f ≤ plwU K F_arm s f := fun f => by
                        unfold plwU; refine Finset.sum_le_sum fun g _ => ?_
                        have hlat : Later (s.store x u) f g ↔ Later s f g := Iff.rfl
                        simp only [hlat]
                        by_cases hgf : g = f0
                        · subst hgf
                          have hnl : ¬Later s f f0 := fun hl => hnrec (Later.recd hl).2
                          simp [hnl]
                        · rw [hcw_ne g hgf]
                          by_cases h1 : g ∉ F_arm' ∧ f.Rel g ∧ Later s f g
                          · rw [ite_eq_left h1, ite_eq_left ⟨fun hm => h1.1 (hFsub hm), h1.2⟩]
                          · rw [ite_eq_right h1]; exact bot_le
                      unfold wsumU Ctx.wsum
                      refine Finset.sum_le_sum fun f _ => ?_
                      dsimp only
                      have hrec : Ctx.Recd (s.store x u) f ↔ Ctx.Recd s f := Iff.rfl
                      simp only [hrec]
                      by_cases hff : f = f0
                      · subst hff; simp [hnrec]
                      · rw [hcw_ne f hff]
                        by_cases hr0 : Ctx.Recd s f
                        · rw [ite_eq_left hr0, ite_eq_left hr0]
                          by_cases hf1 : f ∈ F_arm'
                          · rw [ite_eq_left hf1, zero_mul]; exact bot_le
                          · rw [ite_eq_right hf1, ite_eq_right (fun hm => hf1 (hFsub hm))]
                            exact mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl
                              (add_le_add (le_self_add.trans hCC) (hplw f))) f) _
                        · rw [ite_eq_right hr0, ite_eq_right hr0]
                    calc _ ≤ ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                          wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s :=
                          tsum_le_tsum fun u => mul_le_mul_right (hpt_u u) _
                      _ = wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
                          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
                      _ ≤ _ := le_self_add
          | none =>
              have hk' : s.known (Address.fleaf index κ leaf).inputCoordinate = none := hk
              simp_rw [hk']
              set s1 := s.record (f0.inC, f0.v) with hs1
              have hnotSettled_f0 : ¬Settled R f0 := fun hS => hrinv f0.inC hS hk
              cases hcx : s.cache x with
              | some u =>
                  change ∑' r, Pr{let z ← readOutside x s1}[z = r] *
                      wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤ _
                  rw [readOutside_cached x s1 u (show s1.cache x = some u from hcx), OracleComp.tsum_prEvent_pure_mul]
                  refine le_trans ?_ le_self_add
                  have hcw_eq : ∀ f, K.cw s1 f = K.cw s f := fun f => K.cw_congr1 f (fun _ => Iff.rfl) rfl
                  have hcw_f0_or : K.cw s f0 = 0 ∨ Ctx.Recd s f0 := by
                    by_cases hi : K.initial x = none
                    · right
                      have hfr : K.Fr s x u := ⟨hcx, hi⟩
                      exact hinv.guessed x u (Address.fleaf index κ leaf, v) hfr
                        ((parse_some_iff K.p (candidateActive) x _).2 ⟨hx_eq, trivial⟩) hk
                    · left
                      apply K.cw_of_not_fe
                      rintro ⟨w, hw1, hw2⟩
                      rw [← hx_f0] at hw2; exact hi hw2
                  have hplw : ∀ f, plwU K F_arm' s1 f ≤ plwU K F_arm s f := fun f => by
                    unfold plwU; refine Finset.sum_le_sum fun g _ => ?_
                    rw [hcw_eq g]
                    by_cases hg : g = f0
                    · subst hg
                      rcases hcw_f0_or with h0 | hrec0
                      · rw [h0]; simp
                      · have hlat : Later s1 f f0 ↔ Later s f f0 := by
                          unfold Later; rw [hs1, DebtState.record, older_cons]
                          have hmem0 : (f0.inC, f0.v) ∈ s.guesses := hrec0
                          simp [hmem0]
                        simp only [hlat]
                        by_cases h1 : f0 ∉ F_arm' ∧ f.Rel f0 ∧ Later s f f0
                        · rw [ite_eq_left h1, ite_eq_left ⟨fun hm => h1.1 (hFsub hm), h1.2⟩]
                        · rw [ite_eq_right h1]; exact bot_le
                    · have hne : (f0.inC, f0.v) ≠ (g.inC, g.v) := fun e => hg (FIn.key_inj e).symm
                      have hlat : Later s1 f g ↔ Later s f g := by
                        unfold Later; rw [hs1, DebtState.record, older_cons]
                        simp [hne.symm]
                      simp only [hlat]
                      by_cases h1 : g ∉ F_arm' ∧ f.Rel g ∧ Later s f g
                      · rw [ite_eq_left h1, ite_eq_left ⟨fun hm => h1.1 (hFsub hm), h1.2⟩]
                      · rw [ite_eq_right h1]; exact bot_le
                  unfold wsumU Ctx.wsum
                  refine Finset.sum_le_sum fun f _ => ?_
                  dsimp only
                  rw [hcw_eq f]
                  by_cases hf : f = f0
                  · subst hf
                    rcases hcw_f0_or with h0 | hrec0
                    · simp [h0]
                    · have hrec1 : Ctx.Recd s1 f0 := List.mem_cons_self ..
                      rw [ite_eq_left hrec1, ite_eq_left hrec0]
                      by_cases hf1 : f0 ∈ F_arm'
                      · rw [ite_eq_left hf1, zero_mul]; exact bot_le
                      · rw [ite_eq_right hf1, ite_eq_right (fun hm => hf1 (hFsub hm))]
                        exact mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl
                          (add_le_add (le_self_add.trans hCC) (hplw f0))) f0) _
                  · have hne : (f.inC, f.v) ≠ (f0.inC, f0.v) := fun e => hf (FIn.key_inj e)
                    have hrec1 : Ctx.Recd s1 f ↔ Ctx.Recd s f := by
                      simp only [Ctx.Recd, hs1, DebtState.record, List.mem_cons, hne, false_or]
                    simp only [hrec1]
                    by_cases hr0 : Ctx.Recd s f
                    · rw [ite_eq_left hr0, ite_eq_left hr0]
                      by_cases hf1 : f ∈ F_arm'
                      · rw [ite_eq_left hf1, zero_mul]; exact bot_le
                      · rw [ite_eq_right hf1, ite_eq_right (fun hm => hf1 (hFsub hm))]
                        exact mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl
                          (add_le_add (le_self_add.trans hCC) (hplw f))) f) _
                    · rw [ite_eq_right hr0, ite_eq_right hr0]
              | none =>
                  have hFreshF : ∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none :=
                    ⟨f0, hx_f0, hcx, hk⟩
                  have hF_arm'_eq : F_arm' = if armNow then insert f0 F_arm else F_arm := by
                    dsimp only [F_arm']
                    cases armNow
                    · rfl
                    · simp only [↓reduceIte, dite_eq_left hFreshF]
                      rw [fleaf_inj (hFreshF.choose_spec.1.symm.trans hx_f0)]
                  have hnrec : ¬Ctx.Recd s f0 := fun hrec => hgcF f0 hrec (by rw [← hx_f0, hcx])
                  have hi := initial_none_of_fresh K.initial s hinv.prepared x hcx
                  change ∑' r, Pr{let z ← readOutside x s1}[z = r] *
                      wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' r.2 f)) f) r.2 ≤ _
                  rw [readOutside_fresh x s1 (show s1.cache x = none from hcx), OracleComp.tsum_prEvent_map_mul]
                  have hcw_ne : ∀ u f, f ≠ f0 → K.cw (s1.store x u) f = K.cw s f := fun u f hne => by
                    rw [K.cw_store_other u (show s1.cache x = none from hcx) hi
                      (fun e => hne (fleaf_inj (hx_f0.symm.trans e)).symm)]
                    exact K.cw_congr1 f (fun _ => Iff.rfl) rfl
                  have hcw_f0 : ∀ u, K.cw (s1.store x u) f0 = Ctx.cwNew s f0 (truncateHash u) := fun u => by
                    rw [K.cw_store_new u (show s1.cache x = none from hcx) hi hx_f0]; rfl
                  have hrec_ne : ∀ u f, f ≠ f0 → (Ctx.Recd (s1.store x u) f ↔ Ctx.Recd s f) := fun u f hne => by
                    have hkey : (f.inC, f.v) ≠ (f0.inC, f0.v) := fun e => hne (FIn.key_inj e)
                    simp only [Ctx.Recd, DebtState.store, hs1, DebtState.record, List.mem_cons, hkey, false_or]
                  have hplw_f0 : ∀ u, plwU K F_arm' (s1.store x u) f0 = 0 := fun u => by
                    unfold plwU
                    refine Finset.sum_eq_zero fun g _ => ?_
                    have hnl : ¬Later (s1.store x u) f0 g := by
                      unfold Later; change ¬Older ((f0.inC, f0.v) :: s.guesses) (f0.inC, f0.v) (g.inC, g.v)
                      rw [older_cons]
                      rintro (h | ⟨-, -, hm⟩)
                      · exact hnrec (Older.mem h).1
                      · exact hnrec hm
                    simp [hnl]
                  have hplw_ne : ∀ u f, f ≠ f0 →
                      plwU K F_arm' (s1.store x u) f ≤
                        plwU K F_arm s f + (if f0 ∉ F_arm' then Ctx.cwNew s f0 (truncateHash u) else 0) := fun u f hne => by
                    unfold plwU
                    rw [Fintype.sum_eq_add_sum_compl f0, Fintype.sum_eq_add_sum_compl f0
                      (f := fun g => if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then K.cw s g else 0)]
                    rw [add_comm]
                    have h0s : (if f0 ∉ F_arm ∧ f.Rel f0 ∧ Later s f f0 then K.cw s f0 else 0) = 0 := by
                      have hnl : ¬Later s f f0 := fun hl => hnrec (Later.recd hl).2
                      simp [hnl]
                    rw [h0s, zero_add]
                    refine add_le_add ?_ ?_
                    · refine Finset.sum_le_sum fun g hg => ?_
                      have hgn : g ≠ f0 := by simpa using hg
                      have hkey : (f0.inC, f0.v) ≠ (g.inC, g.v) := fun e => hgn (FIn.key_inj e).symm
                      have hlat : Later (s1.store x u) f g ↔ Later s f g := by
                        unfold Later; change Older ((f0.inC, f0.v) :: s.guesses) _ _ ↔ _
                        rw [older_cons]; simp [hkey.symm]
                      simp only [hlat, hcw_ne u g hgn]
                      by_cases h1 : g ∉ F_arm' ∧ f.Rel g ∧ Later s f g
                      · rw [ite_eq_left h1, ite_eq_left ⟨fun hm => h1.1 (hFsub hm), h1.2⟩]
                      · rw [ite_eq_right h1]; exact bot_le
                    · rw [hcw_f0 u]
                      by_cases h1 : f0 ∉ F_arm' ∧ f.Rel f0 ∧ Later (s1.store x u) f f0
                      · rw [ite_eq_left h1, ite_eq_left h1.1]
                      · rw [ite_eq_right h1]; exact bot_le
                  have hsplit_u : ∀ u, wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' (s1.store x u) f)) f)
                        (s1.store x u) ≤
                      (if f0 ∈ F_arm' then 0 else gU P L d R (min 1 C') f0 * Ctx.cwNew s f0 (truncateHash u)) +
                      ∑ f ∈ ({f0}ᶜ : Finset FIn), if Ctx.Recd s f then
                        (if f ∈ F_arm then 0 else
                          gU P L d R (min 1 (C' + plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u))) f) * K.cw s f else 0 := fun u => by
                    unfold wsumU Ctx.wsum
                    rw [Fintype.sum_eq_add_sum_compl f0]
                    refine add_le_add ?_ (Finset.sum_le_sum fun f hf => ?_)
                    · dsimp only
                      have hrec0 : Ctx.Recd (s1.store x u) f0 := List.mem_cons_self ..
                      rw [ite_eq_left hrec0, hplw_f0 u, add_zero, hcw_f0 u]
                      split_ifs <;> simp
                    · dsimp only
                      have hne : f ≠ f0 := by simpa using hf
                      rw [hrec_ne u f hne, hcw_ne u f hne]
                      by_cases hr0 : Ctx.Recd s f
                      · rw [ite_eq_left hr0, ite_eq_left hr0]
                        by_cases hf1 : f ∈ F_arm'
                        · rw [ite_eq_left hf1, zero_mul]; exact bot_le
                        · rw [ite_eq_right hf1, ite_eq_right (fun hm => hf1 (hFsub hm))]
                          refine mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl ?_) f) _
                          calc C' + plwU K F_arm' (s1.store x u) f
                              ≤ C' + (plwU K F_arm s f + (if f0 ∉ F_arm' then Ctx.cwNew s f0 (truncateHash u) else 0)) :=
                                add_le_add le_rfl (hplw_ne u f hne)
                            _ ≤ C' + (plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u)) :=
                                add_le_add le_rfl (add_le_add le_rfl (by split_ifs <;> simp))
                            _ = _ := by ring
                      · rw [ite_eq_right hr0, ite_eq_right hr0]
                  have hmean_cw : (∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                      Ctx.cwNew s f0 (truncateHash u)) = ν := by
                    rw [mean_trunc (fun t => Ctx.cwNew s f0 t)]
                    have := Ctx.meanD_cwNew s f0 1
                    simpa using this
                  have hmean_f : ∀ f : FIn,
                      (∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                        gU P L d R (min 1 (C' + plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u))) f) ≤
                      gU P L d R (min 1 (Cb + plwU K F_arm s f)) f := fun f => by
                    unfold gU
                    split_ifs with hset
                    · rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
                    · refine (tsum_min_leF _ _).trans (min_le_min le_rfl ?_)
                      simp_rw [mul_add]; rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                        OracleComp.tsum_prEvent_eq_one, one_mul, one_mul, hmean_cw]
                      calc C' + plwU K F_arm s f + ν = (C' + ν) + plwU K F_arm s f := by ring
                        _ ≤ Cb + plwU K F_arm s f := add_le_add hCC le_rfl
                  have hmean_f0 : (∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                        (if f0 ∈ F_arm' then 0 else gU P L d R (min 1 C') f0 * Ctx.cwNew s f0 (truncateHash u))) ≤
                      if armNow = false ∧ ∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none then
                        ν * min 1 C' else 0 := by
                    cases harm : armNow with
                    | true =>
                        have hf0_in : f0 ∈ F_arm' := by rw [hF_arm'_eq, harm]; simp
                        simp only [hf0_in, ite_true, mul_zero, tsum_zero]; exact bot_le
                    | false =>
                        simp only [harm, hFreshF, and_self, ite_true]
                        have hnn : ¬NearAny (unsignedPV L P) d := hnotNear harm hFreshF
                        have hnset : ¬SettledU f0 P L d R := fun h => h.elim hnotSettled_f0 fun hna =>
                          hnn (nearAtAny_imp_nearAny hna)
                        by_cases hf0_in : f0 ∈ F_arm'
                        · simp only [hf0_in, ite_true, mul_zero, tsum_zero]; exact bot_le
                        · simp only [hf0_in, ite_false]
                          unfold gU; rw [ite_eq_right hnset]
                          have hrew : ∀ u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                              (min 1 C' * Ctx.cwNew s f0 (truncateHash u)) =
                              min 1 C' * (Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                                Ctx.cwNew s f0 (truncateHash u)) := fun u => by ring
                          simp_rw [hrew]
                          rw [ENNReal.tsum_mul_left, hmean_cw, mul_comm]
                  calc ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                        wsumU K F_arm' (fun f => gU P L d R (min 1 (C' + plwU K F_arm' (s1.store x u) f)) f)
                          (s1.store x u)
                      ≤ (∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                          (if f0 ∈ F_arm' then 0 else gU P L d R (min 1 C') f0 * Ctx.cwNew s f0 (truncateHash u))) +
                        ∑ f ∈ ({f0}ᶜ : Finset FIn), ∑' u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                          (if Ctx.Recd s f then (if f ∈ F_arm then 0 else
                            gU P L d R (min 1 (C' + plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u))) f) * K.cw s f
                          else 0) := by
                        refine (tsum_le_tsum fun u => mul_le_mul_right (hsplit_u u) _).trans ?_
                        simp_rw [mul_add]; rw [tsum_add]
                        refine add_le_add le_rfl ?_
                        simp_rw [Finset.mul_sum]
                        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
                    _ ≤ (if armNow = false ∧ ∃ f : FIn, x = f.input K.p ∧ s.cache x = none ∧ s.known f.inC = none then
                          ν * min 1 C' else 0) +
                        wsumU K F_arm (fun f => gU P L d R (min 1 (Cb + plwU K F_arm s f)) f) s := by
                        refine add_le_add hmean_f0 ?_
                        unfold wsumU Ctx.wsum
                        rw [Fintype.sum_eq_add_sum_compl f0, ite_eq_right hnrec, zero_add]
                        refine Finset.sum_le_sum fun f _ => ?_
                        dsimp only
                        by_cases hrf : Ctx.Recd s f
                        · simp_rw [ite_eq_left hrf]
                          by_cases hfa : f ∈ F_arm
                          · simp_rw [ite_eq_left hfa, zero_mul, mul_zero, tsum_zero]; exact le_rfl
                          · simp_rw [ite_eq_right hfa]
                            have hrew : ∀ u, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                                (gU P L d R (min 1 (C' + plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u))) f * K.cw s f) =
                                (Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = u] *
                                  gU P L d R (min 1 (C' + plwU K F_arm s f + Ctx.cwNew s f0 (truncateHash u))) f) * K.cw s f :=
                              fun u => by ring
                            simp_rw [hrew]; rw [ENNReal.tsum_mul_right]
                            exact mul_le_mul_left (hmean_f f) _
                        · simp_rw [ite_eq_right hrf, mul_zero, tsum_zero]; exact le_rfl
                    _ = _ := by rw [add_comm, hCb]; simp only [hcx]; rfl

/-- One contact through a signing call with `SettledU`, `OpensIdxS`, and failed-sign `freshNewWeight`! -/
theorem sign_contactU (K : Ctx) (data : PublicData) (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (_hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)
    {m : Message} {budget : ℕ} {s : State} {P : List PV} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate}
    (hprep : Prepared K.initial s) (hP : PInv K.p data s (P.map Prod.fst))
    (hparse : ∀ p call, model.Plain (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (f : FIn) (Cd : ℝ≥0∞) (Z : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞) :
    ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        (match o1.1.1 with
         | none => 0
         | some r => K.cw o1.2 f *
             gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
               (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (min 1 (Cd + Z o1)) f) ≤
      K.cw s f * gU P L d R (min 1 (idxRate + failMass Fail + offMass K.p data s m + Cd +
        ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] * Z o1)) f := by
  set run := interp K.tg K.initial model (signCostSource K.p data m) budget s with hrun
  set nm : ℝ≥0∞ := offMass K.p data s m with hnm
  have hfacts := fun o1 (ho1 : o1 ∈ support run) => sign_step_facts (R := R) hMp hMo o1 ho1 f
  obtain ⟨hmean, hopenF⟩ := sign_cw_mean (m := m) (R := R) hMp hMo f
  have hmass : ∑' o1, Pr{let x ← run}[x = o1] = 1 := HiddenDebt.interp_mass _ _ _ _ _ _
  have hcap_cw : ∑' o1, Pr{let x ← run}[x = o1] *
      (match o1.1.1 with
       | none => 0
       | some r => K.cw o1.2 f *
           gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
             (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (min 1 (Cd + Z o1)) f) ≤ K.cw s f := by
    refine le_trans (tsum_le_tsum fun o1 => mul_le_mul_right ?_ _) hmean
    cases o1.1.1 with
    | none => exact bot_le
    | some r => exact mul_le_of_le_one_right' (gU_le_one _ _ _ _ (min_le_left _ _) f)
  by_cases hS : SettledU f P L d R
  · unfold gU; rw [ite_eq_left hS, mul_one]; exact hcap_cw
  unfold gU; rw [ite_eq_right hS]
  rw [mul_min_ennreal, mul_one]
  refine le_min hcap_cw ?_
  have hopenIdx : ∑' o1, Pr{let x ← run}[x = o1] *
      ((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f) ≤
      K.cw s f * ∑' o1, Pr{let x ← run}[x = o1] *
        (if OpensIdxS K.p data m f.index o1 then 1 else 0) := by
    have hpt : ∀ o1 ∈ support run,
        (if OpensIdxS K.p data m f.index o1 then (1 : ℝ≥0∞) else 0) * K.cw o1.2 f =
        (if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f +
        (if OpensIdxS K.p data m f.index o1 ∧ ¬OpensF f o1.1.2.1 then 1 else 0) * K.cw s f := fun o1 ho1 => by
      by_cases hO : OpensF f o1.1.2.1
      · simp [hO, opensF_imp_opensIdxS K.p data m f o1 hO]
      · rw [ite_eq_right hO, zero_mul, zero_add, (hfacts o1 ho1).2.2.1 hO]
        simp [hO]
    calc ∑' o1, Pr{let x ← run}[x = o1] * ((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f)
        = ∑' o1, Pr{let x ← run}[x = o1] *
            ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f +
             (if OpensIdxS K.p data m f.index o1 ∧ ¬OpensF f o1.1.2.1 then 1 else 0) * K.cw s f) := by
          refine tsum_congr fun o1 => ?_
          by_cases ho1 : o1 ∈ support run
          · rw [hpt o1 ho1]
          · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
      _ = (∑' o1, Pr{let x ← run}[x = o1] * ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f)) +
          K.cw s f * (∑' o1, Pr{let x ← run}[x = o1] *
            (if OpensIdxS K.p data m f.index o1 ∧ ¬OpensF f o1.1.2.1 then 1 else 0)) := by
          simp_rw [mul_add]; rw [tsum_add]; congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
      _ ≤ K.cw s f * (∑' o1, Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 1 else 0)) +
          K.cw s f * (∑' o1, Pr{let x ← run}[x = o1] *
            (if OpensIdxS K.p data m f.index o1 ∧ ¬OpensF f o1.1.2.1 then 1 else 0)) :=
          add_le_add hopenF le_rfl
      _ = K.cw s f * ∑' o1, Pr{let x ← run}[x = o1] * (if OpensIdxS K.p data m f.index o1 then 1 else 0) := by
          rw [← mul_add, ← tsum_add]; congr 1
          refine tsum_congr fun o1 => ?_
          by_cases hO : OpensF f o1.1.2.1
          · simp [hO, opensF_imp_opensIdxS K.p data m f o1 hO]
          · by_cases hI : OpensIdxS K.p data m f.index o1 <;> simp [hO, hI]
  have hkind : ∀ p call, K.tg.kind (pblk K.p data p call) = .none := fun p call =>
    hmsg _ (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hpi : PairInv K.p data m s := pairInv_of_pinv hP m
  have hPO : ∑' o1, Pr{let x ← run}[x = o1] * (if OpensIdxS K.p data m f.index o1 then 1 else 0) ≤ idxRate + nm :=
    (reveal_idx_le_all K.tg K.initial model K.p data m hparse hkind hpi budget f.index).trans
      (add_le_add le_rfl (hitMass_le_offMass s m))
  set FN : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ :=
    freshNewWeight K.p data m s (fun v => if v.1 ∈ Fail then 1 else 0) with hFNdef
  have hFN_mean : ∑' o1, Pr{let x ← run}[x = o1] * FN o1 ≤ failMass Fail :=
    fresh_expectO K.tg K.initial model (fun ρ call => hparse (m, ρ) call) (fun ρ call => hkind (m, ρ) call) hpi _ budget
  set PO := ∑' o1, Pr{let x ← run}[x = o1] * (if OpensIdxS K.p data m f.index o1 then 1 else 0) with hPOdef
  set PN := ∑' o1, Pr{let x ← run}[x = o1] * (if OpensIdxS K.p data m f.index o1 then 0 else 1) with hPNdef
  set EZ := ∑' o1, Pr{let x ← run}[x = o1] * Z o1 with hEZ
  have hsum1 : PO + PN = 1 := by
    rw [hPOdef, hPNdef, ← tsum_add, ← hmass]
    refine tsum_congr fun o1 => ?_
    split_ifs <;> simp only [OracleComp.tsum_prEvent_eq_one, mul_one, mul_zero, add_zero, zero_add]
  -- Pointwise bound on each o1 ∈ support run:
  have hpt : ∀ o1 ∈ support run,
      (match o1.1.1 with
       | none => 0
       | some r => K.cw o1.2 f *
           gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
             (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (min 1 (Cd + Z o1)) f) ≤
        ((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f) +
          K.cw s f * (FN o1 + (if OpensIdxS K.p data m f.index o1 then 0 else 1) * Cd + Z o1) := by
    intro o1 ho1
    obtain ⟨-, -, hsame, hset⟩ := hfacts o1 ho1
    cases hres : o1.1.1 with
    | none => exact bot_le
    | some r =>
        dsimp only
        by_cases hI : OpensIdxS K.p data m f.index o1
        · rw [ite_eq_left hI, ite_eq_left hI, one_mul, zero_mul, add_zero]
          exact le_trans (mul_le_of_le_one_right' (gU_le_one _ _ _ _ (min_le_left _ _) f)) le_self_add
        · rw [ite_eq_right hI, ite_eq_right hI, zero_mul, zero_add, one_mul]
          have hnoF : ¬OpensF f o1.1.2.1 := fun h => hI (opensF_imp_opensIdxS K.p data m f o1 h)
          rw [hsame hnoF]
          by_cases hset' : SettledU f (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
              (discAfter K.p data m s d o1) (R ++ o1.1.2.1)
          · have hFN1 : 1 ≤ FN o1 := by
              have hpost := source_post K.tg K.initial model K.p data m (fun ρ call => hparse (m, ρ) call)
                Fail hfail budget s hprep o1 ho1 r hres
              have hshape := sign_shape K.p data Fail m hpost o1 rfl hres
              rcases hset' with hs | ⟨pv, hpv, hna⟩
              · exact absurd (hset hs fun h => hS (Or.inl h)) hnoF
              · unfold unsignedPV at hpv
                rw [List.filter_append] at hpv
                rcases List.mem_append.1 hpv with hnew | hold
                · have hmem_new : pv ∈ newPairsPV K.p data m s o1.2 := (List.mem_filter.1 hnew).1
                  have huns_pv : Unsigned (L ++ [⟨m, r⟩]) pv.1 := by simpa using (List.mem_filter.1 hnew).2
                  rcases hshape with ⟨hnp, _⟩ | ⟨ρ, u, hnp, _, h0, hl, hs0, _, hfl, hsig⟩ | ⟨_, _, _, hnp, _⟩
                  · unfold newPairsPV newPairs at hmem_new; rw [hnp] at hmem_new; simp at hmem_new
                  · have hlist : newPairs K.p data m s o1.2 = [(m, ρ)] := by
                      unfold newPairs; rw [hnp, Finset.toList_singleton]; rfl
                    unfold newPairsPV at hmem_new; rw [hlist] at hmem_new; simp only [List.map_cons, List.map_nil,
                      List.mem_singleton] at hmem_new
                    have hqeq : pv.1 = (m, ρ) := by rw [hmem_new]
                    rcases r with _ | sig
                    · have hv1 : (viewOf u).1 ∈ Fail := hfl rfl
                      have hge := freshNewWeight_ge hres hs0 h0 hl (fun v => if v.1 ∈ Fail then (1 : ℝ≥0∞) else 0)
                      rw [ite_eq_left hv1] at hge; exact hge
                    · exact absurd (by rw [hsig sig rfl, ← hqeq]; exact huns_pv) (not_unsigned_signed (m := m) (L := L) (sig := sig))
                  · unfold newPairsPV newPairs at hmem_new; rw [hnp] at hmem_new; simp at hmem_new
                · have hmemP : pv ∈ P := (List.mem_filter.1 hold).1
                  have hunsL : Unsigned L pv.1 := unsigned_of_append (by simpa using (List.mem_filter.1 hold).2)
                  rcases hshape with ⟨hnp, hpd⟩ | ⟨ρ, u, hnp, hpd, h0, hl, hs0, _, hfl, hsig⟩ | ⟨ρ, u, sig, hnp, hpd, hreq, hsig, _, h0⟩
                  · exfalso
                    have hd_eq : discAfter K.p data m s d o1 = d := by
                      unfold discAfter newPairs; rw [hnp, hpd]; simp
                    rw [hd_eq] at hna
                    exact hS (Or.inr ⟨pv, List.mem_filter.2 ⟨hmemP, by simpa using hunsL⟩, hna⟩)
                  · rcases r with _ | sig
                    · have hv1 : (viewOf u).1 ∈ Fail := hfl rfl
                      have hge := freshNewWeight_ge hres hs0 h0 hl (fun v => if v.1 ∈ Fail then (1 : ℝ≥0∞) else 0)
                      rw [ite_eq_left hv1] at hge; exact hge
                    · exfalso
                      have hne : (viewOf u).1 ≠ localIdx f.index := fun heq =>
                        hI (Or.inr ⟨sig, hres, u, by rw [hsig sig rfl]; exact h0, heq⟩)
                      have hd_eq : discAfter K.p data m s d o1 = d + {viewOf u} := by
                        unfold discAfter newPairs
                        rw [hnp, hpd, add_zero, Finset.toList_singleton]
                        simp only [List.map_cons, List.map_nil, Multiset.coe_singleton, pview_of_pcache (q := (m, ρ)) h0]
                      rw [hd_eq] at hna
                      have hna2 : NearAt f pv.2 d := nearAt_of_same_marks (marksAt_add_single_of_ne hne) hna
                      exact hS (Or.inr ⟨pv, List.mem_filter.2 ⟨hmemP, by simpa using hunsL⟩, hna2⟩)
                  · exfalso
                    have hne : (viewOf u).1 ≠ localIdx f.index := fun heq =>
                      hI (Or.inr ⟨sig, hres.trans (congrArg some hreq), u, by rw [hsig]; exact h0, heq⟩)
                    have hd_eq : discAfter K.p data m s d o1 = d + {viewOf u} := by
                      unfold discAfter newPairs; rw [hnp, hpd]; simp
                    rw [hd_eq] at hna
                    have hna2 : NearAt f pv.2 d := nearAt_of_same_marks (marksAt_add_single_of_ne hne) hna
                    exact hS (Or.inr ⟨pv, List.mem_filter.2 ⟨hmemP, by simpa using hunsL⟩, hna2⟩)
            unfold gU; rw [ite_eq_left hset']
            exact mul_le_mul_right (hFN1.trans (le_self_add.trans le_self_add)) _
          · unfold gU; rw [ite_eq_right hset']
            exact mul_le_mul_right ((min_le_right _ _).trans (by
              calc Cd + Z o1 ≤ (FN o1 + Cd) + Z o1 := add_le_add le_add_self le_rfl)) _
  calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] *
        (((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f) +
          K.cw s f * (FN o1 + (if OpensIdxS K.p data m f.index o1 then 0 else 1) * Cd + Z o1)) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support run
        · exact mul_le_mul_right (hpt o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = (∑' o1, Pr{let x ← run}[x = o1] * ((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f)) +
        K.cw s f * ((∑' o1, Pr{let x ← run}[x = o1] * FN o1) + PN * Cd + EZ) := by
        have hrew : ∀ o1, Pr{let x ← run}[x = o1] *
            (((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f) +
              K.cw s f * (FN o1 + (if OpensIdxS K.p data m f.index o1 then 0 else 1) * Cd + Z o1)) =
            Pr{let x ← run}[x = o1] * ((if OpensIdxS K.p data m f.index o1 then 1 else 0) * K.cw o1.2 f) +
            (K.cw s f * (Pr{let x ← run}[x = o1] * FN o1) +
             K.cw s f * Cd * (Pr{let x ← run}[x = o1] * (if OpensIdxS K.p data m f.index o1 then 0 else 1)) +
             K.cw s f * (Pr{let x ← run}[x = o1] * Z o1)) := fun o1 => by ring
        simp_rw [hrew]
        rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ← hPNdef, ← hEZ]
        ring
    _ ≤ K.cw s f * PO + K.cw s f * (failMass Fail + PN * Cd + EZ) :=
        add_le_add hopenIdx (mul_le_mul_right (add_le_add (add_le_add hFN_mean le_rfl) le_rfl) _)
    _ = K.cw s f * (PO + failMass Fail + PN * Cd + EZ) := by ring
    _ ≤ K.cw s f * (PO + failMass Fail + 1 * Cd + EZ) := by
        gcongr; rw [← hsum1]; exact le_add_self
    _ ≤ K.cw s f * (idxRate + failMass Fail + nm + Cd + EZ) := by
        rw [one_mul]
        calc K.cw s f * (PO + failMass Fail + Cd + EZ)
            ≤ K.cw s f * ((idxRate + nm) + failMass Fail + Cd + EZ) := by gcongr
          _ = _ := by ring

/-- `psiU` is a zero-payment supermartingale through a signing call on a live message! -/
theorem psiU_sign (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)
    (hparse : ∀ p call, model.Plain (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : wbar ≤ 1)
    {budget y : ℕ} {s : State} {F_arm : Set FIn} {P : List PV} {Ms : List Message}
    {L : QueryLog SigningSpec} {d : Multiset View} {R : List Coordinate}
    (hprep : Prepared K.initial s) (hP : PInv K.p data s (P.map Prod.fst))
    (hM : MInv K.p data s Ms)
    (m : Message) (hm : MsgLive L m) :
    ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        (match o1.1.1 with
         | none => 0
         | some r => psiU K data wbar Fail o1.2 F_arm (newPairsPV K.p data m s o1.2 ++ P)
             (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) ≤
      psiU K data wbar Fail s F_arm P Ms L d R y := by
  set run := interp K.tg K.initial model (signCostSource K.p data m) budget s with hrun
  by_cases hL : signatureLimit < L.length
  · have hL' : ∀ r : Option Signature, signatureLimit < (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length := fun r => by simp; omega
    have h0 : ∀ o1 : Run HashInput Coordinate (Option Signature) × State, (match o1.1.1 with
        | none => (0 : ℝ≥0∞)
        | some r => psiU K data wbar Fail o1.2 F_arm (newPairsPV K.p data m s o1.2 ++ P)
            (addMsg Ms m) (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]) (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) = 0 := fun o1 => by
      cases o1.1.1 with
      | none => rfl
      | some r => dsimp only; unfold psiU; rw [ite_eq_left (hL' r)]
    simp_rw [h0, mul_zero, tsum_zero]; exact bot_le
  by_cases hL1 : signatureLimit < L.length + 1
  · have hL' : ∀ r : Option Signature, signatureLimit < (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length := fun r => by simp; omega
    have h0 : ∀ o1 : Run HashInput Coordinate (Option Signature) × State, (match o1.1.1 with
        | none => (0 : ℝ≥0∞)
        | some r => psiU K data wbar Fail o1.2 F_arm (newPairsPV K.p data m s o1.2 ++ P)
            (addMsg Ms m) (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]) (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) = 0 := fun o1 => by
      cases o1.1.1 with
      | none => rfl
      | some r => dsimp only; unfold psiU; rw [ite_eq_left (hL' r)]
    simp_rw [h0, mul_zero, tsum_zero]; exact bot_le
  have hLlen : L.length + 1 ≤ signatureLimit := Nat.le_of_not_lt hL1
  have hkind : ∀ p call, K.tg.kind (pblk K.p data p call) = .none := fun p call =>
    hmsg _ (msgInput_digestInput K.p data.root p.1 p.2 call)
  have havoid := avoids_source_fleaf K.p K.p data m
  have hrecd : ∀ o1 ∈ support run, ∀ f, Ctx.Recd o1.2 f → Ctx.Recd s f := fun o1 ho1 f hf =>
    interp_recd_avoid K model hMp hMi (signCostSource K.p data m) havoid budget s o1 ho1 f hf
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  set Cd : ℝ≥0∞ := (n : ℝ≥0∞) * (idxRate + failMass Fail) +
    (((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum + (y : ℝ≥0∞) * rateS) +
    ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) +
    (y : ℝ≥0∞) * ν with hCd
  set NF : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
      creations Finset.univ landing (fun J => upperO K.p data wbar m s n d (excessW witnessNearU 0)
        (restMsgs m L Ms) (fun _ => False) o1 J) y []) with hNF
  have hNF_mean : ∑' o1, Pr{let x ← run}[x = o1] * NF o1 ≤
      ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
        hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y) := by
    rw [hNF]
    have hrew : ∀ o1, Pr{let x ← run}[x = o1] * (((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
        creations Finset.univ landing (fun J => upperO K.p data wbar m s n d (excessW witnessNearU 0)
          (restMsgs m L Ms) (fun _ => False) o1 J) y [])) =
        (((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * (y : ℝ≥0∞)) * (Pr{let x ← run}[x = o1] *
          creations Finset.univ landing (fun J => upperO K.p data wbar m s n d (excessW witnessNearU 0)
            (restMsgs m L Ms) (fun _ => False) o1 J) y []) := fun _ => by ring
    simp_rw [hrew]
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    refine mul_le_mul_right ?_ _
    unfold hValueG
    rw [termO_eq_cons hm hM]
    exact term_expectO K.tg K.initial model (fun ρ call => hparse (m, ρ) call) (fun ρ call => hkind (m, ρ) call)
      (pairInv_of_pinv hP m) (excessW_props witnessNearU_props ENNReal.zero_ne_top) _ _ budget y
  have hplw_mean : ∀ f, ∑' o1, Pr{let x ← run}[x = o1] * plwU K F_arm o1.2 f ≤ plwU K F_arm s f := by
    intro f
    have hpt : ∀ o1 ∈ support run, plwU K F_arm o1.2 f ≤
        ∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then K.cw o1.2 g else 0 := fun o1 ho1 => by
      unfold plwU
      refine Finset.sum_le_sum fun g _ => ?_
      have hlat : Later o1.2 f g → Later s f g := fun h => by
        obtain ⟨pre, hpre⟩ := interp_guesses_suffix K.tg K.initial model _ budget s o1 ho1
        have hrecg : Ctx.Recd s g := hrecd o1 ho1 g (Later.recd h).2
        unfold Later at h ⊢
        rw [hpre] at h
        exact (older_append hrecg pre (f.inC, f.v)).1 h
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.1, hlat h1.2.2⟩ h2
      · exact bot_le
      · exact le_rfl
    calc ∑' o1, Pr{let x ← run}[x = o1] * plwU K F_arm o1.2 f
        ≤ ∑' o1, Pr{let x ← run}[x = o1] *
            (∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then K.cw o1.2 g else 0) := by
          refine tsum_le_tsum fun o1 => ?_
          by_cases ho1 : o1 ∈ support run
          · exact mul_le_mul_right (hpt o1 ho1) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
      _ = ∑ g : FIn, if g ∉ F_arm ∧ f.Rel g ∧ Later s f g then
            ∑' o1, Pr{let x ← run}[x = o1] * K.cw o1.2 g else 0 := by
          simp_rw [Finset.mul_sum]; rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs
          · rfl
          · simp only [mul_zero, tsum_zero]
      _ ≤ plwU K F_arm s f := by
          unfold plwU
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · exact (sign_cw_mean (m := m) (R := R) hMp hMo g).1
          · exact le_rfl
  unfold psiU
  rw [ite_eq_right hL]
  have hpt_o1 : ∀ o1 ∈ support run,
      (match o1.1.1 with
       | none => (0 : ℝ≥0∞)
       | some (r : Option Signature) => if signatureLimit < (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length then 0
           else wsumU K F_arm (fun f => gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)])
             (discAfter K.p data m s d o1) (R ++ o1.1.2.1)
             (coefU K data wbar Fail o1.2 F_arm (addMsg Ms m) (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)])
               (discAfter K.p data m s d o1) y f) f) o1.2) ≤
      ∑ f : FIn, if Ctx.Recd s f ∧ f ∉ F_arm then
        (match o1.1.1 with
         | none => (0 : ℝ≥0∞)
         | some (r : Option Signature) => K.cw o1.2 f *
             gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)])
               (discAfter K.p data m s d o1) (R ++ o1.1.2.1)
               (min 1 (Cd + (NF o1 + plwU K F_arm o1.2 f))) f)
      else 0 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none => simp
    | some r =>
        dsimp only
        have hLn : ¬signatureLimit < (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length := by simp; omega
        rw [ite_eq_right hLn]
        unfold wsumU Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hrec' : Ctx.Recd o1.2 f
        · have hrec : Ctx.Recd s f := hrecd o1 ho1 f hrec'
          rw [ite_eq_left hrec']
          dsimp only
          by_cases hfa : f ∈ F_arm
          · simp [hfa]
          · rw [ite_eq_right hfa, ite_eq_left ⟨hrec, hfa⟩, mul_comm (K.cw o1.2 f)]
            refine mul_le_mul_left (gU_mono _ _ _ _ (min_le_min le_rfl ?_) f) _
            unfold baseCoefU
            have hsig_eq : sigIdxRisk Fail (L ++ [⟨m, r⟩]) = (n : ℝ≥0∞) * (idxRate + failMass Fail) := by
              unfold sigIdxRisk; simp [hn]
            have hcoin_eq : coinRiskF K data o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) y =
                ((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum + (y : ℝ≥0∞) * rateS := by
              unfold coinRiskF; rw [offSum_after K.tg K.initial model m budget s Ms L o1 ho1 r]
            have hnear_le : nearFutRisk K data wbar Fail o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩])
                  (discAfter K.p data m s d o1) y ≤
                ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) + NF o1 := by
              unfold nearFutRisk potG coreG
              simp only [false_or, hLn, ite_false, List.map_nil, List.sum_nil, zero_add]
              have hlen_eq : signatureLimit - (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length = n := by simp [hn]
              rw [hlen_eq, hNF]
              have hpost := post_term_leO K.tg K.initial model K.p data wbar Fail m hw
                (excessW_props witnessNearU_props ENNReal.zero_ne_top) hparse (hfail m) budget s Ms L d hprep
                o1 ho1 r hres (fun _ => False) (fun _ _ _ h => h) n (k := y) (k' := y) le_rfl
              have hle1 : hValueG K.p data witnessNearU wbar 0 o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩])
                    (discAfter K.p data m s d o1) n y ≤
                  creations Finset.univ landing (fun J => upperO K.p data wbar m s n d (excessW witnessNearU 0)
                    (restMsgs m L Ms) (fun _ => False) o1 J) y [] := hpost
              calc ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                    ((y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩])
                      (discAfter K.p data m s d o1) n y + failMass Fail) + (n : ℝ≥0∞) * failMass Fail)
                  ≤ ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                    ((y : ℝ≥0∞) * (creations Finset.univ landing (fun J => upperO K.p data wbar m s n d
                      (excessW witnessNearU 0) (restMsgs m L Ms) (fun _ => False) o1 J) y [] + failMass Fail) +
                      (n : ℝ≥0∞) * failMass Fail) := by gcongr
                _ = _ := by ring
            rw [hsig_eq, hcoin_eq, hCd]
            calc _ ≤ (n : ℝ≥0∞) * (idxRate + failMass Fail) +
                  (((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum + (y : ℝ≥0∞) * rateS) +
                  (((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) +
                    NF o1) + (y : ℝ≥0∞) * ν + plwU K F_arm o1.2 f := by gcongr
              _ = _ := by ring
        · rw [ite_eq_right hrec']; exact bot_le
  calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] * ∑ f : FIn, if Ctx.Recd s f ∧ f ∉ F_arm then
        (match o1.1.1 with
         | none => 0
         | some r => K.cw o1.2 f *
             gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
               (discAfter K.p data m s d o1) (R ++ o1.1.2.1)
               (min 1 (Cd + (NF o1 + plwU K F_arm o1.2 f))) f)
      else 0 := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support run
        · exact mul_le_mul_right (hpt_o1 o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑ f : FIn, if Ctx.Recd s f ∧ f ∉ F_arm then
        ∑' o1, Pr{let x ← run}[x = o1] *
          (match o1.1.1 with
           | none => 0
           | some r => K.cw o1.2 f *
               gU (newPairsPV K.p data m s o1.2 ++ P) (L ++ [⟨m, r⟩])
                 (discAfter K.p data m s d o1) (R ++ o1.1.2.1)
                 (min 1 (Cd + (NF o1 + plwU K F_arm o1.2 f))) f)
      else 0 := by
        simp_rw [Finset.mul_sum]; rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs
        · rfl
        · simp only [mul_zero, tsum_zero]
    _ ≤ wsumU K F_arm (fun f => gU P L d R (coefU K data wbar Fail s F_arm Ms L d y f) f) s := by
        unfold wsumU Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hrf : Ctx.Recd s f
        · rw [ite_eq_left hrf]
          by_cases hfa : f ∈ F_arm
          · simp [hfa]
          · dsimp only
            rw [ite_eq_right hfa, ite_eq_left ⟨hrf, hfa⟩]
            refine (sign_contactU K data Fail model hMp hMi hMo hprep hP hparse hmsg (hfail m) f Cd
              (fun o1 => NF o1 + plwU K F_arm o1.2 f)).trans ?_
            rw [mul_comm (K.cw s f)]
            refine mul_le_mul_left (gU_mono P L d R (min_le_min le_rfl ?_) f) _
            have hZ_sum : (∑' o1, Pr{let x ← run}[x = o1] * (NF o1 + plwU K F_arm o1.2 f)) ≤
                ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
                  hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y) + plwU K F_arm s f := by
              simp_rw [mul_add]; rw [tsum_add]
              exact add_le_add hNF_mean (hplw_mean f)
            have hsig_split : (idxRate + failMass Fail) + (n : ℝ≥0∞) * (idxRate + failMass Fail) = sigIdxRisk Fail L := by
              unfold sigIdxRisk; rw [hn1]; push_cast; ring
            have hcoin_split : offMass K.p data s m +
                (((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum + (y : ℝ≥0∞) * rateS) =
                coinRiskF K data s Ms L y := by
              unfold coinRiskF; rw [offSum_split hM hm]; ring
            have hnear_eq : ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                  ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) +
                ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                  ((y : ℝ≥0∞) * hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y) ≤
                nearFutRisk K data wbar Fail s Ms L d y := by
              unfold nearFutRisk potG coreG
              simp only [false_or, hL, ite_false, List.map_nil, List.sum_nil, zero_add, hn1]
              rw [← mul_add]
              refine mul_le_mul_right ?_ _
              push_cast
              calc ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) +
                    (y : ℝ≥0∞) * hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y
                  = (y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y + failMass Fail) +
                      (n : ℝ≥0∞) * failMass Fail := by ring
                _ ≤ (y : ℝ≥0∞) * (hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y + failMass Fail) +
                      ((n : ℝ≥0∞) + 1) * failMass Fail := by gcongr; exact le_self_add
            unfold baseCoefU
            calc idxRate + failMass Fail + offMass K.p data s m + Cd +
                  ∑' o1, Pr{let x ← run}[x = o1] * (NF o1 + plwU K F_arm o1.2 f)
                ≤ idxRate + failMass Fail + offMass K.p data s m + Cd +
                  (((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
                    hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y) + plwU K F_arm s f) :=
                  add_le_add le_rfl hZ_sum
              _ = ((idxRate + failMass Fail) + (n : ℝ≥0∞) * (idxRate + failMass Fail)) +
                  (offMass K.p data s m + (((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum +
                    (y : ℝ≥0∞) * rateS)) +
                  (((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) * failMass Fail + (n : ℝ≥0∞) * failMass Fail) +
                    ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) *
                      hValueG K.p data witnessNearU wbar 0 s Ms L d (n + 1) y)) +
                  (y : ℝ≥0∞) * ν + plwU K F_arm s f := by rw [hCd]; ring
              _ ≤ sigIdxRisk Fail L + coinRiskF K data s Ms L y + nearFutRisk K data wbar Fail s Ms L d y +
                  (y : ℝ≥0∞) * ν + plwU K F_arm s f := by
                  rw [hsig_split, hcoin_split]; gcongr
        · simp [hrf]

end leanSphincs.Security.Unified
