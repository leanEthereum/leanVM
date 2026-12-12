module

public import LeanSphincs.Proof.SmallBudget.PairGuess
public import LeanSphincs.Proof.Own.Saturation
public import LeanSphincs.Proof.SmallBudget.Linear.ForsSteps

@[expose] public section

/-! The pair-guess bound at the adversary's own count. A pair row reads the values of the two leaves below a
FORS node of height 1. `ForsPaired`: an exposed leaf secret has its value exposed, and the two values of a pair
are exposed together. Every ordinary query keeps it, and so does a signing call that ends: the opening of a
tree reveals the secret of the leaf, its value and the value of the sibling leaf, with no hash query between
them. Under it a paid query raises the mean of the pair potential by at most `ν²`; the signer's queries and
reveals keep it. So the chance of `PairHit` at the end of the game of an adversary with at most `x` paid
queries is at most `x ν²`, for every interpreter budget. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView HiddenReveal ForsSigner
open PotentialA (ν)

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### Paired leaf values -/

/-- An exposed leaf secret has its value exposed, and the values of the two leaves of a pair are both exposed
or both hidden. -/
def ForsPaired (s : State) : Prop :=
  ∀ (i : Index) (κ : FTree) (l : FLeaf),
    (s.known (.fors i κ l 0) ≠ none → s.known (.fors i κ l 1) ≠ none) ∧
      (s.known (.fors i κ l 1) = none ↔ s.known (.fors i κ (sib l) 1) = none)

theorem forsPaired_of_known {s s' : State}
    (h : ∀ i κ l q, s'.known (.fors i κ l q) = none ↔ s.known (.fors i κ l q) = none) (hs : ForsPaired s) :
    ForsPaired s' := by
  intro i κ l
  obtain ⟨h1, h2⟩ := hs i κ l
  refine ⟨fun h0 h' => h1 (fun h'' => h0 ((h i κ l 0).2 h'')) ((h i κ l 1).1 h'), ?_⟩
  rw [h i κ l 1, h i κ (sib l) 1]
  exact h2

theorem forsPaired_of_eq {s s' : State} (h : s'.known = s.known) (hs : ForsPaired s) : ForsPaired s' :=
  forsPaired_of_known (fun i κ l q => by rw [h]) hs

section Model

variable (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- An ordinary query keeps the leaf values paired: it exposes at most the outgoing coordinate of a row whose
incoming coordinate is exposed, and an exposed leaf secret has its value exposed already. -/
theorem forsPaired_ordinary (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate) (bytes : HashInput) (s : State) (hs : ForsPaired s) :
    ∀ r ∈ support (ordinaryStep model bytes s.known s), ForsPaired r.2 := by
  intro r hr
  cases hp : model.parse bytes with
  | none =>
      rw [ordinaryStep_unparsed model bytes s.known s hp] at hr
      exact forsPaired_of_eq (unparsedStep_known model bytes s r hr) hs
  | some query =>
      cases hk : s.known (model.incoming query.1) with
      | none =>
          simp only [ordinaryStep, hp, hk] at hr
          exact forsPaired_of_eq (readOutside_known bytes _ r hr) hs
      | some canonical =>
          by_cases heq : query.2 = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq] at hr
            rw [support_map] at hr
            obtain ⟨r', hr', rfl⟩ := hr
            rw [sampleCoordinate_expose _ s r' hr']
            refine forsPaired_of_known (fun i κ l q => ?_) hs
            rw [hMo]
            rw [hMi] at hk
            cases hq : query.1 with
            | chain lay tree leaf chainIdx step =>
                exact iff_of_eq (congrArg (· = none) (expose_known_ne s _ _ _ (fun h => by cases h)))
            | fleaf i' κ' l' =>
                rw [hq] at hk
                refine expose_none_iff_of_known s _ _ ((hs i' κ' l').1 ?_) _
                change s.known (.fors i' κ' l' 0) = some canonical at hk
                rw [hk]
                exact Option.some_ne_none _
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq] at hr
            exact forsPaired_of_eq (readOutside_known bytes s r hr) hs

/-- With paired leaf values, every pair row of the scheme has both coordinates exposed or none. -/
theorem pairsEven_of_forsPaired (parameter : PublicParameter) (label : Index → FTree → PairIndex → HashOutput)
    (hpair : model.pair = pairRow parameter label) (s : State) (hs : ForsPaired s) :
    PairsEven model s.known := by
  intro bytes p hp
  rw [hpair] at hp
  obtain ⟨index, κ, nd, a, b, -, rfl⟩ := pairRow_some hp
  refine ⟨fun h => ?_, ?_⟩
  · simp only [Coordinate.fors.injEq, true_and, and_true] at h
    exact sib_ne (pairLeft nd) ((sib_pairLeft nd).trans h.symm)
  · rw [← sib_pairLeft nd]
    exact (hs index κ (pairLeft nd)).2

end Model

/-! ### Computations that keep the leaf values paired -/

section Keeps

variable (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem prepared_interp {α : Type} (computation : OracleComp CostSpec α) (budget : ℕ) (s : State)
    (hs : Prepared initial s) (out : Run HashInput Coordinate α × State)
    (hout : out ∈ support (interp tg initial model computation budget s)) : Prepared initial out.2 :=
  fun x v h => (interp_extends tg initial model computation budget s out hout).1 x v (hs x v h)

theorem prepared_costStep (input : CostSpec.Domain) (s : State) (hs : Prepared initial s) :
    ∀ r ∈ support (costStep model input s), Prepared initial r.2 :=
  fun r hr x v h => (extends_costStep model input s r hr).1 x v (hs x v h)

/-- From a state with the prepared cache and paired leaf values, a run of the computation that ends leaves the
leaf values paired. -/
def KeepsPaired {α : Type} (computation : OracleComp CostSpec α) : Prop :=
  ∀ budget (s : State), Prepared initial s → ForsPaired s →
    ∀ out ∈ support (interp tg initial model computation budget s), out.1.1 ≠ none → ForsPaired out.2

theorem keepsPaired_pure {α : Type} (value : α) :
    KeepsPaired tg initial model (pure value : OracleComp CostSpec α) := by
  intro budget s _ hs out hout _
  rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
  rw [hout]
  exact hs

theorem keepsPaired_bind {α β : Type} {first : OracleComp CostSpec α} {next : α → OracleComp CostSpec β}
    (hfirst : KeepsPaired tg initial model first) (hnext : ∀ value, KeepsPaired tg initial model (next value)) :
    KeepsPaired tg initial model (first >>= next) := by
  intro budget s hprep hs out hout hsome
  obtain ⟨o1, ho1, h⟩ := interp_bind_mem tg initial model first next budget s out hout
  rcases h with ⟨_, hnone, _, _⟩ | ⟨v, hv, o2, ho2, hres, _, h2⟩
  · exact absurd hnone hsome
  · rw [h2]
    exact hnext v _ o1.2 (prepared_interp tg initial model first budget s hprep o1 ho1)
      (hfirst budget s hprep hs o1 ho1 (by rw [hv]; exact Option.some_ne_none _)) o2 ho2
      (by rw [← hres]; exact hsome)

theorem keepsPaired_of_keeps {α : Type} {computation : OracleComp CostSpec α}
    (h : Keeps tg initial model computation) : KeepsPaired tg initial model computation := by
  intro budget s hprep hs out hout _
  rw [h budget s hprep out hout]
  exact hs

/-- One query whose step keeps the leaf values paired. -/
theorem keepsPaired_query (input : CostSpec.Domain)
    (hstep : ∀ s : State, ForsPaired s → ∀ r ∈ support (costStep model input s), ForsPaired r.2) :
    KeepsPaired tg initial model (liftM (CostSpec.query input)) := by
  intro budget s _ hs out hout _
  rw [← bind_pure (liftM (CostSpec.query input)), interp_query_bind] at hout
  split_ifs at hout with hcost
  · rw [support_bind] at hout
    simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
    obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
    rw [interp_pure, support_pure, Set.mem_singleton_iff] at hinner
    rw [hinner]
    exact hstep s hs result hresult
  · rw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    exact hs

theorem keepsPaired_tick (amount : ℕ) :
    KeepsPaired tg initial model (HiddenCost.tick (D := HashInput) (R := HashOutput) (ι := Coordinate) amount) :=
  keepsPaired_of_keeps tg initial model (keeps_tick tg initial model amount)

theorem keepsPaired_liftProb {α : Type} (sample : ProbComp α) :
    KeepsPaired tg initial model (liftM sample : OracleComp CostSpec α) := by
  induction sample using OracleComp.inductionOn with
  | pure value => exact keepsPaired_pure tg initial model value
  | query_bind query rest ih =>
      rw [liftM_bind]
      have hq : KeepsPaired tg initial model (liftM (CostSpec.query (.inl (.inl query)))) :=
        keepsPaired_query tg initial model (.inl (.inl query)) fun s hs r hr => by
          rw [costStep_inl, lazyStep_draw, support_map] at hr
          obtain ⟨value, _, rfl⟩ := hr
          exact hs
      exact keepsPaired_bind tg initial model hq ih

/-- An ordinary hash query, on any input. -/
theorem keepsPaired_ordinary (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate) (x : HashInput) :
    KeepsPaired tg initial model (liftM (CostSpec.query (.inl (.inr (.inl x)))) : OracleComp CostSpec HashOutput) :=
  keepsPaired_query tg initial model _ fun s hs r hr => by
    rw [costStep_ordinary] at hr
    exact forsPaired_ordinary model hMi hMo x s hs r hr

/-- The reveal of a chain value. -/
theorem keepsPaired_reveal_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (position : Digit) :
    KeepsPaired tg initial model
      (HiddenCost.reveal (D := HashInput) (R := HashOutput) (Coordinate.chain lay tree leaf chainIdx position)) := by
  unfold HiddenCost.reveal
  refine keepsPaired_query tg initial model _ fun s hs r hr => ?_
  rw [costStep_inl, lazyStep_reveal] at hr
  rw [sampleCoordinate_expose _ s r hr]
  exact forsPaired_of_known
    (fun i κ l q => iff_of_eq (congrArg (· = none) (expose_known_ne s _ _ _ (fun h => by cases h)))) hs

theorem keepsPaired_sequenceFin {α : Type} : ∀ {n : ℕ} (computation : Fin n → OracleComp CostSpec α),
    (∀ i, KeepsPaired tg initial model (computation i)) →
      KeepsPaired tg initial model (Concrete.sequenceFin computation)
  | 0, _, _ => keepsPaired_pure tg initial model _
  | n + 1, computation, h => by
      unfold Concrete.sequenceFin
      exact keepsPaired_bind tg initial model (h 0) fun _ =>
        keepsPaired_bind tg initial model
          (keepsPaired_sequenceFin (fun i : Fin n => computation i.succ) fun i => h i.succ)
          fun _ => keepsPaired_pure tg initial model _

theorem keepsPaired_sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))},
    (∀ i, KeepsPaired tg initial model (computation i)) →
      KeepsPaired tg initial model (sequenceDep computation)
  | 0, _, _, _ => keepsPaired_pure tg initial model _
  | _ + 1, α, computation, h => by
      unfold sequenceDep
      refine keepsPaired_bind tg initial model (h 0) fun head => ?_
      rcases head with _ | head
      · exact keepsPaired_pure tg initial model _
      · refine keepsPaired_bind tg initial model
          (keepsPaired_sequenceDep (α := fun i => α i.succ) fun i => h i.succ) fun tail => ?_
        rcases tail with _ | tail <;> exact keepsPaired_pure tg initial model _

/-! ### The opening of a tree -/

/-- A reveal ends and exposes its coordinate. -/
theorem interp_reveal_mem (c : Coordinate) (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate Digest × State)
    (hout : out ∈ support (interp tg initial model
      (HiddenCost.reveal (D := HashInput) (R := HashOutput) c) budget s)) :
    out.1.1 ≠ none ∧ ∃ v, out.2 = s.expose c v := by
  unfold HiddenCost.reveal at hout
  rw [← bind_pure (liftM (CostSpec.query (.inl (.inr (.inr c))))), interp_query_bind] at hout
  split_ifs at hout with hcost
  · rw [support_bind] at hout
    simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
    obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
    rw [interp_pure, support_pure, Set.mem_singleton_iff] at hinner
    rw [costStep_inl, lazyStep_reveal] at hresult
    rw [hinner]
    exact ⟨Option.some_ne_none _, result.1, sampleCoordinate_expose c s result hresult⟩
  · exact absurd (Nat.zero_le budget) hcost

/-- A sequence of reveals ends, and exposes exactly its coordinates. -/
theorem interp_revealSeq : ∀ {n : ℕ} (c : Fin n → Coordinate) (budget : ℕ) (s : State),
    ∀ out ∈ support (interp tg initial model
      (sequenceFin fun k => HiddenCost.reveal (D := HashInput) (R := HashOutput) (c k)) budget s),
      out.1.1 ≠ none ∧ ∀ x, out.2.known x ≠ none ↔ (s.known x ≠ none ∨ ∃ k, x = c k)
  | 0, c, budget, s => by
      intro out hout
      unfold Concrete.sequenceFin at hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact ⟨Option.some_ne_none _, fun x => ⟨Or.inl, fun h => h.resolve_right fun ⟨k, _⟩ => k.elim0⟩⟩
  | n + 1, c, budget, s => by
      intro out hout
      unfold Concrete.sequenceFin at hout
      obtain ⟨o1, ho1, h⟩ := interp_bind_mem tg initial model _ _ budget s out hout
      obtain ⟨hsome1, v, hv⟩ := interp_reveal_mem tg initial model (c 0) budget s o1 ho1
      rcases h with ⟨hnone, _⟩ | ⟨head, _, o2, ho2, hres, _, h2⟩
      · exact absurd hnone hsome1
      obtain ⟨o3, ho3, h'⟩ := interp_bind_mem tg initial model _ _ _ o1.2 o2 ho2
      obtain ⟨hsome3, hknown3⟩ := interp_revealSeq (fun k : Fin n => c k.succ) _ o1.2 o3 ho3
      rcases h' with ⟨hnone, _⟩ | ⟨tail, _, o4, ho4, hres4, _, h4⟩
      · exact absurd hnone hsome3
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at ho4
      rw [hres, hres4, h2, h4, ho4]
      refine ⟨Option.some_ne_none _, fun x => ?_⟩
      change o3.2.known x ≠ none ↔ _
      rw [hknown3 x, hv, expose_ne_none_iff, Fin.exists_fin_succ, or_assoc]

theorem treeCoordinate_mem (index : Index) (κ : FTree) (leaf : FLeaf) (x : Coordinate) :
    (∃ k, x = treeCoordinate index κ leaf k) ↔
      (x = .fors index κ leaf 0 ∨ x = .fors index κ leaf 1 ∨ x = .fors index κ (sib leaf) 1) := by
  simp [treeCoordinate, Fin.exists_fin_succ]

theorem sib_eq_iff (a b : FLeaf) : sib a = b ↔ a = sib b :=
  ⟨fun h => by rw [← h, sib_sib], fun h => by rw [h, sib_sib]⟩

/-- Exposing the secret of a leaf, its value and the value of its sibling keeps the leaf values paired. -/
theorem forsPaired_tree {s s' : State} (index : Index) (κ : FTree) (leaf : FLeaf)
    (h : ∀ x, s'.known x ≠ none ↔ (s.known x ≠ none ∨ ∃ k, x = treeCoordinate index κ leaf k))
    (hs : ForsPaired s) : ForsPaired s' := by
  intro i κ' l
  obtain ⟨h1, h2⟩ := hs i κ' l
  have h2' := not_iff_not.2 h2
  refine ⟨?_, not_iff_not.1 ?_⟩ <;>
    simp only [ne_eq] at * <;>
    simp only [← ne_eq, h, treeCoordinate_mem, Coordinate.fors.injEq, sib_eq_iff, sib_sib] <;>
    simp only [ne_eq] at * <;> tauto

/-- The opening of a tree: three reveals with no query between them. -/
theorem keepsPaired_treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    KeepsPaired tg initial model (treeCostSource data index κ leaf) := by
  intro budget s _ hs out hout _
  unfold treeCostSource at hout
  obtain ⟨o1, ho1, h⟩ := interp_bind_mem tg initial model _ _ budget s out hout
  obtain ⟨-, hknown⟩ := interp_revealSeq tg initial model (treeCoordinate index κ leaf) budget s o1 ho1
  have hout2 : out.2 = o1.2 := by
    rcases h with ⟨_, _, _, h2⟩ | ⟨v, _, o2, ho2, _, _, h2⟩
    · exact h2
    · rw [interp_pure, support_pure, Set.mem_singleton_iff] at ho2
      rw [h2, ho2]
  rw [hout2]
  exact forsPaired_tree index κ leaf hknown hs

/-! ### A signing call -/

variable (parameter : PublicParameter) (data : PublicData)

theorem keepsPaired_finishRest
    (hsearch : ∀ index lay, Keeps tg initial model
      (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))
    (message : Message) (randomness : Randomness) (digest : MessageDigest) :
    KeepsPaired tg initial model (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine keepsPaired_bind tg initial model (keepsPaired_tick tg initial model _) fun _ => ?_
  refine keepsPaired_bind tg initial model
    (keepsPaired_sequenceDep tg initial model fun lay => keepsPaired_of_keeps tg initial model
      (keeps_layerCostSearch tg initial model parameter data hsearch _ lay)) fun found => ?_
  rcases found with _ | found
  · exact keepsPaired_pure tg initial model _
  · refine keepsPaired_bind tg initial model (keepsPaired_sequenceFin tg initial model _ fun _ =>
      keepsPaired_sequenceFin tg initial model _ fun _ => keepsPaired_reveal_chain tg initial model _ _ _ _ _)
      fun _ => ?_
    refine keepsPaired_bind tg initial model
      (keepsPaired_sequenceFin tg initial model _ fun _ => keepsPaired_treeCostSource tg initial model _ _ _ _)
      fun _ => ?_
    exact keepsPaired_pure tg initial model _

/-- A signing call that ends leaves the leaf values paired. -/
theorem keepsPaired_signCostSource (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate)
    (hsearch : ∀ index lay, Keeps tg initial model
      (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))
    (message : Message) : KeepsPaired tg initial model (signCostSource parameter data message) := by
  have hloop : ∀ attempts randomness,
      KeepsPaired tg initial model (signCostSourceLoop parameter data message attempts randomness) := by
    intro attempts
    induction attempts with
    | zero => exact fun _ => keepsPaired_pure tg initial model _
    | succ attempts ih =>
        intro randomness
        rw [signCostSourceLoop_succ]
        refine keepsPaired_bind tg initial model (keepsPaired_ordinary tg initial model hMi hMo _) fun first => ?_
        split_ifs
        · rw [finishCostSource_eq]
          exact keepsPaired_bind tg initial model
            (keepsPaired_sequenceFin tg initial model _ fun call =>
              keepsPaired_ordinary tg initial model hMi hMo _)
            fun _ => keepsPaired_finishRest tg initial model parameter data hsearch _ _ _
        · exact ih _
  unfold signCostSource
  exact keepsPaired_bind tg initial model (keepsPaired_liftProb tg initial model _) fun start => hloop _ start

/-- A signing call does not raise the mean of the pair potential, whether it ends or is aborted: its digest
queries are no pair inputs, its reveals keep the mean, its encoding searches leave the state unchanged. -/
theorem flat_pairPot_signCostSource (hmsg : ∀ x, IsMsgInput x → model.pair x = none)
    (hsearch : ∀ index lay, Keeps tg initial model
      (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))
    (message : Message) :
    Flat tg initial model (Prepared initial) (pairPot model) (signCostSource parameter data message) :=
  flat_signCostSource tg initial model parameter data
    (fun input state hs => prepared_costStep initial model input state hs)
    (fun x hx state _ => le_of_eq (pairPot_ordinary_plain model x state (hmsg x hx)))
    (fun c state _ => le_of_eq (pairPot_sample model c state))
    (fun index lay => flat_of_state_eq tg initial model (Prepared initial) (pairPot model) _ (hsearch index lay))
    message

/-! ### The game of an adversary at a level -/

variable (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)
  (hrow : ∀ bytes, model.pair bytes ≠ none → model.parse bytes = none)
  {p : PublicParameter} {label : Index → FTree → PairIndex → HashOutput} (hMpair : model.pair = pairRow p label)

include hMi hMo hrow hMpair in
/-- A paid query of a cost program from the level `y`, the rest of the program being bounded from the level
`y - 1`. -/
theorem pair_paid_query (x : HashInput) (y : ℕ) (hy : 1 ≤ y) (s : State) (hprep : Prepared initial s)
    (hs : ForsPaired s) (budget : ℕ) {β : Type} (next : HashOutput → OracleComp CostSpec β)
    (hnext : ∀ r ∈ support (ordinaryStep model x s.known s), Prepared initial r.2 → ForsPaired r.2 →
      ∑' out, Pr{let z ← interp tg initial model (next r.1) (budget - 1) r.2}[z = out] * pairPot model out.2 ≤
        pairPot model r.2 + ((y - 1 : ℕ) : ℝ≥0∞) * (ν * ν)) :
    ∑' out, Pr{let z ← (interp tg initial model
        (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) budget s)}[z = out] * pairPot model out.2 ≤
      pairPot model s + (y : ℝ≥0∞) * (ν * ν) := by
  rw [interp_ordinary]
  split_ifs with hbud
  · rw [OracleComp.tsum_prEvent_bind_mul]
    calc _ ≤ ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
            (pairPot model r.2 + ((y - 1 : ℕ) : ℝ≥0∞) * (ν * ν)) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · rw [OracleComp.tsum_prEvent_map_mul]
            refine mul_le_mul_right (hnext r hr ?_ (forsPaired_ordinary model hMi hMo x s hs r hr)) _
            rw [← costStep_ordinary] at hr
            exact prepared_costStep initial model (.inl (.inr (.inl x))) s hprep r hr
          · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul, zero_mul]
      _ ≤ (pairPot model s + ν * ν) + ((y - 1 : ℕ) : ℝ≥0∞) * (ν * ν) := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right]
          exact add_le_add (pairPot_ordinary_le model hrow x s (pairsEven_of_forsPaired model p label hMpair s hs))
            (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _))
      _ = pairPot model s + (y : ℝ≥0∞) * (ν * ν) := by
          obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
          rw [Nat.add_sub_cancel, add_assoc]
          push_cast
          ring
  · rw [OracleComp.tsum_prEvent_pure_mul]
    exact le_self_add

include hMi hMo hrow hMpair in
/-- A lifted hash computation of at most `n` queries, all paid, from a level `y ≥ n`, at the end of a run. -/
theorem hash_pairPot {α β : Type} (g : α → β) (c : OracleComp HashSpec α) :
    ∀ (n y budget : ℕ) (s : State), HashBound c n → n ≤ y → Prepared initial s → ForsPaired s →
      ∑' out, Pr{let z ← (interp tg initial model
          ((liftM c : OracleComp CostSpec α) >>= fun v => pure (g v)) budget s)}[z = out] *
            pairPot model out.2 ≤ pairPot model s + (y : ℝ≥0∞) * (ν * ν) := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro n y budget s _ _ _ _
      rw [liftM_pure, pure_bind, interp_pure, OracleComp.tsum_prEvent_pure_mul]
      exact le_self_add
  | query_bind x next ih =>
      intro n y budget s hb hn hprep hs
      obtain ⟨hn1, hnext⟩ := (hashBound_query_bind x next n).1 hb
      rw [liftM_bind, bind_assoc]
      exact pair_paid_query tg initial model hMi hMo hrow hMpair x y (hn1.trans hn) s hprep hs budget
        (fun u => (liftM (next u) : OracleComp CostSpec α) >>= fun v => pure (g v))
        fun r _ hprepr hsr => ih r.1 (n - 1) (y - 1) (budget - 1) r.2 (hnext r.1) (by omega) hprepr hsr

include hMi hMo hrow hMpair in
/-- The game of an adversary at its own count: from a level `y` that covers its own queries and those of the
verification, and a state with paired leaf values, the mean of the pair potential at the end is at most the
potential plus `y ν²`, for every interpreter budget, provided a signing call does not raise the mean of the
potential and, when it ends, leaves the leaf values paired. -/
theorem adv_pairPot
    (hsign : ∀ m, Flat tg initial model (Prepared initial) (pairPot model) (signCostSource parameter data m))
    (hkeep : ∀ m, KeepsPaired tg initial model (signCostSource parameter data m))
    (vh : ℕ) (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify
      (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature : OracleComp HashSpec Bool) vh)
    (Mx : OracleComp (OracleWorld + SigningSpec) SignedMessage) :
    ∀ (L : QueryLog SigningSpec) (a y budget : ℕ) (s : State), OwnBound Mx a → a + vh ≤ y →
      Prepared initial s → ForsPaired s →
      ∑' out, Pr{let z ← interp tg initial model (advProg parameter data Mx L) budget s}[z = out] *
          pairPot model out.2 ≤ pairPot model s + (y : ℝ≥0∞) * (ν * ν) := by
  induction Mx using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y budget s _ hy hprep hs
      rw [advProg_pure]
      exact hash_pairPot tg initial model hMi hMo hrow hMpair
        (fun verified => (forgery, L, verified)) _ vh y budget s (hverify forgery) (by omega) hprep hs
  | query_bind input next ih =>
      intro L a y budget s hM hy hprep hs
      rcases input with (draw | x) | m
      · rw [advProg_draw, interp_draw, OracleComp.tsum_prEvent_bind_mul]
        calc _ ≤ ∑' v, Pr{let z ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[z = v] *
              (pairPot model s + (y : ℝ≥0∞) * (ν * ν)) :=
            tsum_le_tsum fun v => mul_le_mul_right
              (ih v L a y budget s ((ownBound_draw draw next a).1 hM v) hy hprep hs) _
          _ ≤ _ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
      · obtain ⟨ha, hnext⟩ := (ownBound_hash x next a).1 hM
        rw [advProg_hash]
        exact pair_paid_query tg initial model hMi hMo hrow hMpair x y (by omega) s hprep hs budget _
          fun r _ hprepr hsr => ih r.1 L (a - 1) (y - 1) (budget - 1) r.2 (hnext r.1) (by omega) hprepr hsr
      · rw [advProg_sign, interp_bind, OracleComp.tsum_prEvent_bind_mul]
        refine le_trans (tsum_le_tsum (g := fun o =>
          Pr{let z ← interp tg initial model (signCostSource parameter data m) budget s}[z = o] *
            (pairPot model o.2 + (y : ℝ≥0∞) * (ν * ν))) fun o => ?_) ?_
        swap
        · simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right]
          exact add_le_add (hsign m budget s hprep)
            (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _))
        · by_cases ho : o ∈ support (interp tg initial model (signCostSource parameter data m) budget s)
          · refine mul_le_mul_right ?_ _
            have hprepo := prepared_interp tg initial model _ budget s hprep o ho
            have hkeepo := hkeep m budget s hprep hs o ho
            obtain ⟨⟨result, reveals, entries, touches⟩, state'⟩ := o
            cases result with
            | none =>
                simp only [interpThen]
                rw [OracleComp.tsum_prEvent_pure_mul]
                exact le_self_add
            | some r =>
                simp only [interpThen]
                rw [OracleComp.tsum_prEvent_map_mul]
                have hown : OwnBound (next r) a := (ownBound_sign m next a).1 hM r
                have hpp : Prepared initial state' := hprepo
                have hfp : ForsPaired state' := hkeepo (Option.some_ne_none _)
                have hih := ih r (L ++ [⟨m, r⟩]) a y (budget - traceCost entries) state' hown hy hpp hfp
                exact hih
          · rw [prEvent_eq_zero_of_not_mem_support _ ho, zero_mul]
            exact zero_le

/-! ### The pair-guess bound -/

/-- A prepared cache with no pair input has pair potential zero. -/
theorem pairPot_start (hclean : ∀ bytes, model.pair bytes ≠ none → initial bytes = none)
    (known : Knowledge Coordinate) : pairPot model (DebtState.start initial known) = 0 := by
  unfold pairPot
  rw [tsum_eq_zero_iff]
  intro bytes
  by_cases hp : model.pair bytes = none
  · rw [pairWeight_none model _ bytes hp, ite_self]
  · exact ite_eq_right fun h => h (hclean bytes hp)

end Keeps

/-! ### The concrete pair rows -/

section Concrete

variable (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (parameter : PublicParameter) (data : PublicData)

/-- A state that exposes no FORS coordinate has paired leaf values. -/
theorem forsPaired_of_hidden (s : State) (h : ∀ i κ l q, s.known (.fors i κ l q) = none) : ForsPaired s :=
  fun i κ l => ⟨fun h0 => absurd (h i κ l 0) h0, ⟨fun _ => h i κ (sib l) 1, fun _ => h i κ l 1⟩⟩

/-- The start of the small route: the chain values above the prepared words are sampled from the fixed
knowledge, which exposes no FORS coordinate. -/
theorem forsPaired_start_above (fixed : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding))
    (known : Knowledge Coordinate)
    (hk : known ∈ support (HiddenBridge.exposeR (HiddenBridge.aboveList results) (HiddenBridge.knownOf fixed))) :
    ForsPaired (DebtState.start initial known) :=
  forsPaired_of_hidden _ fun _ _ _ _ => Option.eq_none_iff_forall_ne_some.2 fun v h =>
    ((HiddenBridge.expose_known_support fixed results known hk).2 _ v h).elim
      (HiddenBridge.knownOf_known fixed _ v) id

/-- The pair-guess bound, for the whole game with its key generation tick: from the start of a sample whose
prepared cache holds no pair input and whose leaf values are paired, the chance of a pair hit at the end of the
game of an adversary with at most `x` paid queries is at most `x ν²`, for every interpreter budget. -/
theorem pairGuess_costGame (p : PublicParameter) (active : Address → Prop)
    (label : Index → FTree → PairIndex → HashOutput)
    (hMp : model.parse = HiddenGraph.parse p active) (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate) (hMpair : model.pair = pairRow p label)
    (hmsg : ∀ x, IsMsgInput x → model.pair x = none)
    (hsearch : ∀ index lay, Keeps tg initial model
      (liftM (layerSearch parameter data index lay) : OracleComp CostSpec (Option (Counter × Encoding))))
    (vh : ℕ) (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify
      (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature : OracleComp HashSpec Bool) vh)
    (adversary : Adversary) (a x : ℕ) (hown : OwnBound (adversary.main ⟨data.root, parameter⟩) a)
    (hx : a + vh ≤ x) (known : Knowledge Coordinate) (hpaired : ForsPaired (DebtState.start initial known))
    (hclean : ∀ bytes, model.pair bytes ≠ none → initial bytes = none) (Q : ℕ) :
    ∑' out, Pr{let r ← (interp tg initial model (HiddenBridge.costGameX parameter data adversary) Q
          (DebtState.start initial known))}[r = out] *
        Pr{let T ← completion out.2.known}[PairHit model T out.2] ≤ (x : ℝ≥0∞) * ν * ν := by
  refine le_trans (tsum_le_tsum fun out => mul_le_mul_right (pairHit_le_pairPot model out.2) _) ?_
  unfold HiddenBridge.costGameX
  by_cases hK : Prefix.keygenHashCost ≤ Q
  · rw [interp_tick_bind tg initial model _ _ Q _ hK, costRestX_eq, OracleComp.tsum_prEvent_map_mul, mul_assoc,
      ← zero_add (_ * (ν * ν)), ← pairPot_start initial model hclean known]
    exact adv_pairPot tg initial model parameter data hMi hMo
      (fun bytes h => by rw [hMp]; rw [hMpair] at h; exact pairRow_parse active h) hMpair
      (flat_pairPot_signCostSource tg initial model parameter data hmsg hsearch)
      (keepsPaired_signCostSource tg initial model parameter data hMi hMo hsearch)
      vh hverify _ [] a x _ _ hown hx (start_prepared initial known) hpaired
  · rw [interp_tick_bind_abort tg initial model _ _ Q _ hK, OracleComp.tsum_prEvent_pure_mul,
      pairPot_start initial model hclean known]
    exact zero_le

end Concrete

end leanSphincs.Security.ForsPotential
