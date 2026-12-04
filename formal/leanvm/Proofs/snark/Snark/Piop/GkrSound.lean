/-
  Snark.Piop.GkrSound

  Soundness of the grand-product GKR over `n` trees: each layer step of the verifier program from
  the invalid state on the layer relation to the invalid state on the step's output relation, the
  walk, and the claim reduction's round-by-round soundness from its input relation to its output
  relation.
-/

module

public import Snark.Piop.Gkr
public import Snark.Bridges.ToArkLib.GrandProductSecurity
import Snark.Gadgets.LayoutArith

/-!
# Soundness of the grand-product GKR

The verifier program's step `gkrStep n step last s` is one layer step of the oracle protocol's
`layerStep` (`Snark.Bridges.ToArkLib.GrandProduct`) over `n` trees at radix `2 ^ step`, its state
`s` the protocol's layer statement (`layerStmtOf`). Its invalid state is stated on the protocol's
relations along a history (`HistoryInvalidState`, `Snark.Gadgets.RbrSpec`), over any family of
oracles:

* before: the invalid state on the layer relation (`Gkr.layerRel`);
* the grind for the trees' batch preserves it;
* after the combiner: the invalid state on stage `0` of the layer's tracked family
  (`Gkr.familyT`), the combiner charged `L₀ · (n − 1) / |E|` (`lambdaError`);
* through the rounds (`sumcheckSpecC`, equality mode against the point), each `L₀ · 2^step / |E|`;
* after the children and their check: the invalid state on `Gkr.childRelT … 0`;
* the grind for the children's degree preserves it;
* through the combination challenges: the invalid state on `Gkr.childRelT … i`, each charged
  `L₀ / |E|`;
* after the step: the invalid state on the step's output relation `Gkr.stepOutT`, the next
  layer's relation or, after the last step, the argument's output relation (`Gkr.relOut`).

`gkrLayersSpec` is the walk, its last group of challenges charged the continuation error `τ`.
`gkrReduction_sound` reads it as soundness of the claim reduction `gkrReduction W n μ` from `GkrIn`
to `GkrOut`, in every context, for one oracle: the oracle is read through the public data and the
protocol's family of oracles is empty (`NoOracle`).

The arithmetic of the program is the protocol's: `polyEval` of the values at the combiner is
`powerBatch` (`polyEval_eq_powerBatch`), the products of the children are the check's
(`prodE_eq_prod`), and `multilinearEval` of each tree's children at the combination challenges is
the interpolated value (`interpDone_eq`, by `multilinearEval_eq_evalMle`).
-/

namespace Snark.Piop

open Common.Parameters Common.Transcript Iop Snark.Gadgets Common.Grinding
open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

/-! ## The wire's arithmetic is the protocol's -/

/-- `n` values as the protocol's family of `n`. -/
def valuesFn (n : ℕ) (vals : List E) : Fin n → E := fun t ↦ vals.getD t 0

/-- Horner on `n` values at the combiner is the protocol's batch by powers. -/
theorem polyEval_eq_powerBatch {n : ℕ} (vals : List E) (hlen : vals.length = n) (l : E) :
    polyEval vals l = powerBatch (valuesFn n vals) l := by
  rw [polyEval_eq_sum_range, hlen, powerBatch, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The product `reduce(mul, values)` is the list's product. -/
theorem prodE_eq_prod (l : List E) : prodE l = l.prod := by
  unfold prodE
  rw [List.prod_eq_foldl]

/-- The product of a list of `k` values is the product over its vector. -/
theorem prod_eq_prod_vecOf {k : ℕ} (l : List E) (hlen : l.length = k) :
    l.prod = ∏ c : Fin k, (vecOf k l)[c] := by
  subst hlen
  simp only [vecOf, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-! ## The wire's state as the protocol's statement -/

section State

variable {X : Type} (n : ℕ) (data : X)

/-- The protocol's layer statement of the wire's GKR state: the public data, the point, the
values. -/
def layerStmtOf (m : ℕ) (s : GkrState) : Gkr.LayerStmt X E n m :=
  (data, (vecOf m s.point, valuesFn n s.values))

/-- The children's message of the wire's lists. -/
def childrenOf (ρ : ℕ) (children : List (List E)) : Fin n → CMlPolynomialEval E ρ :=
  fun t ↦ vecOf (2 ^ ρ) (children.getD t [])

/-- The point of `m + ρ` coordinates the wire's `y ++ x` gives is the protocol's `(u, χ)`. -/
theorem vecOf_append {ρ m : ℕ} (y x : List E) (hy : y.length = ρ) :
    vecOf (m + ρ) (y ++ x) = Vector.cast (Nat.add_comm ρ m) (vecOf ρ y ++ vecOf m x) := by
  apply Vector.ext
  intro k hk
  simp only [vecOf, Vector.getElem_ofFn, Vector.getElem_cast, Vector.getElem_append]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < y.length by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show y.length ≤ k by omega), hy]

/-- **The wire's step output is the protocol's interpolated statement**: the point `y ++ x`, and
each tree's `multilinear_eval` of its children at `y`. -/
theorem interpDone_eq {ρ m : ℕ} (x y : List E) (children : List (List E))
    (hy : y.length = ρ) (hc : children.length = n)
    (hch : ∀ t ∈ children, t.length = 2 ^ ρ) :
    Gkr.interpDone n ρ m (((data, (vecOf m x, childrenOf n ρ children)), vecOf ρ y)) =
      layerStmtOf n data (m + ρ) ⟨children.map (multilinearEval · y), y ++ x⟩ := by
  refine Prod.ext rfl (Prod.ext (vecOf_append y x hy).symm (funext fun t ↦ ?_))
  show evalMle (childrenOf n ρ children t) (vecOf ρ y) =
    (children.map (multilinearEval · y)).getD t 0
  have ht : (t : ℕ) < children.length := by rw [hc]; exact t.isLt
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, childrenOf,
    List.getD_eq_getElem _ _ ht, ← multilinearEval_eq_evalMle,
    toList_vecOf _ (hch _ (List.getElem_mem ht)), toList_vecOf _ hy]

end State

/-! ## Errors -/

/-- The error of a combiner of `n` trees over at most `L₀` candidates: `L₀ · (n − 1) / |E|`. -/
noncomputable def lambdaError (n L₀ : ℕ) : ℝ≥0∞ :=
  L₀ * ((((n - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

/-! ## Reading the children -/

section Children

variable {εmax : ℝ≥0∞}

/-- **Reading `n` lists of `k + 1` scalars** keeps a property of the history that reads keep, and
returns `n` lists of `k + 1` values. It starts with a read when `n ≠ 0`: its entry error is
`0`. -/
noncomputable def readChildrenSpec (k : ℕ) (T : ℝ≥0∞) (hT : T ≤ εmax) :
    (n : ℕ) → (P : List Ev → Prop) → (hP : ∀ h x, P h → P (h ++ [Ev.read x])) →
      Spec (readChildren (k + 1) n) P
        (fun cs h ↦ cs.length = n ∧ (∀ c ∈ cs, c.length = k + 1) ∧ P h) εmax
        (if n = 0 then T else 0) T
  | 0, P, _ => (Spec.ret (Post := fun cs h ↦ cs.length = 0 ∧ (∀ c ∈ cs, c.length = k + 1) ∧ P h)
      []).mono (fun _ hp ↦ ⟨rfl, by simp, hp⟩) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
  | n + 1, P, hP =>
    ((readNSuccSpec P hP ((show (if n = 0 then T else 0) ≤ T by split_ifs <;> simp).trans hT)
      k).bind' fun c ↦
      (readChildrenSpec k T hT n (fun h ↦ c.length = k + 1 ∧ P h)
        (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩)).bind' fun cs ↦
        (Spec.ret (Post := fun cs h ↦ cs.length = n + 1 ∧ (∀ c ∈ cs, c.length = k + 1) ∧ P h)
          (c :: cs)).mono
          (fun _ hp ↦ ⟨by simp [hp.1], by
            intro c' hc'
            rcases List.mem_cons.1 hc' with rfl | hc'
            exacts [hp.2.2.1, hp.2.1 c' hc'], hp.2.2.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

end Children

/-! ## The combination challenges -/

section Interp

variable {ι : Type} {Ω : ι → Type} [∀ i, OracleInterface (Ω i)] {X : Type} {n μ : ℕ}
  (leaves : X → (∀ i, Ω i) → Fin n → CMlPolynomialEval E μ)
  (riders : X → (∀ i, Ω i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : List Ev → Option (Set (∀ i, Ω i))) {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

omit [∀ i, OracleInterface (Ω i)] in
open Classical in
/-- A combination challenge leaves the invalid state on `childRelT` with probability at most
`L₀ / |E|`. -/
theorem interp_escape_le {L₀ : ℕ} (hs : CandsStable cands) (hb : CandsBounded cands L₀) {i : ℕ}
    (s : Gkr.InterpStmt X E n m ρ i) (h₀ : List Ev)
    (hpre : HistoryInvalidState cands (Gkr.childRelT n μ leaves riders ρ m T i) s h₀) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦ ¬ HistoryInvalidState cands
        (Gkr.childRelT n μ leaves riders ρ m T (i + 1)) (s.1, s.2.push c)
        (h₀ ++ [Ev.sample c])).card : ℝ≥0∞) ≤ unitError L₀ := by
  obtain ⟨C, hC, hR⟩ := hpre
  obtain ⟨hfin, hcard⟩ := hb h₀ C hC
  have hsub : (Finset.univ.filter fun c ↦ ¬ HistoryInvalidState cands
        (Gkr.childRelT n μ leaves riders ρ m T (i + 1)) (s.1, s.2.push c)
        (h₀ ++ [Ev.sample c])) ⊆ Finset.univ.filter fun c ↦ ∃ o ∈ C,
          ((Gkr.interpNext n ρ m s c, o), ()) ∈ Gkr.childRelT n μ leaves riders ρ m T (i + 1) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    by_contra hno
    exact hc ⟨C, hs _ _ _ hC, fun o ho hin ↦ hno ⟨o, ho, hin⟩⟩
  refine le_trans (by gcongr) (card_exists_le (e := (Fintype.card E : ℝ≥0∞)⁻¹) hfin
    hcard _ fun o ho ↦ ?_)
  have h1 := Gkr.card_interpNext_le n μ leaves riders ρ m T s o (hR o ho)
  rw [natCard_subtype_eq_card_filter] at h1
  calc (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
        ((Gkr.interpNext n ρ m s c, o), ()) ∈ Gkr.childRelT n μ leaves riders ρ m T (i + 1)).card :
          ℝ≥0∞)
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * 1 := by
        gcongr
        exact_mod_cast (le_of_eq (by congr)).trans h1
    _ = (Fintype.card E : ℝ≥0∞)⁻¹ := mul_one _

variable {εmax T' : ℝ≥0∞}

/-- **The combination challenges**: from the invalid state on `childRelT … i` at the challenges
`pre` so far, to the invalid state on `childRelT … (i + k)`, each challenge charged `L₀ / |E|`. -/
noncomputable def interpSpec {L₀ : ℕ} (hs : CandsStable cands) (hb : CandsBounded cands L₀)
    (base : X × (Vector E m × (Fin n → CMlPolynomialEval E ρ))) :
    (k i : ℕ) → (pre : Vector E i) →
      Spec (VerifierProgram.sampleChallenges k)
        (HistoryInvalidState cands (Gkr.childRelT n μ leaves riders ρ m T i) (base, pre))
        (fun ys h ↦ ys.length = k ∧ HistoryInvalidState cands (Gkr.childRelT n μ leaves riders ρ m T (i + k))
          (base, vecOf (i + k) (pre.toList ++ ys)) h) εmax (interpEntry L₀ k T') T'
  | 0, i, pre => (Spec.ret (Post := fun ys h ↦ ys.length = 0 ∧ HistoryInvalidState cands
      (Gkr.childRelT n μ leaves riders ρ m T (i + 0)) (base, vecOf (i + 0) (pre.toList ++ ys)) h)
      []).mono (fun h hp ↦ ⟨rfl, by simpa [vecOf_toList] using hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  | k + 1, i, pre =>
    (Spec.sampleE (unitError L₀) (Post := fun c h ↦ HistoryInvalidState cands
      (Gkr.childRelT n μ leaves riders ρ m T (i + 1)) (base, pre.push c) h)
      fun h₀ hp ↦ interp_escape_le leaves riders cands T hs hb (base, pre) h₀ hp).bind'
      fun c ↦ (interpSpec hs hb base k (i + 1) (pre.push c)).bind' fun ys ↦
        (Spec.ret (Post := fun ys h ↦ ys.length = k + 1 ∧ HistoryInvalidState cands
          (Gkr.childRelT n μ leaves riders ρ m T (i + (k + 1)))
          (base, vecOf (i + (k + 1)) (pre.toList ++ ys)) h) (c :: ys)).mono
          (fun h hp ↦ ⟨by simp [hp.1], by
            have h2 := hp.2
            rw [show i + 1 + k = i + (k + 1) by omega, Vector.toList_push,
              List.append_assoc] at h2
            exact h2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Interp

/-! ## A layer step -/

section Step

variable {ι : Type} {Ω : ι → Type} [∀ i, OracleInterface (Ω i)] {X : Type} {n μ : ℕ}
  (leaves : X → (∀ i, Ω i) → Fin n → CMlPolynomialEval E μ)
  (riders : X → (∀ i, Ω i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : List Ev → Option (Set (∀ i, Ω i))) (data : X) {ρ m : ℕ}
  (T : Gkr.RiderTrack μ riders ρ m)

/-- The invalid state before a step: the invalid state on the layer relation at the wire's
state. -/
def StepPre (s : GkrState) (h : List Ev) : Prop :=
  s.point.length = m ∧ s.values.length = n ∧
    HistoryInvalidState cands (Gkr.layerRel n μ leaves riders m) (layerStmtOf n data m s) h

/-- The invalid state after a step: the invalid state on the step's output relation at the wire's
new state. -/
def StepPost (s : GkrState) (h : List Ev) : Prop :=
  s.point.length = m + ρ ∧ s.values.length = n ∧
    HistoryInvalidState cands (Gkr.stepOutT n μ leaves riders ρ m T) (layerStmtOf n data (m + ρ) s) h

/-- The layer's family has the wire's equality-mode domains. -/
theorem weights_eq_wireDomain (s : GkrState) (hs : s.point.length = m) (l : E) (k : ℕ)
    (hk : k < (s.point.map some).length) :
    Gkr.weights (F := E) (X := X) n m (layerStmtOf n data m s, l) (0 + k) =
      wireDomain (s.point.map some)[k] := by
  have hk' : k < m := by simpa [hs] using hk
  simp only [Gkr.weights, SumcheckRound.normalizedWeights, zero_add, hk', ↓reduceDIte,
    wireDomain, List.getElem_map, layerStmtOf, vecOf, Vector.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, show k < s.point.length by omega]

omit [∀ i, OracleInterface (Ω i)] in
/-- **The children preserve the invalid state**: values that pass the check carry the invalid
state on the sumcheck's last stage to the invalid state on `childRelT … 0`. -/
theorem children_keep {C : Set (∀ i, Ω i)}
    {st : SumcheckRound.Stmt (Gkr.LayerX X E n m) E m}
    (hpre : InvalidState C (SumcheckRound.rel (Gkr.familyT n μ leaves riders ρ m T) m) st)
    (ch : Fin n → CMlPolynomialEval E ρ) (hc : Gkr.combineCheck n ρ m st ch = true) :
    InvalidState C (Gkr.childRelT n μ leaves riders ρ m T 0) (Gkr.childNext n ρ m st ch) :=
  proverMove_preserves (chk := Gkr.combineCheck n ρ m) (f := Gkr.childNext n ρ m)
    (fun s o w ch hc hout ↦ by
      cases w
      exact Gkr.combineCheck_sound n μ leaves riders ρ m T s o ch hc hout) hpre ch hc

/-- The wire's check of the children is the protocol's. -/
theorem combineCheck_eq (st : SumcheckRound.Stmt (Gkr.LayerX X E n m) E m)
    (children : List (List E)) (hc : children.length = n)
    (hch : ∀ t ∈ children, t.length = 2 ^ ρ)
    (heq : st.2.2 = polyEval (children.map prodE) st.1.2) :
    Gkr.combineCheck n ρ m st (childrenOf n ρ children) = true := by
  rw [Gkr.combineCheck, decide_eq_true_eq, heq,
    polyEval_eq_powerBatch (n := n) _ (by simp [hc])]
  congr 1
  funext t
  have ht : (t : ℕ) < children.length := by rw [hc]; exact t.isLt
  show (children.map prodE).getD t 0 = ∏ c : Fin (2 ^ ρ), (vecOf (2 ^ ρ) (children.getD t []))[c]
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, prodE_eq_prod,
    List.getD_eq_getElem _ _ ht, prod_eq_prod_vecOf _ (hch _ (List.getElem_mem ht))]

omit [∀ i, OracleInterface (Ω i)] in
open Classical in
/-- **A combiner leaves** the invalid state on the layer relation with probability at most
`L₀ · (n − 1) / |E|`. -/
theorem lambda_escape {ρ' m' : ℕ} (T' : Gkr.RiderTrack μ riders ρ' m') (hm : m' + ρ' ≤ μ)
    {L₀ : ℕ} (hs : CandsStable cands) (hb : CandsBounded cands L₀) (h₀ : List Ev)
    (ls : Gkr.LayerStmt X E n m')
    (hD : HistoryInvalidState cands (Gkr.layerRel n μ leaves riders m') ls h₀) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c ↦
      ¬ HistoryInvalidState cands (SumcheckRound.rel (Gkr.familyT n μ leaves riders ρ' m' T') 0)
        (Gkr.lambdaNext n m' ls c) (h₀ ++ [Ev.sample c])).card : ℝ≥0∞) ≤ lambdaError n L₀ := by
  obtain ⟨C, hC, hR⟩ := hD
  obtain ⟨hfin, hcard⟩ := hb h₀ C hC
  refine le_trans ?_ (batch_escape_le (fun s : Gkr.LayerStmt X E n m' ↦ s.2.2)
    (fun s l c ↦ ((s, l), (#v[], c))) (Gkr.lambda_batch n μ leaves riders ρ' m' id T' hm
      (relS := Gkr.layerRel n μ leaves riders m') fun _ _ ↦ Iff.rfl) hfin hcard hR)
  gcongr with c _
  intro hD
  exact ⟨C, hs _ _ _ hC, hD⟩

variable {εmax T' : ℝ≥0∞}

open Classical in
/-- **A layer step** of the wire's GKR walk over `n ≥ 1` trees at radix `2 ^ ρ` from layer `m`:
from the invalid state on the layer relation to the invalid state on the step's output relation.
The combiner is charged `L₀ · (n − 1) / |E|`, each sumcheck round's challenge `L₀ · 2^ρ / |E|`,
each combination challenge `L₀ / |E|`; the step's entry error is the combiner's, its continuation
error `T'`. -/
noncomputable def stepSpec {L₀ : ℕ} (hn : n ≠ 0) (hs : CandsStable cands)
    (hb : CandsBounded cands L₀) (hm : m + ρ ≤ μ) (he : roundError L₀ (2 ^ ρ) + 0 ≤ εmax)
    (hlam : lambdaError n L₀ + 0 ≤ εmax) (hT : interpEntry L₀ ρ T' ≤ εmax) (last : Bool)
    (s : GkrState) :
    Spec (gkrStep n ρ last s) (StepPre (m := m) leaves riders cands data s)
      (StepPost leaves riders cands data T) εmax (lambdaError n L₀) T' :=
  if hs' : s.point.length = m ∧ s.values.length = n then
    have hpre : ∀ h l, StepPre (m := m) leaves riders cands data s h →
        StepPre (m := m) leaves riders cands data s (h ++ l) :=
      fun _ l hp ↦ ⟨hp.1, hp.2.1, hp.2.2.append hs l⟩
    (((grindKeepSpec (StepPre (m := m) leaves riders cands data s) hpre (grindingBits (n - 1))
      hlam).bind' fun _ ↦
    (Spec.sampleE (lambdaError n L₀) (Post := fun c h ↦ HistoryInvalidState cands
        (SumcheckRound.rel (Gkr.familyT n μ leaves riders ρ m T) 0)
        (Gkr.lambdaNext n m (layerStmtOf n data m s) c) h)
      (fun h₀ hp ↦ lambda_escape leaves riders cands T hm hs hb h₀ _ hp.2.2)).bind' fun combiner ↦
    ((sumcheckSpecC (T := 0) (Gkr.familyT n μ leaves riders ρ m T) cands
      (Gkr.familyT_consistent n μ leaves riders ρ m T) (Gkr.familyT_sound n μ leaves riders ρ m T)
      hs hb Nat.one_le_two_pow he (layerStmtOf n data m s, combiner) (s.point.map some) 0
      #v[] (polyEval s.values combiner) (by simp [hs'.1])
      (weights_eq_wireDomain data s hs'.1 _)).mono
      (fun h hp ↦ by rw [polyEval_eq_powerBatch _ hs'.2]; exact hp) (fun _ _ h ↦ h) le_rfl
      (sumcheckEntry_le _ _) le_rfl).bind' fun ⟨x, claim⟩ ↦
    let P0 := SumcheckPostC (Gkr.familyT n μ leaves riders ρ m T) cands
      (layerStmtOf n data m s, combiner) m #v[] (x, claim)
    have hP0 : ∀ h z, P0 h → P0 (h ++ [Ev.read z]) := fun _ _ hp ↦ ⟨hp.1, hp.2.append hs _⟩
    let L1 : ℝ≥0∞ := if grindingBits (if last then 2 * ρ else ρ) = 0 then interpEntry L₀ ρ T' else 0
    have hL1 : L1 ≤ εmax := (grindEntry_le _ _).trans hT
    ((Spec.congr (by rw [Nat.sub_add_cancel Nat.one_le_two_pow])
      (readChildrenSpec (2 ^ ρ - 1) L1 hL1 n P0 hP0)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by simp [hn]) le_rfl).bind' fun children ↦
    if hq : x.length = m ∧ children.length = n ∧ ∀ c ∈ children, c.length = 2 ^ ρ then
      let base : X × (Vector E m × (Fin n → CMlPolynomialEval E ρ)) :=
        (data, (vecOf m x, childrenOf n ρ children))
      (Spec.require (T := L1) (Post := fun _ h ↦
          HistoryInvalidState cands (Gkr.childRelT n μ leaves riders ρ m T 0) (base, #v[]) h)
        (fun _ hp hc ↦ by
          obtain ⟨-, -, -, C, hC, hR⟩ := hp
          exact ⟨C, hC, children_keep leaves riders T hR _
            (combineCheck_eq _ _ hq.2.1 hq.2.2 hc)⟩)).bind' fun _ ↦
      (grindKeepSpec (fun h ↦ HistoryInvalidState cands (Gkr.childRelT n μ leaves riders ρ m T 0) (base, #v[]) h)
        (fun _ l hp ↦ hp.append hs l) _ hT).bind' fun _ ↦
      (interpSpec leaves riders cands T (T' := T') hs hb base ρ 0 #v[]).bind' fun y ↦
      if hy : y.length = ρ then
        (Spec.ret (Post := StepPost leaves riders cands data T)
          ⟨children.map (multilinearEval · y), y ++ x⟩).mono
          (fun _ hp ↦ by
            obtain ⟨-, C, hC, hR⟩ := hp
            have hR' : InvalidState C (Gkr.childRelT n μ leaves riders ρ m T ρ)
                (base, vecOf ρ y) := by
              have key : ∀ k, k = ρ → InvalidState C (Gkr.childRelT n μ leaves riders ρ m T k)
                  (base, vecOf k y) →
                  InvalidState C (Gkr.childRelT n μ leaves riders ρ m T ρ) (base, vecOf ρ y) := by
                rintro k rfl h
                exact h
              exact key (0 + ρ) (Nat.zero_add ρ) (by simpa using hR)
            have hR'' : InvalidState C (Gkr.stepOutT n μ leaves riders ρ m T)
                (Gkr.interpDone n ρ m (base, vecOf ρ y)) := fun o ho hin ↦
              hR' o ho ((Gkr.interpDone_mem_stepOutT_iff n μ leaves riders ρ m T _ o).mp hin)
            rw [interpDone_eq n data x y children hy hq.2.1 hq.2.2] at hR''
            exact ⟨by simp [hy, hq.1]; omega, by simp [hq.2.1], C, hC, hR''⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else specOfFalse fun _ hp ↦ hy hp.1
    else specOfFalse fun _ hp ↦ hq ⟨by have := hp.2.2.1; simpa using this, hp.1,
      fun c hc ↦ by have := hp.2.1 c hc; have := Nat.one_le_two_pow (n := ρ); omega⟩).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (grindEntry_le _ _ |>.trans (by simp)) le_rfl)
  else specOfFalse fun _ hp ↦ hs' ⟨hp.1, hp.2.1⟩

end Step

/-! ## The walk -/

section Walk

variable {ι : Type} {Ω : ι → Type} [∀ i, OracleInterface (Ω i)] {X : Type} {n μ : ℕ}
  (leaves : X → (∀ i, Ω i) → Fin n → CMlPolynomialEval E μ)
  (riders : X → (∀ i, Ω i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (cands : List Ev → Option (Set (∀ i, Ω i))) (data : X)

/-- The radix exponent of the next step with `r` layers left: `1` when `r` is odd, `2` otherwise. -/
def ρOf (r : ℕ) : ℕ := if r % 2 = 1 then 1 else 2

theorem ρOf_le {r : ℕ} (hr : r ≠ 0) : ρOf r ≤ r := by
  unfold ρOf; split_ifs <;> omega

theorem ρOf_le_two (r : ℕ) : ρOf r ≤ 2 := by
  unfold ρOf; split_ifs <;> omega

/-- The rider tracker of the next step: progressive at the last step, constant before. -/
def trackOf (r m : ℕ) (h : m + r = μ) : Gkr.RiderTrack μ riders (ρOf r) m :=
  if hl : r = ρOf r then Gkr.progTrack μ riders (ρOf r) m (by omega)
  else Gkr.constTrack μ riders (ρOf r) m

/-- **The walk's invalid state** with `r` layers left at layer `m`: on the argument's output
relation when none is left; on the layer relation otherwise, where the next step starts. -/
def LayersPre (r m : ℕ) (_h : m + r = μ) (s : GkrState) (hist : List Ev) : Prop :=
  if r = 0 then
    s.point.length = μ ∧ s.values.length = n ∧
      HistoryInvalidState cands (Gkr.relOut n μ leaves riders) (layerStmtOf n data μ s) hist
  else StepPre (m := m) leaves riders cands data s hist

/-- The entry error of the walk with `r` layers left: the next step's combiner, or the
continuation error `τ` when none is left. -/
noncomputable def nextError (L₀ r : ℕ) (τ : ℝ≥0∞) : ℝ≥0∞ := if r = 0 then τ else lambdaError n L₀

omit [∀ i, OracleInterface (Ω i)] in
/-- The invalid state after a step is the walk's invalid state with the layers it leaves. -/
theorem layersPre_of_stepPost (r m : ℕ) (h : m + r = μ) (hr : r ≠ 0) (s : GkrState)
    (hist : List Ev) (hp : StepPost leaves riders cands data (trackOf riders r m h) s hist) :
    LayersPre leaves riders cands data (r - ρOf r) (m + ρOf r)
      (by have := ρOf_le hr; omega) s hist := by
  obtain ⟨hl, hv, C, hC, hR⟩ := hp
  unfold LayersPre
  split_ifs with h0
  · have hlast : r = ρOf r := by have := ρOf_le hr; omega
    have hm : m + ρOf r = μ := by omega
    unfold trackOf at hR
    rw [dite_eq_left hlast] at hR
    refine ⟨by omega, hv, C, hC, fun o ho hin ↦ hR o ho ?_⟩
    have hvec : Vector.cast hm (vecOf (m + ρOf r) s.point) = vecOf μ s.point := by
      apply Vector.ext
      intro k hk
      simp [vecOf]
    refine (Gkr.stepOutT_progTrack_iff n μ leaves riders (ρOf r) m hm _ o).mpr ?_
    simpa only [layerStmtOf, hvec] using hin
  · have hlast : ¬ r = ρOf r := by omega
    unfold trackOf at hR
    rw [dite_eq_right hlast] at hR
    exact ⟨hl, hv, C, hC, fun o ho hin ↦ hR o ho
      ((Gkr.stepOutT_constTrack_iff n μ leaves riders (ρOf r) m _ o).mpr hin)⟩

omit [∀ i, OracleInterface (Ω i)] in
/-- The walk's invalid state depends on the layer counts, not on how they are written. -/
theorem layersPre_congr {r r' m m' : ℕ} (hr : r = r') (hm : m = m') {h : m + r = μ}
    {h' : m' + r' = μ} {s : GkrState} {hist : List Ev}
    (hp : LayersPre leaves riders cands data r m h s hist) :
    LayersPre leaves riders cands data r' m' h' s hist := by
  subst hr hm
  exact hp

variable {εmax τ : ℝ≥0∞}

theorem lambdaError_le {L₀ : ℕ} (hlam : interpEntry L₀ 2 (lambdaError n L₀) ≤ εmax) :
    lambdaError n L₀ + 0 ≤ εmax := by
  rw [add_zero]
  exact (le_interpEntry _ _ _).trans hlam

open Classical in
/-- **The walk's next step** with `r ≠ 0` layers left: radix `2 ^ ρOf r`, from the walk's invalid
state to the walk's invalid state with `r - ρOf r` layers left. -/
noncomputable def walkStepSpec {L₀ : ℕ} (hn : n ≠ 0) (hs : CandsStable cands)
    (hb : CandsBounded cands L₀) (he : roundError L₀ 4 ≤ εmax)
    (hlam : interpEntry L₀ 2 (lambdaError n L₀) ≤ εmax) (hτ : interpEntry L₀ 2 τ ≤ εmax)
    (r m : ℕ) (h : m + r = μ) (hr : r ≠ 0) (last : Bool) (s : GkrState) :
    Spec (gkrStep n (ρOf r) last s) (LayersPre leaves riders cands data r m h s)
      (fun s' ↦ LayersPre leaves riders cands data (r - ρOf r) (m + ρOf r)
        (by have := ρOf_le hr; omega) s') εmax (lambdaError n L₀)
      (nextError (n := n) L₀ (r - ρOf r) τ) :=
  (stepSpec leaves riders cands data (trackOf riders r m h)
    (T' := nextError (n := n) L₀ (r - ρOf r) τ) hn hs hb (by have := ρOf_le hr; omega)
    (le_trans (by simpa using roundError_mono L₀ (Nat.pow_le_pow_right (by norm_num)
      (ρOf_le_two r))) he)
    (lambdaError_le hlam)
    (by
      unfold nextError
      split_ifs
      · exact (interpEntry_mono L₀ (ρOf_le_two r) le_rfl).trans hτ
      · exact (interpEntry_mono L₀ (ρOf_le_two r) le_rfl).trans hlam)
    last s).mono
    (fun hist hp ↦ by unfold LayersPre at hp; simpa [hr] using hp)
    (fun s' hist hp ↦ layersPre_of_stepPost leaves riders cands data r m h hr s' hist hp)
    le_rfl le_rfl le_rfl

/-- **The wire's GKR walk** with `r` layers left at layer `m`: from the walk's invalid state to the
invalid state on the argument's output relation. Its entry error is the first step's combiner, or
the continuation error `τ` when no layer is left. -/
noncomputable def gkrLayersSpec {L₀ : ℕ} (hn : n ≠ 0) (hs : CandsStable cands)
    (hb : CandsBounded cands L₀) (he : roundError L₀ 4 ≤ εmax)
    (hlam : interpEntry L₀ 2 (lambdaError n L₀) ≤ εmax) (hτ : interpEntry L₀ 2 τ ≤ εmax) :
    (r m : ℕ) → (h : m + r = μ) → (s : GkrState) →
      Spec (gkrLayers n r s) (LayersPre leaves riders cands data r m h s)
        (fun s' ↦ LayersPre leaves riders cands data 0 μ (by simp) s') εmax
        (nextError (n := n) L₀ r τ) τ
  | 0, m, h, s =>
    (Spec.ret (Post := fun s' ↦ LayersPre leaves riders cands data 0 μ (by simp) s') s).mono
      (fun _ hp ↦ by unfold LayersPre at hp ⊢; simpa using hp) (fun _ _ h ↦ h) le_rfl
      (by simp [nextError]) le_rfl
  | 1, m, h, s =>
    ((walkStepSpec leaves riders cands data hn hs hb he hlam hτ 1 m h one_ne_zero true s).bind'
      fun s' ↦ (gkrLayersSpec hn hs hb he hlam hτ 0 (m + 1) (by omega) s').mono
        (fun _ hp ↦ layersPre_congr leaves riders cands data (by simp [ρOf]) (by simp [ρOf]) hp)
        (fun _ _ h ↦ h) le_rfl (by simp [nextError, ρOf]) le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp [nextError]) le_rfl
  | r + 2, m, h, s =>
    Spec.ite
      (fun hodd ↦
        have hρ : ρOf (r + 2) = 1 := by simp [ρOf, hodd]
        Spec.congr (by rw [hρ])
          (((walkStepSpec leaves riders cands data hn hs hb he hlam hτ (r + 2) m h (by omega)
            false s).bind' fun s' ↦
              (gkrLayersSpec hn hs hb he hlam hτ (r + 1) (m + 1) (by omega) s').mono
              (fun _ hp ↦ layersPre_congr leaves riders cands data (by rw [hρ]; omega)
                (by rw [hρ]) hp)
              (fun _ _ h ↦ h) le_rfl (le_of_eq (by rw [hρ]; rfl)) le_rfl).mono
            (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp [nextError]) le_rfl))
      (fun heven ↦
        have hρ : ρOf (r + 2) = 2 := by
          have : r % 2 = 0 := by omega
          simp [ρOf, this]
        Spec.congr (by rw [hρ])
          (((walkStepSpec leaves riders cands data hn hs hb he hlam hτ (r + 2) m h (by omega)
            (decide (r = 0)) s).bind' fun s' ↦
              (gkrLayersSpec hn hs hb he hlam hτ r (m + 2) (by omega) s').mono
              (fun _ hp ↦ layersPre_congr leaves riders cands data (by rw [hρ]; omega)
                (by rw [hρ]) hp)
              (fun _ _ h ↦ h) le_rfl (le_of_eq (by rw [hρ]; rfl)) le_rfl).mono
            (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp [nextError]) le_rfl))

end Walk

/-! ## The claim reduction -/

section Reduction

variable {W O : Type} {n μ : ℕ} (leaves : W → O → Fin n → CMlPolynomialEval E μ)
  (riders : W → O → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

/-- The leaves, the oracle read through the public data. -/
def leavesD : W × O → (∀ i, NoOracle i) → Fin n → CMlPolynomialEval E μ :=
  fun x _ ↦ leaves x.1 x.2

/-- The riders, the oracle read through the public data. -/
def ridersD : W × O → (∀ i, NoOracle i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ) :=
  fun x _ ↦ riders x.1 x.2

/-- At the leaves, a rider on the point's low coordinates of a zero table vanishes: the output
relation at depth `0` is the layer relation's. -/
theorem relOut_iff_layerRel_zero (hμ : μ = 0) (s : Gkr.LayerStmt (W × O) E n μ) :
    ((s, noOracle), ()) ∈ Gkr.relOut n μ (leavesD leaves) (ridersD riders) ↔
      ((s, noOracle), ()) ∈ Gkr.layerRel n μ (leavesD leaves) (ridersD riders) μ := by
  subst hμ
  constructor
  · rintro ⟨hv, hr⟩
    refine ⟨fun r hrm i ↦ ?_, fun t ↦ by rw [layerTable_self]; exact hv t⟩
    obtain ⟨⟨τ, hτ⟩, v⟩ := r
    obtain rfl : τ = 0 := by omega
    have h1 : v.get ⟨0, by norm_num⟩ = 0 := hr _ hrm
    have hi : i = ⟨0, by norm_num⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))
    subst hi
    exact h1
  · rintro ⟨hz, hv⟩
    refine ⟨fun t ↦ by rw [← layerTable_self (leavesD leaves _ _ t)]; exact hv t,
      fun r hrm ↦ ?_⟩
    rw [evalMle_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hz r hrm i, zero_mul]

/-- Read as the protocol's statements, the input relation is the protocol's, and the output
relation at a state is the protocol's output relation. -/
theorem gkrIn_iff (x : W × (Fin n → E)) (o : O) :
    GkrIn leaves riders x o ↔ ((((x.1, o), x.2), noOracle), ()) ∈
      Gkr.relIn n μ (leavesD leaves) (ridersD riders) :=
  Iff.rfl

theorem gkrOut_iff (w : W) (o : O) (s : GkrState) :
    GkrOut leaves riders (w, s.point, s.values) o ↔
      ((layerStmtOf n (w, o) μ s, noOracle), ()) ∈ Gkr.relOut n μ (leavesD leaves) (ridersD riders) :=
  Iff.rfl

/-- The roots as the walk's state are the protocol's statement at layer `0`. -/
theorem layerStmtOf_roots (data : W × O) (roots : Fin n → E) :
    layerStmtOf n data 0 ⟨List.ofFn roots, []⟩ = Gkr.rootStmt n (data, roots) := by
  refine Prod.ext rfl (Prod.ext (Vector.ext fun i hi ↦ absurd hi (Nat.not_lt_zero _)) ?_)
  funext t
  simp [layerStmtOf, valuesFn, Gkr.rootStmt, List.getD_eq_getElem?_getD]

variable {ε τ : ℝ≥0∞}

/-- **Soundness of the grand-product GKR** over `1 ≤ n ≤ 2^64` trees of depth `μ`: in every
context, round-by-round sound from `GkrIn` (every rider table zero, every root its tree's product)
to `GkrOut` (every value its leaves' extension at the point, every rider's extension zero at the
point's low coordinates), the first round within the combiner's error `(n − 1)/|E|` or the
continuation error, every later one within `ε`: each sumcheck round's challenge costs at most
`4/|E|`, and a step's combination challenges with the next step's combiner, or with the
continuation error `τ` after the last step, form one group. -/
theorem gkrReduction_sound (hn : n ≠ 0) (hn64 : n ≤ 2 ^ 64) (he : roundError 1 4 ≤ ε)
    (hlam : interpEntry 1 2 (lambdaError n 1) ≤ ε) (hτ : interpEntry 1 2 τ ≤ ε) :
    (gkrReduction W n μ).Sound (fun _ ↦ True) (GkrIn leaves riders) (GkrOut leaves riders)
      (max (lambdaError n 1) τ) ε τ := by
  refine ClaimReduction.sound_of_spec (fun x o ↦ ?_)
    (fun x ↦ ((ScalarLe.gkrLayers (grindingBits_le_64 (by omega)) μ _).bind fun _ ↦
      .ret _).grind_le)
    (ClaimReduction.ContinuationCovers.of_le (le_max_right _ _) ((le_interpEntry _ _ _).trans hτ))
  refine ((gkrLayersSpec (leavesD leaves) (ridersD riders) candsOne (x.1, o) hn
    (candsStable_const _) candsBounded_one he hlam hτ μ 0 (by simp) ⟨List.ofFn x.2, []⟩).bind'
    fun s ↦ (Spec.ret (Post := fun y _ ↦ ¬ GkrOut leaves riders y o)
      (x.1, s.point, s.values)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl ?_ le_rfl
  · -- The walk ends in the invalid state on the output relation.
    unfold LayersPre at hp
    simp only [↓reduceIte] at hp
    obtain ⟨-, -, hD⟩ := hp
    exact fun hout ↦ (historyInvalidState_one_iff _ _ _).1 hD ((gkrOut_iff leaves riders x.1 o s).1 hout)
  · -- Outside the input relation, the walk starts in an invalid state.
    have hin : ((Gkr.rootStmt n ((x.1, o), x.2), noOracle), ()) ∉
        Gkr.layerRel n μ (leavesD leaves) (ridersD riders) 0 := fun hl ↦
      hp.2 ((gkrIn_iff leaves riders x o).2
        ((Gkr.relIn_iff_layerRel_zero n μ (leavesD leaves) (ridersD riders) _ _).2 hl))
    rw [← layerStmtOf_roots] at hin
    unfold LayersPre
    split_ifs with hμ
    · subst hμ
      refine ⟨rfl, by simp, (historyInvalidState_one_iff _ _ _).2 fun hl ↦ hin ?_⟩
      exact (relOut_iff_layerRel_zero leaves riders rfl _).1 hl
    · exact ⟨rfl, by simp, (historyInvalidState_one_iff _ _ _).2 hin⟩
  · unfold nextError
    split_ifs
    exacts [le_max_right _ _, le_max_left _ _]

end Reduction

end
end Snark.Piop
