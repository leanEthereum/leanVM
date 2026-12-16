module

public import LeanVM.Pcs.Weights.State
public import Spec.Schemes.LeanPcsProver
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two

/-!
# The prover's weight tables are the verifier's weights

The honest prover of leanPCS holds each weight as a whole table in the weight order. This file
proves that its tables are the weights the verifier's state denotes (`WhirState.denote`,
`WhirState.denoteFolded`):

* `Prover.getD_laneWeights`: `laneWeights` cuts a weight of the message into the lane weights
  `Level.laneWeight`;
* `Prover.inputWeights_eq`: the weights of level `0` are those of `inputState`;
* `Prover.roundWeights` is the table the rounds of a level fold (`Prover.sumcheckRounds_eq`), and
  `Prover.sum_eqKernel_mul_roundWeights`: folded at `α`, it is the weight of `roundsState`;
* `Prover.messageWeight_eq`: the weight of the next message is that of `switchState`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile LeanVM.Prover Finset

namespace Prover

/-! ## Lists -/

private theorem getD_toArray (l : List E) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  by_cases h : i < l.length <;> simp [Array.getD, h, List.getD_eq_getElem?_getD]

/-- A list of `n` entries is the list of its entries. -/
private theorem eq_map_range {l : List E} {n : ℕ} {f : ℕ → E} (hlen : l.length = n)
    (h : ∀ t < n, l.getD t 0 = f t) : l = (List.range n).map f := by
  refine List.ext_getElem (by rw [hlen, List.length_map, List.length_range]) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_map, List.getElem_range, ← h i (hlen ▸ h₁), List.getD_eq_getElem _ _ h₁]

/-! ## The lane weights -/

theorem length_laneWeights (level : Level) (message : List E) :
    (laneWeights level message).length = 2 ^ level.fold := by
  rw [laneWeights, messageLanes, List.length_map, List.length_range]

/-- Lane `u` of `laneWeights`: its main cells, zeros on the seed and mask cells, its aux
cells. -/
private theorem getD_laneWeights_eq (level : Level) (message : List E) {u : ℕ}
    (hu : u < 2 ^ level.fold) :
    (laneWeights level message).getD u [] =
      (List.range (2 ^ level.mainVars)).map (fun row ↦
        message.getD (level.messageIndex u row) 0) ++ List.replicate level.seedMaskLen 0 ++
        (List.range level.auxLen).map fun h ↦
          message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0 := by
  rw [laneWeights, messageLanes, getD_map_range _ hu]
  simp only [getD_toArray]

theorem length_getD_laneWeights (level : Level) (message : List E) {u : ℕ}
    (hu : u < 2 ^ level.fold) : ((laneWeights level message).getD u []).length = level.laneLen := by
  rw [getD_laneWeights_eq level message hu]
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
  exact Nat.add_assoc _ _ _

/-- **`laneWeights` cuts a weight of the message into the lane weights**: cell `c` of lane `u`
weighs `Level.laneWeight`. -/
theorem getD_laneWeights (level : Level) (message : List E) {u c : ℕ} (hu : u < 2 ^ level.fold)
    (hc : c < level.laneLen) :
    ((laneWeights level message).getD u []).getD c 0 =
      level.laneWeight (fun t ↦ message.getD t 0) u c := by
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskLen + level.auxLen :=
    (Nat.add_assoc _ _ _).symm
  have hpos := Nat.two_pow_pos level.mainVars
  rw [getD_laneWeights_eq level message hu, Level.laneWeight]
  by_cases hmain : c < 2 ^ level.mainVars
  · rw [ite_eq_left hmain, List.append_assoc,
      List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact hmain),
      getD_map_range _ hmain]
  · rw [ite_eq_right hmain]
    by_cases hseedMask : c < 2 ^ level.mainVars + level.seedMaskLen
    · rw [ite_eq_left hseedMask, List.getD_append _ _ _ _ (by
          rw [List.length_append, List.length_map, List.length_range, List.length_replicate]
          exact hseedMask),
        List.getD_append_right _ _ _ _ (by rw [List.length_map, List.length_range]; omega)]
      simp
    · rw [ite_eq_right hseedMask, List.getD_append_right _ _ _ _ (by
          rw [List.length_append, List.length_map, List.length_range, List.length_replicate]
          omega),
        List.length_append, List.length_map, List.length_range, List.length_replicate,
        getD_map_range _ (by omega)]
      congr 2
      omega

/-- The lane weights read the weight of the message on its entries only. -/
theorem _root_.LeanPcs.Level.laneWeight_congr (level : Level) {W W' : ℕ → E}
    (h : ∀ t < (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold, W t = W' t) {u c : ℕ}
    (hu : u < 2 ^ level.fold) (hc : c < level.laneLen) :
    level.laneWeight W u c = level.laneWeight W' u c := by
  have hlen : level.laneLen = 2 ^ level.mainVars + level.seedMaskLen + level.auxLen :=
    (Nat.add_assoc _ _ _).symm
  have hpos := Nat.two_pow_pos level.mainVars
  have hentry : ∀ row < 2 ^ level.mainVars + level.auxLen,
      W (level.messageIndex u row) = W' (level.messageIndex u row) := fun row hrow ↦ by
    refine h _ (lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrow)))
    rw [Level.messageIndex, Nat.succ_mul]
    omega
  unfold Level.laneWeight
  split_ifs
  · exact hentry _ (by omega)
  · rfl
  · exact hentry _ (by omega)

/-! ## Level `0` -/

/-- A linear combination of vectors of `length` entries, from any first vector: entry `t` is the
weighted sum of the entries `t`. -/
private theorem foldl_linearCombination (length : ℕ) :
    ∀ (l : List (E × List E)) (init : List E), init.length = length →
      (∀ pair ∈ l, pair.2.length = length) →
      (l.foldl (fun sum pair ↦ List.zipWith (· + ·) sum (pair.2.map (pair.1 * ·))) init).length =
          length ∧
        ∀ t < length,
          (l.foldl (fun sum pair ↦ List.zipWith (· + ·) sum (pair.2.map (pair.1 * ·))) init).getD
              t 0 = init.getD t 0 + (l.map fun pair ↦ pair.1 * pair.2.getD t 0).sum
  | [], init, hinit, _ => ⟨hinit, fun t _ ↦ by simp⟩
  | pair :: l, init, hinit, hl => by
    have hpair : pair.2.length = length := hl pair List.mem_cons_self
    have hlen : (List.zipWith (· + ·) init (pair.2.map (pair.1 * ·))).length = length := by
      rw [List.length_zipWith, List.length_map, hinit, hpair, min_self]
    obtain ⟨h1, h2⟩ := foldl_linearCombination length l _ hlen
      fun other hother ↦ hl other (List.mem_cons_of_mem _ hother)
    refine ⟨h1, fun t ht ↦ ?_⟩
    rw [List.foldl_cons, h2 t ht, getD_zipWith_add _ _ (by omega)
      (by rw [List.length_map, hpair]; exact ht), getD_map_mul_left, List.map_cons, List.sum_cons,
      add_assoc]

/-- **The prover's weights of level `0` are the verifier's**: `inputWeights` cuts the weight that
`inputState` denotes into the lanes. -/
private theorem linearCombination_eq (coefficients : List E) (vectors : List (List E))
    (length : ℕ) :
    linearCombination coefficients vectors length = (List.zip coefficients vectors).foldl
      (fun sum pair ↦ List.zipWith (· + ·) sum (pair.2.map (pair.1 * ·)))
      (List.replicate length 0) := rfl

theorem inputWeights_eq {n : ℕ} {level : Level} (claims : List (List E × E)) (epsilon : E)
    (hclaims : ∀ claim ∈ claims, claim.1.length = n) (hvars : level.fold + level.mainVars = n) :
    inputWeights level claims epsilon =
      laneWeights level ((List.range (2 ^ n)).map ((inputState claims epsilon).denote level)) := by
  have hvectors : ∀ pair ∈ List.zip (powers epsilon claims.length) (claims.map (eqKernel ·.1)),
      pair.2.length = 2 ^ n := fun pair hpair ↦ by
    obtain ⟨claim, hclaim, hpoint⟩ :=
      List.mem_map.mp (List.of_mem_zip (a := pair.1) (b := pair.2) hpair).2
    rw [← hpoint, eqKernel_length, hclaims claim hclaim]
  obtain ⟨hlen, hget⟩ := foldl_linearCombination (2 ^ n) _ (List.replicate (2 ^ n) 0)
    (List.length_replicate ..) hvectors
  have htable : linearCombination (powers epsilon claims.length) (claims.map (eqKernel ·.1))
      (2 ^ n) = (List.range (2 ^ n)).map ((inputState claims epsilon).denote level) := by
    rw [linearCombination_eq]
    refine eq_map_range hlen fun t ht ↦ ?_
    rw [denote_inputState claims epsilon hclaims hvars, ite_eq_left ht, hget t ht,
      show (List.replicate (2 ^ n) (0 : E)).getD t 0 = 0 by simp, zero_add]
    exact weightedSum_map (powers epsilon claims.length) claims (eqKernel ·.1) fun vector ↦
      vector.getD t 0
  rw [inputWeights, hvars, htable]

/-! ## The rounds -/

/-- **The lane weights that the rounds of a level fold**: `ε W_u + sl_U(u, m)` on lane `u`, from
the claim weights `W_u`, with `sl_U(u, m)` zero outside the mask cells. -/
def roundWeights (level : Level) (weights : List (List E)) (epsilon : E) : List (List E) :=
  weights.zipIdx.map fun (weight, u) ↦
    let paddedMaskWeight := List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
      laneMaskWeight level u ++ List.replicate level.auxLen 0
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      paddedMaskWeight

theorem sumcheckRounds_eq (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) :
    sumcheckRounds level lanes weightsOf = (do
      let maskStart := 2 ^ level.mainVars + level.seedLen
      let mask := fun lane : List E ↦ (lane.drop maskStart).take level.maskLen
      Script.sendE (sumE (lanes.zipIdx.map fun (lane, u) ↦
        dot (laneMaskWeight level u) (mask lane)))
      let epsilon ← Script.sampleE
      foldRoundsA level.fold (cellMajor (roundWeights level (weightsOf epsilon) epsilon))
        (cellMajor lanes)) := rfl

theorem length_roundWeights (level : Level) (weights : List (List E)) (epsilon : E) :
    (roundWeights level weights epsilon).length = weights.length := by
  rw [roundWeights, List.length_map, List.length_zipIdx]

/-- The mask weight of a lane, padded to the lane, is the mask weight on its cells. -/
private theorem getD_paddedMaskWeight (level : Level) (hmask : level.MaskOK) (sum : E) (c : ℕ) :
    (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ maskWeight level.maskLen sum ++
      List.replicate level.auxLen 0).getD c 0 = level.maskCell sum c := by
  have hmaskLen : (maskWeight level.maskLen sum).length = level.maskLen := by
    rw [length_maskWeight _ _ hmask.2]
    have := hmask.1
    omega
  rw [Level.maskCell]
  by_cases hstart : 2 ^ level.mainVars + level.seedLen ≤ c
  · rw [ite_eq_left hstart]
    by_cases hin : c < 2 ^ level.mainVars + level.seedLen + level.maskLen
    · rw [List.getD_append _ _ _ _ (by
          rw [List.length_append, List.length_replicate, hmaskLen]; exact hin),
        List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; exact hstart),
        List.length_replicate]
    · rw [List.getD_append_right _ _ _ _ (by
          rw [List.length_append, List.length_replicate, hmaskLen]; omega),
        List.getD_eq_default (maskWeight level.maskLen sum) _ (by rw [hmaskLen]; omega)]
      simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right hstart, List.append_assoc,
      List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega)]
    simp [List.getD_eq_getElem?_getD]

private theorem length_paddedMaskWeight (level : Level) (hmask : level.MaskOK) (sum : E) :
    (List.replicate (2 ^ level.mainVars + level.seedLen) (0 : E) ++ maskWeight level.maskLen sum ++
      List.replicate level.auxLen 0).length = level.laneLen := by
  have := hmask.1
  rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate,
    length_maskWeight _ _ hmask.2]
  unfold Level.laneLen Level.seedMaskAuxLen Level.seedMaskLen
  omega

/-- Lane `u` of `roundWeights`: `ε` times the claim weight, plus the padded mask weight. -/
private theorem getD_roundWeights_eq (level : Level) (weights : List (List E)) (epsilon : E)
    {u : ℕ} (hu : u < weights.length) :
    (roundWeights level weights epsilon).getD u [] =
      List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry)
        (weights.getD u [])
        (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
          maskWeight level.maskLen (sumE (selectorPoint u level.fold)) ++
          List.replicate level.auxLen 0) := by
  rw [roundWeights, List.getD_eq_getElem _ _ (by
    rw [List.length_map, List.length_zipIdx]; exact hu), List.getElem_map, List.getElem_zipIdx,
    Nat.zero_add, List.getD_eq_getElem _ _ hu]
  rfl

/-- Cell `c` of lane `u` of `roundWeights` on the lane weights of a message weight `W`:
`ε W_u[c] + sl_U(u, m)[c]`. -/
theorem getD_roundWeights (level : Level) (hmask : level.MaskOK) (message : List E) (epsilon : E)
    {u c : ℕ} (hu : u < 2 ^ level.fold) (hc : c < level.laneLen) :
    ((roundWeights level (laneWeights level message) epsilon).getD u []).getD c 0 =
      epsilon * level.laneWeight (fun t ↦ message.getD t 0) u c +
        level.maskCell (sumE (selectorPoint u level.fold)) c := by
  have hlane := length_getD_laneWeights level message hu
  have hpadded : (List.replicate (2 ^ level.mainVars + level.seedLen) (0 : E) ++
      maskWeight level.maskLen (sumE (selectorPoint u level.fold)) ++
      List.replicate level.auxLen 0).length = level.laneLen :=
    length_paddedMaskWeight level hmask _
  rw [getD_roundWeights_eq level _ epsilon (by rw [length_laneWeights]; exact hu),
    List.getD_eq_getElem _ _ (by rw [List.length_zipWith, hlane, hpadded, min_self]; exact hc),
    List.getElem_zipWith, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
    getD_laneWeights level message hu hc, getD_paddedMaskWeight level hmask]

theorem length_getD_roundWeights (level : Level) (hmask : level.MaskOK) (message : List E)
    (epsilon : E) {u : ℕ} (hu : u < 2 ^ level.fold) :
    ((roundWeights level (laneWeights level message) epsilon).getD u []).length =
      level.laneLen := by
  rw [getD_roundWeights_eq level _ epsilon (by rw [length_laneWeights]; exact hu),
    List.length_zipWith, length_getD_laneWeights level message hu,
    length_paddedMaskWeight level hmask, min_self]

/-- **The prover's weights of the rounds, folded at `α`, are the verifier's weight after the
rounds**, when the message weight `message` is the weight the state denotes before them. -/
theorem sum_eqKernel_mul_roundWeights {n : ℕ} {level : Level} {s : WhirState}
    (hs : s.Before n level) (hmask : level.MaskOK) (epsilon : E) {alphas : List E}
    (halphas : alphas.length = level.fold) (claim : E) {message : List E}
    (hmessage : ∀ t < (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold,
      message.getD t 0 = s.denote level t) {c : ℕ} (hc : c < level.laneLen) :
    ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 *
        ((roundWeights level (laneWeights level message) epsilon).getD u []).getD c 0 =
      (roundsState level s epsilon alphas claim).denoteFolded level c := by
  rw [denoteFolded_roundsState_eq_fold hs hmask epsilon halphas claim hc]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  rw [getD_roundWeights level hmask message epsilon hu' hc,
    level.laneWeight_congr (W := fun t ↦ message.getD t 0) hmessage hu' hc]

/-! ## The code switch -/

/-- Entry `c` of the weight order is entry `coefficientIndex c` of the coefficients. -/
theorem getD_toWeightOrder {A : Type} (level : Level) (coefficients : List A) (a : A) (c : ℕ)
    (hl : coefficients.length = level.laneLen) :
    (toWeightOrder level coefficients).getD c a =
      coefficients.getD (level.coefficientIndex c) a := by
  unfold Level.laneLen Level.seedMaskAuxLen at hl
  unfold toWeightOrder Level.coefficientIndex
  generalize 2 ^ level.mainVars = main at hl ⊢
  have h1 : ((coefficients.drop level.seedMaskLen).take main).length = main := by
    rw [List.length_take, List.length_drop]
    omega
  have h2 : (coefficients.take level.seedMaskLen).length = level.seedMaskLen := by
    rw [List.length_take]
    omega
  simp only [List.getD_eq_getElem?_getD]
  congr 1
  split_ifs with hc1 hc2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hc1,
      List.getElem?_drop]
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), h1, List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, h1, h2,
      List.getElem?_drop]
    congr 1
    omega

theorem length_toWeightOrder {A : Type} (level : Level) (coefficients : List A)
    (hl : coefficients.length = level.laneLen) :
    (toWeightOrder level coefficients).length = level.laneLen := by
  unfold Level.laneLen Level.seedMaskAuxLen at hl ⊢
  unfold toWeightOrder
  generalize 2 ^ level.mainVars = main at hl ⊢
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- The powers from `c acc` are `c` times the powers from `acc`. -/
private theorem powersFrom_mul (c base : E) : ∀ (count : ℕ) (acc : E),
    powersFrom (c * acc) base count = (powersFrom acc base count).map (c * ·)
  | 0, _ => rfl
  | count + 1, acc => by
    change (c * acc) :: powersFrom (c * acc * base) base count =
      (c * acc) :: (powersFrom (acc * base) base count).map (c * ·)
    rw [mul_assoc, powersFrom_mul c base count]

/-- A left fold that adds the row of each query with its weight: entry `t` is the weighted sum of
the entries `t` of the rows. -/
private theorem foldl_queryRows {α : Type} (n : ℕ) (row : α → List K) :
    ∀ (l : List (E × α)) (init : List E), init.length = n →
      (∀ pair ∈ l, (row pair.2).length = n) →
      (l.foldl (fun total pair ↦
        List.zipWith (fun w b ↦ w + pair.1 * ofK b) total (row pair.2)) init).length = n ∧
      ∀ t < n, (l.foldl (fun total pair ↦
        List.zipWith (fun w b ↦ w + pair.1 * ofK b) total (row pair.2)) init).getD t 0 =
          init.getD t 0 + (l.map fun pair ↦ pair.1 * ofK ((row pair.2).getD t 0)).sum
  | [], init, hinit, _ => ⟨hinit, fun t _ ↦ by simp⟩
  | pair :: l, init, hinit, hl => by
    have hpair : (row pair.2).length = n := hl pair List.mem_cons_self
    have hlen : (List.zipWith (fun w b ↦ w + pair.1 * ofK b) init (row pair.2)).length = n := by
      rw [List.length_zipWith, hinit, hpair, min_self]
    obtain ⟨h1, h2⟩ := foldl_queryRows n row l _ hlen
      fun other hother ↦ hl other (List.mem_cons_of_mem _ hother)
    refine ⟨h1, fun t ht ↦ ?_⟩
    rw [List.foldl_cons, h2 t ht, List.getD_eq_getElem _ _ (by rw [hlen]; exact ht),
      List.getElem_zipWith, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, List.map_cons,
      List.sum_cons, add_assoc]

private theorem messageWeight_eq_append (level : Level) (weight oodPoint betas : List E) (lam : E)
    (queries : List ℕ) :
    messageWeight level weight oodPoint betas lam queries =
      (List.zip (powersFrom (lam * lam) lam queries.length) queries).foldl
        (fun total pair ↦ List.zipWith (fun w b ↦ w + pair.1 * ofK b) total
          (toWeightOrder level (novelBasis (subspaceAtLeaf level pair.2) level.laneLen)))
        (List.zipWith (fun w ood ↦ w + lam * ood) weight
          ((eqKernel oodPoint).take level.laneLen)) ++ betas.map (lam * ·) := rfl

/-- **The prover's weight of the next message is the verifier's**: `messageWeight` on the weight
that the state denotes after the rounds is the weight that `switchState` denotes. -/
theorem messageWeight_eq {n : ℕ} {level next : Level} {s : WhirState} (hs : s.After n level)
    (hswitch : level.Switch next) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) :
    messageWeight level ((List.range level.laneLen).map (s.denoteFolded level)) oodPoint betas lam
        queries =
      (List.range (level.laneLen + level.padLen)).map
        ((switchState level s oodPoint betas lam queries claim).denote next) := by
  have hbasis : ∀ x : ℕ,
      (novelBasis (subspaceAtLeaf level x) level.laneLen).length = level.laneLen := fun x ↦ by
    rw [length_novelBasis, level.length_subspaceAtLeaf]
    exact min_eq_left level.laneLen_le
  have hinit : (List.zipWith (fun w ood ↦ w + lam * ood)
      ((List.range level.laneLen).map (s.denoteFolded level))
      ((eqKernel oodPoint).take level.laneLen)).length = level.laneLen := by
    rw [List.length_zipWith, List.length_map, List.length_range, List.length_take,
      eqKernel_length, hood, min_eq_left level.laneLen_le, min_self]
  obtain ⟨hlen, hget⟩ := foldl_queryRows level.laneLen
    (fun x ↦ toWeightOrder level (novelBasis (subspaceAtLeaf level x) level.laneLen))
    (List.zip (powersFrom (lam * lam) lam queries.length) queries) _ hinit
    fun pair _ ↦ length_toWeightOrder level _ (hbasis pair.2)
  have hpowers : powersFrom (lam * lam) lam queries.length =
      (powers lam queries.length).map (lam * lam * ·) := by
    rw [powers, ← powersFrom_mul, mul_one]
  rw [messageWeight_eq_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine eq_map_range hlen fun t ht ↦ ?_
    have hinitGet : (List.zipWith (fun w ood ↦ w + lam * ood)
        ((List.range level.laneLen).map (s.denoteFolded level))
        ((eqKernel oodPoint).take level.laneLen)).getD t 0 =
        s.denoteFolded level t + lam * (eqKernel oodPoint).getD t 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hinit]; exact ht), List.getElem_zipWith,
        List.getElem_map, List.getElem_range, List.getElem_take,
        List.getD_eq_getElem (eqKernel oodPoint) 0]
    have hsum : weightedSum (powersFrom (lam * lam) lam queries.length) queries (fun x ↦
        ofK ((toWeightOrder level (novelBasis (subspaceAtLeaf level x) level.laneLen)).getD t 0)) =
        lam * lam * weightedSum (powers lam queries.length) (queries.map (subspaceAtLeaf level))
          fun what ↦ ofK (basisAt what (level.coefficientIndex t)) := by
      rw [hpowers, weightedSum_map_weights, weightedSum_map]
      congr 1
      refine weightedSum_congr (powers lam queries.length) queries fun x _ ↦ ?_
      rw [Function.comp_apply, getD_toWeightOrder level _ 0 t (hbasis x),
        getD_novelBasis (level.coefficientIndex_lt ht) (by
          rw [level.length_subspaceAtLeaf]
          exact lt_of_lt_of_le (level.coefficientIndex_lt ht) level.laneLen_le)]
    rw [hget t ht, hinitGet,
      denote_switchState hs hswitch hood betas lam queries claim (by omega), ite_eq_left ht,
      ← hsum]
    rfl
  · refine eq_map_range (by rw [List.length_map, hbetas]) fun j hj ↦ ?_
    rw [Function.comp_apply, denote_switchState hs hswitch hood betas lam queries claim (by omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left, getD_map_mul_left]

end Prover

end LeanPcs

end
