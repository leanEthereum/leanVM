module

public import LeanVM.Pcs.Zk.Shift.Tables
public import LeanVM.Pcs.Weights.Prover
import LeanVM.Prover.Mle
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One level of the shift lemma

The linear identities of a level of leanPCS's honest prover, on its own tables, for all data
(design of ZOOK Construction 11.1, steps 1 to 4).

* **The claim of the rounds** (`tableDot_roundTables`): on the weights `ε W_u + sl_U(u, m)` and
  the lanes it is `ε Σ_u ⟨W_u, lane_u⟩ + μ̃`, and the lane weights of a message weight against the
  lanes of a message give the dot product of the two (`lanesDot_laneWeights`): the seed and mask
  cells weigh zero.
* **The lane polynomial at a leaf** (`leafEval`) is linear in the lane (`leafEval_map_mul`,
  `leafEval_fold`).
* **The fold step** (`fold_step`): if the claim is zero, the mask sum is zero and the rounds send
  zeros, then `⟨W', F⟩ = 0`, and `P_F` is zero at each leaf where every lane polynomial is.
* **The weight of the next message** (`dot_messageWeight_eq_zero`): if `⟨W', F⟩ = 0`, the
  out-of-domain value is zero and `P_F` is zero at the queried leaves, the next message `F`, then
  the pad, has a zero dot product with its weight.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover Finset

/-! ## Lanes and their weights -/

/-- **Lanes of a level's shape**: `2^(ℓ_i)` lists of `laneLen` cells. -/
def LanesShape (level : Level) (lanes : List (List E)) : Prop :=
  lanes.length = 2 ^ level.fold ∧ ∀ lane ∈ lanes, lane.length = level.laneLen

theorem LanesShape.length_getD {level : Level} {lanes : List (List E)}
    (h : LanesShape level lanes) {u : ℕ} (hu : u < 2 ^ level.fold) :
    (lanes.getD u []).length = level.laneLen := by
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact hu)]
  exact h.2 _ (List.getElem_mem _)

/-- The lanes of a level have its shape. -/
theorem lanesShape_levelLanes (level : Level) (message : Array E) (seeds sigma : List (List E))
    (hseeds : Mask.SeedShape level seeds) (hsigma : Mask.SigmaShape level sigma) :
    LanesShape level (Prover.levelLanes level message ⟨seeds, sigma⟩) :=
  ⟨Mask.length_levelLanes level message seeds sigma,
    Mask.levelLanes_lane_length level message seeds sigma hseeds hsigma⟩

/-- The lane weights of a level have its shape. -/
theorem lanesShape_laneWeights (level : Level) (W : List E) :
    LanesShape level (Prover.laneWeights level W) :=
  ⟨Mask.laneWeights_length level W, Mask.laneWeights_lane_length level W⟩

/-- `Σ_u ⟨W_u, lane_u⟩`, the lanes against their weights. -/
def lanesDot (level : Level) (weights lanes : List (List E)) : E :=
  ∑ u ∈ range (2 ^ level.fold), dot (weights.getD u []) (lanes.getD u [])

/-- **The lane weights of a message weight against the lanes of a message**: the dot product of
the weight and the message. The seed and mask cells weigh zero. -/
theorem lanesDot_laneWeights (level : Level) (W : List E) (message : Array E)
    (seeds sigma : List (List E)) (hseeds : Mask.SeedShape level seeds)
    (hsigma : Mask.SigmaShape level sigma)
    (hW : W.length ≤ (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold) :
    lanesDot level (Prover.laneWeights level W) (Prover.levelLanes level message ⟨seeds, sigma⟩) =
      dot W message.toList := by
  have key : ∀ u ∈ range (2 ^ level.fold),
      dot ((Prover.laneWeights level W).getD u [])
          ((Prover.levelLanes level message ⟨seeds, sigma⟩).getD u []) =
        ∑ row ∈ range (2 ^ level.mainVars + level.auxLen),
          W.getD (row * 2 ^ level.fold + u) 0 * message.toList.getD (row * 2 ^ level.fold + u) 0 := by
    intro u hu
    have hu' := mem_range.mp hu
    have hmask := (Mask.laneMask_spec level.fold u hu' sigma level.maskLen hsigma.length_getD).1
    rw [Prover.laneWeights, Prover.levelLanes, Mask.messageLanes_getD _ _ _ _ hu',
      Mask.messageLanes_getD _ _ _ _ hu',
      dot_append (by
        simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
          hseeds u hu', hmask, Level.seedMaskLen]),
      dot_append (by simp only [List.length_map, List.length_range]), dot_replicate_zero,
      dot_map_range, dot_map_range, add_zero, sum_range_add]
    simp only [LeanVM.Prover.getD_toList, Level.messageIndex]
  rw [lanesDot, sum_congr rfl key]
  exact (sum_range_sum_range (2 ^ level.mainVars + level.auxLen) (2 ^ level.fold)
    fun t ↦ W.getD t 0 * message.toList.getD t 0).trans (dot_eq_sum_range _ _ _ (Or.inl hW)).symm

/-! ## The claim of the rounds -/

/-- The claim of two tables of cells side by side: the lanes against their weights. -/
theorem tableDot_cellMajor (k len : ℕ) (weights lanes : List (List E))
    (hw : weights.length = 2 ^ k) (hwl : ∀ l ∈ weights, l.length = len)
    (hl : lanes.length = 2 ^ k) (hll : ∀ l ∈ lanes, l.length = len) :
    tableDot (len * 2 ^ k) (Prover.cellMajor weights) (Prover.cellMajor lanes) =
      ∑ u ∈ range (2 ^ k), dot (weights.getD u []) (lanes.getD u []) := by
  obtain ⟨-, hfw⟩ := Mask.cellMajor_spec k len weights hw hwl
  obtain ⟨-, hfl⟩ := Mask.cellMajor_spec k len lanes hl hll
  have hterm : ∀ i ∈ range (len * 2 ^ k),
      (Prover.cellMajor weights).getD i 0 * (Prover.cellMajor lanes).getD i 0 =
        (fun e u ↦ (weights.getD u []).getD e 0 * (lanes.getD u []).getD e 0)
          (i / 2 ^ k) (i % 2 ^ k) := fun i _ ↦ by
    have h₁ : (Prover.cellMajor weights).getD i 0 =
        Mask.flat k (fun e u ↦ (weights.getD u []).getD e 0) i := congrFun hfw i
    have h₂ : (Prover.cellMajor lanes).getD i 0 =
        Mask.flat k (fun e u ↦ (lanes.getD u []).getD e 0) i := congrFun hfl i
    rw [h₁, h₂]
    rfl
  rw [tableDot, sum_congr rfl hterm, Mask.sum_range_mul len (2 ^ k) fun e u ↦
    (weights.getD u []).getD e 0 * (lanes.getD u []).getD e 0, sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  have hlen : (weights.getD u []).length = len := by
    rw [List.getD_eq_getElem _ _ (by rw [hw]; exact mem_range.mp hu)]
    exact hwl _ (List.getElem_mem _)
  rw [dot_eq_sum_range _ _ len (Or.inl hlen.le)]

/-- The weights of the rounds have the level's shape. -/
theorem lanesShape_roundWeights (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (weights : List (List E)) (hw : LanesShape level weights) (epsilon : E) :
    LanesShape level (roundWeights level weights epsilon) := by
  refine ⟨by rw [roundWeights, List.length_map, List.length_zipIdx, hw.1], fun l hl ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
  have hu' : u < weights.length := by simpa [roundWeights] using hu
  simp only [roundWeights, List.getElem_map, List.getElem_zipIdx, List.length_zipWith,
    List.length_append, List.length_replicate, Prover.laneMaskWeight,
    Mask.length_maskWeight _ hmask, hw.2 _ (List.getElem_mem hu')]
  simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

/-- **The claim of the rounds of a level**: `ε Σ_u ⟨W_u, lane_u⟩ + μ̃`, on the weights
`ε W_u + sl_U(u, m)` and the lanes. -/
theorem tableDot_roundTables (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (lanes weights : List (List E)) (hl : LanesShape level lanes) (hw : LanesShape level weights)
    (epsilon : E) :
    tableDot (level.laneLen * 2 ^ level.fold) (roundTables level lanes weights epsilon).1
        (roundTables level lanes weights epsilon).2 =
      epsilon * lanesDot level weights lanes + maskSum level lanes := by
  have hrw := lanesShape_roundWeights level hmask weights hw epsilon
  have hlmw : ∀ u, (Prover.laneMaskWeight level u).length = level.maskLen := fun u ↦
    Mask.length_maskWeight _ hmask _
  have hlen : level.laneLen =
      2 ^ level.mainVars + level.seedLen + level.maskLen + level.auxLen := by
    simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
    omega
  have key : ∀ u ∈ range (2 ^ level.fold),
      dot ((roundWeights level weights epsilon).getD u []) (lanes.getD u []) =
        epsilon * dot (weights.getD u []) (lanes.getD u []) +
          dot (Prover.laneMaskWeight level u)
            (((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen) := by
    intro u hu
    have hu' := mem_range.mp hu
    have hlane := hl.length_getD hu'
    have hsplit : lanes.getD u [] =
        (lanes.getD u []).take (2 ^ level.mainVars + level.seedLen) ++
          ((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen ++
          ((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).drop level.maskLen := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hpad : dot (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++
          Prover.laneMaskWeight level u ++ List.replicate level.auxLen 0) (lanes.getD u []) =
        dot (Prover.laneMaskWeight level u)
          (((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen) := by
      conv_lhs => rw [hsplit]
      rw [dot_append (by
          simp only [List.length_append, List.length_replicate, List.length_take,
            List.length_drop, hlmw, hlane]
          omega),
        dot_append (by
          simp only [List.length_replicate, List.length_take, hlane]
          omega),
        dot_replicate_zero, dot_replicate_zero, zero_add, add_zero]
    rw [roundWeights, Mask.getD_map_zipIdx _ _ _ (by rw [hw.1]; exact hu'),
      dot_zipWith_lin _ epsilon 1 (fun x y ↦ by ring) _ _ _ (by
        simp only [List.length_append, List.length_replicate, hlmw, hw.length_getD hu']
        omega),
      hpad, one_mul]
  have hsum : maskSum level lanes = ∑ u ∈ range (2 ^ level.fold),
      dot (Prover.laneMaskWeight level u)
        (((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen) := by
    rw [maskSum, Mask.map_zipIdx_eq, Mask.sumE_map_range, hl.1]
  rw [roundTables, tableDot_cellMajor level.fold level.laneLen _ _ hrw.1 hrw.2 hl.1 hl.2,
    sum_congr rfl key, sum_add_distrib, ← mul_sum, hsum, lanesDot]

/-! ## The lane polynomial at a leaf -/

/-- `P_lane(x)`: the polynomial of a lane at leaf `x`, as `Prover.encode` evaluates it. -/
def leafEval (level : Level) (lane : List E) (x : ℕ) : E :=
  novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x)

private theorem laneLen_le_leaf (level : Level) (x : ℕ) :
    level.laneLen ≤ 2 ^ (subspaceAtLeaf level x).length := by
  rw [level.length_subspaceAtLeaf]
  exact level.laneLen_le

/-- The lane polynomial of a scaled lane. -/
theorem leafEval_map_mul (level : Level) (lane : List E) (hl : lane.length = level.laneLen)
    (c : E) (x : ℕ) : leafEval level (lane.map (c * ·)) x = c * leafEval level lane x := by
  rw [leafEval, leafEval,
    novelEval_toCoefficientOrder level _ _ (by rw [List.length_map, hl]) (laneLen_le_leaf level x),
    novelEval_toCoefficientOrder level _ _ hl (laneLen_le_leaf level x), mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [getD_map_mul_left, mul_assoc]

/-- **Folding commutes with the encoding**: the polynomial of a combination of the lanes is the
combination of their polynomials. -/
theorem leafEval_fold (level : Level) (coeff : ℕ → E) (lanes : List (List E)) (F : List E)
    (hlanes : ∀ lane ∈ lanes, lane.length = level.laneLen) (hF : F.length = level.laneLen)
    (hfold : ∀ c < level.laneLen,
      F.getD c 0 = ∑ u ∈ range lanes.length, coeff u * (lanes.getD u []).getD c 0) (x : ℕ) :
    leafEval level F x = ∑ u ∈ range lanes.length, coeff u * leafEval level (lanes.getD u []) x := by
  have h := novelEval_toCoefficientOrder_fold level ((List.range lanes.length).map coeff) lanes F
    (subspaceAtLeaf level x) hlanes hF fun c hc ↦ by
      rw [hfold c hc]
      exact sum_congr rfl fun u hu ↦ by rw [getD_map_range _ (mem_range.mp hu)]
  rw [leafEval, h]
  exact sum_congr rfl fun u hu ↦ by rw [getD_map_range _ (mem_range.mp hu)]; rfl

/-! ## The fold step -/

/-- **The fold step of a level.** On lanes and weights of the level's shape, if the lanes against
their weights give zero, the mask sum is zero and the rounds at `ε` and `α` send zeros, then the
folded weight `W'` and the folded lane `F` have `laneLen` cells and `⟨W', F⟩ = 0`, and `P_F` is
zero at each leaf where every lane polynomial is zero. -/
theorem fold_step (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (lanes weights : List (List E)) (hl : LanesShape level lanes) (hw : LanesShape level weights)
    (epsilon : E) (alphas : List E) (halphas : alphas.length = level.fold)
    (hdot : lanesDot level weights lanes = 0) (hsum : maskSum level lanes = 0)
    (hrounds : ∀ c ∈ roundCoefficients (roundTables level lanes weights epsilon) alphas, c = 0) :
    (foldTables (roundTables level lanes weights epsilon) alphas).1.size = level.laneLen ∧
      (foldTables (roundTables level lanes weights epsilon) alphas).2.size = level.laneLen ∧
      dot (foldTables (roundTables level lanes weights epsilon) alphas).1.toList
        (foldTables (roundTables level lanes weights epsilon) alphas).2.toList = 0 ∧
      ∀ x, (∀ lane ∈ lanes, leafEval level lane x = 0) →
        leafEval level (foldTables (roundTables level lanes weights epsilon) alphas).2.toList x =
          0 := by
  have hrw := lanesShape_roundWeights level hmask weights hw epsilon
  have hclaim := tableDot_roundTables level hmask lanes weights hl hw epsilon
  rw [hdot, hsum, mul_zero, add_zero] at hclaim
  obtain ⟨hsw, -⟩ := Mask.cellMajor_spec level.fold level.laneLen _ hrw.1 hrw.2
  obtain ⟨hsl, hfl⟩ := Mask.cellMajor_spec level.fold level.laneLen lanes hl.1 hl.2
  rw [← halphas] at hsw hsl hclaim
  have htables : roundTables level lanes weights epsilon =
      (Prover.cellMajor (roundWeights level weights epsilon), Prover.cellMajor lanes) := rfl
  rw [htables] at hrounds hclaim ⊢
  obtain ⟨hs₁, hs₂⟩ := size_foldTables alphas _ _ level.laneLen hsw hsl
  have hzero := tableDot_foldTables alphas _ _ level.laneLen hsw hsl hrounds hclaim
  refine ⟨hs₁, hs₂, ?_, fun x hx ↦ ?_⟩
  · rw [dot_eq_sum_range _ _ level.laneLen (Or.inl (by simp [hs₁]))]
    exact (sum_congr rfl fun i _ ↦ by
      rw [← LeanVM.Prover.getD_toList, ← LeanVM.Prover.getD_toList]).trans hzero
  · rw [leafEval_fold level (foldCoeff alphas) lanes _ hl.2 (by simp [hs₂]) (fun c hc ↦ ?_) x]
    · refine sum_eq_zero fun u hu ↦ ?_
      rw [hx _ (by
        rw [List.getD_eq_getElem _ _ (mem_range.mp hu)]
        exact List.getElem_mem _), mul_zero]
    · rw [← LeanVM.Prover.getD_toList, foldTables_snd,
        getD_foldl_foldPairsA alphas _ level.laneLen hsl c hc, hl.1, halphas]
      refine sum_congr rfl fun u hu ↦ ?_
      have hu' := mem_range.mp hu
      have hcell : (Prover.cellMajor lanes).getD (c * 2 ^ level.fold + u) 0 =
          Mask.flat level.fold (fun e u ↦ (lanes.getD u []).getD e 0) (c * 2 ^ level.fold + u) :=
        congrFun hfl _
      rw [hcell, Mask.flat, Nat.mul_comm c, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hu', Nat.mul_add_mod, Nat.mod_eq_of_lt hu', add_zero]

/-! ## The weight of the next message -/

/-- The weight of a query on the cells of `F`, against `F`: `P_F` at the queried leaf. -/
private theorem dot_queryBasis (level : Level) (F : List E) (hF : F.length = level.laneLen)
    (x : ℕ) :
    dot ((Prover.toWeightOrder level
        (novelBasis (subspaceAtLeaf level x) level.laneLen)).map ofK) F = leafEval level F x := by
  have hw := laneLen_le_leaf level x
  have hbasis : (novelBasis (subspaceAtLeaf level x) level.laneLen).length = level.laneLen := by
    rw [length_novelBasis]
    exact min_eq_left hw
  have hlen := Prover.length_toWeightOrder level _ hbasis
  rw [dot_eq_sum_range _ _ level.laneLen (Or.inr hF.le), leafEval,
    novelEval_toCoefficientOrder level F _ hF hw]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc' := mem_range.mp hc
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hc'), List.getElem_map,
    ← List.getD_eq_getElem _ 0, Prover.getD_toWeightOrder level _ 0 c hbasis,
    getD_novelBasis (level.coefficientIndex_lt hc')
      (lt_of_lt_of_le (level.coefficientIndex_lt hc') hw), mul_comm]

/-- The weights of the queries leave the dot product with `F` unchanged if `P_F` is zero at the
queried leaves. -/
private theorem dot_foldl_queries (level : Level) (F : List E) (hF : F.length = level.laneLen) :
    ∀ (queryWeights : List E) (queries : List ℕ) (total : List E),
      total.length = level.laneLen → (∀ x ∈ queries, leafEval level F x = 0) →
      dot ((List.zip queryWeights queries).foldl (fun total (queryWeight, x) ↦
          let basis := Prover.toWeightOrder level
            (novelBasis (subspaceAtLeaf level x) level.laneLen)
          List.zipWith (fun w b ↦ w + queryWeight * ofK b) total basis) total) F = dot total F ∧
        ((List.zip queryWeights queries).foldl (fun total (queryWeight, x) ↦
          let basis := Prover.toWeightOrder level
            (novelBasis (subspaceAtLeaf level x) level.laneLen)
          List.zipWith (fun w b ↦ w + queryWeight * ofK b) total basis) total).length =
          level.laneLen
  | [], _, total, ht, _ => by simpa using ht
  | _ :: _, [], total, ht, _ => by simpa using ht
  | queryWeight :: queryWeights, x :: queries, total, ht, hx => by
    have hbasis : (Prover.toWeightOrder level
        (novelBasis (subspaceAtLeaf level x) level.laneLen)).length = level.laneLen :=
      Prover.length_toWeightOrder level _ (by
        rw [length_novelBasis]
        exact min_eq_left (laneLen_le_leaf level x))
    have hstep : List.zipWith (fun w b ↦ w + queryWeight * ofK b) total
        (Prover.toWeightOrder level (novelBasis (subspaceAtLeaf level x) level.laneLen)) =
        List.zipWith (fun w y ↦ w + queryWeight * y) total
          ((Prover.toWeightOrder level
            (novelBasis (subspaceAtLeaf level x) level.laneLen)).map ofK) := by
      rw [List.zipWith_map_right]
    obtain ⟨h₁, h₂⟩ := dot_foldl_queries level F hF queryWeights queries
      (List.zipWith (fun w b ↦ w + queryWeight * ofK b) total
        (Prover.toWeightOrder level (novelBasis (subspaceAtLeaf level x) level.laneLen)))
      (by rw [List.length_zipWith, ht, hbasis, min_self])
      fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, h₂⟩
    rw [List.zip_cons_cons, List.foldl_cons]
    refine h₁.trans ?_
    rw [hstep, dot_zipWith_lin _ 1 queryWeight (fun a b ↦ by ring) _ _ _
        (by rw [List.length_map, ht, hbasis]),
      dot_queryBasis level F hF x, hx x List.mem_cons_self]
    ring

/-- The weights of the queries keep the length of the weight. -/
private theorem length_foldl_queries (level : Level) :
    ∀ (queryWeights : List E) (queries : List ℕ) (total : List E),
      total.length = level.laneLen →
      ((List.zip queryWeights queries).foldl (fun total (queryWeight, x) ↦
        let basis := Prover.toWeightOrder level
          (novelBasis (subspaceAtLeaf level x) level.laneLen)
        List.zipWith (fun w b ↦ w + queryWeight * ofK b) total basis) total).length =
        level.laneLen
  | [], _, total, ht => by simpa using ht
  | _ :: _, [], total, ht => by simpa using ht
  | queryWeight :: queryWeights, x :: queries, total, ht => by
    have hbasis : (Prover.toWeightOrder level
        (novelBasis (subspaceAtLeaf level x) level.laneLen)).length = level.laneLen :=
      Prover.length_toWeightOrder level _ (by
        rw [length_novelBasis]
        exact min_eq_left (laneLen_le_leaf level x))
    rw [List.zip_cons_cons, List.foldl_cons]
    exact length_foldl_queries level queryWeights queries _
      (by rw [List.length_zipWith, ht, hbasis, min_self])

/-- **The weight of the next message has the length of the message**: `laneLen` cells of `F`,
then the pad. -/
theorem length_messageWeight (level : Level) (W : List E) (hW : W.length = level.laneLen)
    (oodPoint : List E) (hood : oodPoint.length = level.logLaneLen) (betas : List E) (lam : E)
    (queries : List ℕ) :
    (Prover.messageWeight level W oodPoint betas lam queries).length =
      level.laneLen + betas.length := by
  rw [Prover.messageWeight]
  dsimp only
  rw [List.length_append, List.length_map, length_foldl_queries level _ _ _ (by
    rw [List.length_zipWith, List.length_take, eqKernel_length, hood, hW,
      min_eq_left level.laneLen_le, min_self])]

/-- **The weight of the next message against the message**: `F`, then the pad, has a zero dot
product with `messageWeight` if `⟨W', F⟩ = 0`, the out-of-domain value
`Σ_e eq(oodPoint, e) F[e] + ⟨β, r_ood⟩` is zero, and `P_F` is zero at the queried leaves. -/
theorem dot_messageWeight_eq_zero (level : Level) (W F : List E) (hW : W.length = level.laneLen)
    (hF : F.length = level.laneLen) (oodPoint : List E)
    (hood : oodPoint.length = level.logLaneLen) (betas pad : List E) (lam : E)
    (queries : List ℕ) (h₁ : dot W F = 0) (h₂ : dot (eqKernel oodPoint) F + dot betas pad = 0)
    (h₃ : ∀ x ∈ queries, leafEval level F x = 0) :
    dot (Prover.messageWeight level W oodPoint betas lam queries) (F ++ pad) = 0 := by
  have hinit : (List.zipWith (fun w ood ↦ w + lam * ood) W
      ((eqKernel oodPoint).take level.laneLen)).length = level.laneLen := by
    rw [List.length_zipWith, List.length_take, eqKernel_length, hood, hW,
      min_eq_left level.laneLen_le, min_self]
  obtain ⟨hq, hlen⟩ := dot_foldl_queries level F hF
    (powersFrom (lam * lam) lam queries.length) queries _ hinit h₃
  rw [Prover.messageWeight]
  dsimp only
  rw [dot_append (hlen.trans hF.symm), hq, dot_map_mul_left,
    dot_zipWith_lin _ 1 lam (fun a b ↦ by ring) _ _ _ (by
      rw [List.length_take, eqKernel_length, hood, hW, min_eq_left level.laneLen_le]),
    dot_take_left _ _ _ hF.le, h₁]
  linear_combination lam * h₂

end LeanPcs

end
