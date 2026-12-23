module

public import ProverAsm.Model.KeccakGkr.Layer.Skip

/-!
# The bit-level rounds' first sums

The sums `prove_layer` starts its bit-level rounds from (`skipSums`) stand for the statement's
first pack state (`skipInv_start`), and the claim it starts from, `G(s)`, is that state's
(`polyEval_gCoeffs`). In order:

* `shatAt_eq`, `polyAt_chiProduct`: a pack row of the statement is its mask's embedding at `s`,
  and χ's product at `s` is `F`'s summand;
* `polyEval_gCoeffs`: `G(s)` is the first state's claim;
* `getD_binarySums`: the binary points' sums, from `pack_products`;
* `getD_mixedSums`: the mixed points' sums, the padding block's vanishing;
* `getD_skipSums`: the sums placed at their ternary points.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Rows and χ at `s` -/

theorem getD_toArray (l : List E) (i : ℕ) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **A pack row of the statement** at `s` is its mask's embedding at `s`. -/
theorem shatAt_eq (s : E) (masks : Array (Array ℕ)) (z j : ℕ) :
    (packStart masks (keccakInstanceWeights s) [] ).get z j =
      polyAt 24 (embedMask ((masks.getD z #[]).getD j 0)) s := by
  simp only [packStart, shatAt]
  set m := (masks.getD z #[]).getD j 0
  rw [Eval.polyAt_embedMask, Finset.sum_filter, show (16 : ℕ) = 8 + 8 from rfl,
    Finset.sum_range_add, byteSums_getD _ (Nat.mod_lt _ (by norm_num)),
    byteSums_getD _ (Nat.mod_lt _ (by norm_num))]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht : t < 8 := Finset.mem_range.1 ht
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht,
      Bool.true_and, getD_toArray]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht : t < 8 := Finset.mem_range.1 ht
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht,
      Bool.true_and, Nat.testBit_div_two_pow, getD_toArray, Nat.add_comm t 8]

/-- The statement's pack state does not depend on the point it carries. -/
theorem packStart_get (masks : Array (Array ℕ)) (mu point : List E) :
    (packStart masks mu point).get = (packStart masks mu []).get := rfl

theorem kappaBits_lt : kappaBits < 2 ^ 24 := embedMask_lt _

/-- **χ's product at `s`** is `F`'s summand on the embeddings at `s`. -/
theorem polyAt_chiProduct (s : E) {a b c : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24) :
    polyAt 47 (chiProduct a b c) s =
      sumE (keccakInstanceWeights s) * polyAt 24 a s +
        (sumE (keccakInstanceWeights s) + polyAt 24 b s) * polyAt 24 c s := by
  rw [chiProduct, Eval.polyAt_xor, Eval.polyAt_clmul kappaBits_lt ha,
    Eval.polyAt_clmul (Nat.xor_lt_two_pow kappaBits_lt hb) hc, Eval.polyAt_xor,
    Eval.polyAt_kappaBits]

/-- A pack's `G` coefficients at `s` are the statement's χ sum of its row. -/
theorem polyEval_gPack_row (s : E) (w : Array E) (masks : Array (Array ℕ)) {z : ℕ}
    (hz : (masks.getD z #[]).size = 1600) :
    polyEval (List.ofFn fun c : Fin 47 ↦
        (gPack (weightTabs w) ((masks.getD z #[]).map embedMask)).getD c 0) s =
      chiSum (sumE (keccakInstanceWeights s)) w
        ((packStart masks (keccakInstanceWeights s) []).get z) := by
  rw [Eval.polyEval_gPack, chiSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  have hS (k : ℕ) (hk : k < 1600) : ((masks.getD z #[]).map embedMask).getD k 0 =
      embedMask ((masks.getD z #[]).getD k 0) := by
    generalize masks.getD z #[] = A at hz ⊢
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show k < A.size by omega)]
  rw [hS j hj, hS _ (along_lt' hj 1), hS _ (along_lt' hj 2),
    polyAt_chiProduct s (embedMask_lt _) (embedMask_lt _) (embedMask_lt _), shatAt_eq, shatAt_eq,
    shatAt_eq]

/-- A polynomial of sums of coefficients, at `x`: the sum of the polynomials. -/
theorem polyEval_sum_coeffs {ι : Type} (S : Finset ι) (n : ℕ) (a : ι → E) (f : ι → ℕ → E) (x : E) :
    polyEval (List.ofFn fun c : Fin n ↦ ∑ i ∈ S, a i * f i c.val) x =
      ∑ i ∈ S, a i * polyEval (List.ofFn fun c : Fin n ↦ f i c.val) x := by
  rw [Eval.polyEval_eq_sum, List.length_ofFn]
  simp only [Eval.polyEval_eq_sum, List.length_ofFn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc := Finset.mem_range.1 hc
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hc, dite_true, Option.getD_some,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun c : Fin n ↦ f c.val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- **`G(s)` is the first state's claim.** -/
theorem polyEval_gCoeffs (s : E) (P : ℕ) (masks : Array (Array ℕ)) (point w : List E)
    (hlen : point.length = P + 1) (hsize : ∀ z < 2 ^ (P + 1), (masks.getD z #[]).size = 1600) :
    polyEval (gCoeffs P masks point w) s =
      fullSum (sumE (keccakInstanceWeights s)) w.toArray
        (packStart masks (keccakInstanceWeights s) point) := by
  rw [gCoeffs_eq, map_range_eq_ofFn, polyEval_sum_coeffs (Finset.range (2 ^ (P + 1))) 47
    (fun z ↦ (eqTable point).getD z 0)
    (fun z c ↦ (gPack (weightTabs w.toArray) (Array.map embedMask (masks.getD z #[]))).getD c 0) s,
    fullSum]
  simp only [show (packStart masks (keccakInstanceWeights s) point).rest = point from rfl, hlen]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [polyEval_gPack_row s _ _ (hsize z (Finset.mem_range.1 hz)), packStart_get masks _ point]

/-! ## The binary points -/

/-- An array of `n` entries is the list of its entries. -/
theorem toList_eq_ofFn (A : Array E) {n : ℕ} (h : A.size = n) :
    A.toList = List.ofFn fun c : Fin n ↦ A.getD c.val 0 := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem_toList,
    Array.getElem?_eq_getElem (show i < A.size by simpa using h1), Option.getD_some]

theorem size_packProducts_getD (W : LayerWitness) (step : ℕ) (claim : KeccakClaim) {q : ℕ}
    (hq : q < 32) : ((packProducts W step claim).getD q #[]).size = 47 := by
  rw [packProducts, getD_ofFn_lt _ (show q < blockPacks from hq)]
  simp [productBits, embedBits]

/-- The statement's point from its fifth coordinate. -/
theorem drop_four (point : List E) (h : 5 ≤ point.length) :
    point.drop 4 = point.getD 4 0 :: point.drop 5 := by
  obtain ⟨r, hr⟩ := drop_eq_cons (point := point) (k := 4) (by omega)
  rw [hr]
  congr 1
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hr]
  rfl

/-- A pack's product polynomial at `s`: the statement's χ sums of its rows over the blocks. -/
theorem polyEval_packProducts {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim) (s : E) {q : ℕ}
    (hq : q < 32) :
    polyEval ((packProducts W step claim).getD q #[]).toList s =
      ∑ y ∈ Finset.range (2 ^ (P - 4)), (eqTable (claim.point.drop 5)).getD y 0 *
        chiSum (sumE (keccakInstanceWeights s)) claim.weights.toArray
          ((packStart masks (keccakInstanceWeights s) []).get (32 * y + q)) := by
  rw [toList_eq_ofFn _ (size_packProducts_getD W step claim hq)]
  simp only [getD_packProducts hP h claim hq (Fin.isLt _)]
  rw [polyEval_sum_coeffs (Finset.range (2 ^ (P - 4))) 47
    (fun y ↦ (eqTable (claim.point.drop 5)).getD y 0)
    (fun y c ↦ (gPack (weightTabs claim.weights.toArray)
      ((masks.getD (32 * y + q) #[]).map embedMask)).getD c 0) s]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy := Finset.mem_range.1 hy
  rw [polyEval_gPack_row s _ _ (h.size _ (by
    have : 2 ^ (P + 1) = 32 * 2 ^ (P - 4) := by
      rw [show P + 1 = 5 + (P - 4) by omega, pow_add]; rfl
    omega))]

/-- **The binary points' sums**: pack `q` of a group, at the claim's coordinate between the two
groups of a block, is the sum over the groups of the statement's χ sums of row `q`. -/
theorem getD_binarySums {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) (s : E) {q : ℕ} (hq : q < 16) :
    (binarySums claim (packProducts W step claim) s).getD q 0 =
      ∑ G ∈ Finset.range (2 ^ (P - 3)), (eqTable (claim.point.drop 4)).getD G 0 *
        chiSum (sumE (keccakInstanceWeights s)) claim.weights.toArray
          ((packStart masks (keccakInstanceWeights s) []).get (q + 16 * G)) := by
  rw [binarySums, getD_ofFn_lt _ (show q < groupPacks from hq)]
  simp only [show skipVars = 4 from rfl, show groupPacks = 16 from rfl]
  rw [polyEval_packProducts hP h claim s (show q < 32 by omega),
    polyEval_packProducts hP h claim s (show 16 + q < 32 by omega),
    show 2 ^ (P - 3) = 2 * 2 ^ (P - 4) by rw [show P - 3 = (P - 4) + 1 by omega, pow_succ]; ring,
    sum_range_two_mul, drop_four _ (by omega), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [getD_eqTable_cons, Nat.mul_mod_right, show (2 * y + 1) % 2 = 1 by omega, ite_true,
    show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_div_right _ (show 0 < 2 by norm_num),
    show (2 * y + 1) / 2 = y by omega, show q + 16 * (2 * y) = 32 * y + q by ring,
    show q + 16 * (2 * y + 1) = 32 * y + (16 + q) by ring]
  ring

/-! ## Arrays set at distinct places -/

theorem size_foldl_set (f : ℕ → ℕ) (g : ℕ → E) : ∀ (L : List ℕ) (A : Array E),
    (L.foldl (fun acc i ↦ acc.setIfInBounds (f i) (g i)) A).size = A.size
  | [], _ => rfl
  | i :: L, A => by rw [List.foldl_cons, size_foldl_set f g L, Array.size_setIfInBounds]

/-- A loop setting entries `f i` to `g i`, read where it sets nothing. -/
theorem getD_foldl_set_miss (f : ℕ → ℕ) (g : ℕ → E) : ∀ (L : List ℕ) (A : Array E) (p : ℕ),
    (∀ k ∈ L, f k ≠ p) →
    (L.foldl (fun acc i ↦ acc.setIfInBounds (f i) (g i)) A).getD p 0 = A.getD p 0
  | [], _, _, _ => rfl
  | k :: L, A, p, h => by
    rw [List.foldl_cons, getD_foldl_set_miss f g L _ p fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')]
    simp [Array.getD_eq_getD_getElem?, h k List.mem_cons_self]

/-- A loop setting entries `f i` to `g i` at distinct places, read where it sets `g i`. -/
theorem getD_foldl_set_hit (f : ℕ → ℕ) (g : ℕ → E) : ∀ (L : List ℕ) (A : Array E) (i : ℕ),
    (L.map f).Nodup → i ∈ L → f i < A.size →
    (L.foldl (fun acc i ↦ acc.setIfInBounds (f i) (g i)) A).getD (f i) 0 = g i
  | [], _, _, _, hi, _ => absurd hi List.not_mem_nil
  | k :: L, A, i, hnd, hi, hlt => by
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.foldl_cons]
    by_cases hk : k = i
    · subst hk
      rw [getD_foldl_set_miss f g L _ _ fun k' hk' he ↦ hnd.1 ⟨k', hk', he⟩]
      simp [Array.getD_eq_getD_getElem?, hlt]
    · exact getD_foldl_set_hit f g L _ i hnd.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hk))
        (by rw [Array.size_setIfInBounds]; exact hlt)

/-! ## The mixed points -/

/-- Every mixed point has a coordinate at infinity. -/
theorem hasInf_mixedPoints : ∀ i < 65, hasInf 4 (mixedPoints.getD i 0) = true := by decide

/-- **A block's embedded pack at `s`** is the statement's pack row: pack `16·half + b` of block
`g` of segment `m` is row `b` of group `2·(nb·m + g) + half`. -/
theorem polyAt_embedAt {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (s : E) {m g half b k : ℕ} (hm : m < 2)
    (hg : g < W.shape.nBlocks) (hh : half < 2) (hb : b < 16) (hk : k < 1600) :
    polyAt 24 (embedAt (W.layer (W.shape.round m step) g) k (16 * half + b)) s =
      (packStart masks (keccakInstanceWeights s) []).get
        (b + 16 * (2 * (W.shape.nBlocks * m + g) + half)) k := by
  rw [shatAt_eq, embedAt, h.holds m hm g hg _ (by omega) k hk]
  congr 4
  rw [h.nBlocks, show 2 ^ P = 32 * 2 ^ (P - 5) by
    rw [show P = 5 + (P - 5) from (Nat.add_sub_of_le hP).symm, pow_add]; simp]
  ring

/-- The rows' extension to a mixed point, the padding block's being zero. -/
theorem skipBlock_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (w : Array E) (s : E) {m g half i : ℕ} (hm : m < 2)
    (hg : g < W.shape.nBlocks) (hh : half < 2) (hi : i < 65) :
    skipBlock w s (W.layer (W.shape.round m step) g) half i =
      quadSum w (fun j ↦ ternE 4 (fun b ↦ (packStart masks (keccakInstanceWeights s) []).get
        (b + 16 * (2 * (W.shape.nBlocks * m + g) + half)) j) (mixedPoints.getD i 0)) := by
  have hext (k : ℕ) (hk : k < 1600) : polyAt embedBits ((extendGroup fun q ↦
      embedAt (W.layer (W.shape.round m step) g) k (groupPacks * half + q)).getD i 0) s =
      ternE 4 (fun b ↦ (packStart masks (keccakInstanceWeights s) []).get
        (b + 16 * (2 * (W.shape.nBlocks * m + g) + half)) k) (mixedPoints.getD i 0) := by
    rw [extendGroup_getD _ i (show i < mixedCount from hi), ternaryValue, show skipVars = 4 from rfl,
      show embedBits = 24 from rfl, polyAt_ternaryExtension]
    exact ternE_congr 4 (fun b hb ↦ polyAt_embedAt hP h s hm hg hh hb hk) _
  rw [skipBlock, sumRange_eq, show keccakBits = 1600 from rfl, quadSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  simp only
  rw [hext _ (along_lt' hj 1), hext _ (along_lt' hj 2)]
  ring

/-- The padding block's rows are equal, so their extension to a mixed point vanishes. -/
theorem ternE_padding {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (s : E) {m g half i k : ℕ} (hm : m < 2)
    (hwg : W.written ≤ g) (hg : g < W.shape.nBlocks) (hh : half < 2) (hi : i < 65)
    (hk : k < 1600) :
    ternE 4 (fun b ↦ (packStart masks (keccakInstanceWeights s) []).get
      (b + 16 * (2 * (W.shape.nBlocks * m + g) + half)) k) (mixedPoints.getD i 0) = 0 := by
  rw [← ternE_congr 4 (fun b hb ↦ polyAt_embedAt hP h s hm hg hh hb hk)]
  refine ternE_const 4 (fun b hb ↦ ?_) _ (hasInf_mixedPoints i hi)
  rw [h.padding m hm g hwg hg, embedAt, embedAt,
    h.padUniform (by omega) m hm (16 * half + b) (by omega) k hk,
    h.padUniform (by omega) m hm (16 * half + 0) (by omega) k hk]

/-- **The mixed points' sums**: over the groups, `Q` of the rows' extension to the point. -/
theorem getD_mixedSums {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim) (s : E) {i : ℕ}
    (hi : i < 65) :
    (mixedSums W step claim s).getD i 0 =
      ∑ G ∈ Finset.range (2 ^ (P - 3)), (eqTable (claim.point.drop 4)).getD G 0 *
        quadSum claim.weights.toArray (fun j ↦ ternE 4 (fun b ↦
          (packStart masks (keccakInstanceWeights s) []).get (b + 16 * G) j)
          (mixedPoints.getD i 0)) := by
  set nb := W.shape.nBlocks with hnb
  set Φ : ℕ → E := fun G ↦ (eqTable (claim.point.drop 4)).getD G 0 *
    quadSum claim.weights.toArray (fun j ↦ ternE 4 (fun b ↦
      (packStart masks (keccakInstanceWeights s) []).get (b + 16 * G) j) (mixedPoints.getD i 0))
  have hrhs : ∑ G ∈ Finset.range (2 ^ (P - 3)), Φ G =
      ∑ m ∈ Finset.range 2, ∑ g ∈ Finset.range nb, ∑ half ∈ Finset.range 2,
        Φ (2 * (nb * m + g) + half) := by
    rw [show 2 ^ (P - 3) = 2 * nb * 2 by
      rw [hnb, h.nBlocks, show P - 3 = (P - 5) + 1 + 1 by omega, pow_succ, pow_succ]; ring,
      sum_range_mul, sum_range_mul]
  rw [hrhs, mixedSums, getD_ofFn_lt _ (show i < mixedCount from hi)]
  simp only
  rw [sumTasks, sumRange_eq, length_rounds, h.segments, sum_range_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm := Finset.mem_range.1 hm
  have hzero : ∀ g, W.written ≤ g → g < nb →
      ∑ half ∈ Finset.range 2, Φ (2 * (nb * m + g) + half) = 0 := by
    intro g hwg hg
    refine Finset.sum_eq_zero fun half hh ↦ ?_
    simp only [Φ]
    rw [quadSum_congr _ (u := fun _ ↦ 0) fun j hj ↦
      ternE_padding hP h s hm hwg hg (Finset.mem_range.1 hh) hi hj]
    simp [quadSum]
  have hterm : ∀ g ∈ Finset.range W.written,
      sumRange 2 (fun half ↦ skipBlock claim.weights.toArray s
        (W.layer ((W.rounds step).getD ((W.written * m + g) / W.written) 0)
          ((W.written * m + g) % W.written)) half i *
        (eqTable (claim.point.drop skipVars)).getD
          (2 * ((W.written * m + g) % W.written + nb * ((W.written * m + g) / W.written)) + half) 0) =
      ∑ half ∈ Finset.range 2, Φ (2 * (nb * m + g) + half) := by
    intro g hg
    have hg := Finset.mem_range.1 hg
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := m) hg
    rw [h1, h2, getD_rounds _ _ (by rw [h.segments]; exact hm), sumRange_eq]
    refine Finset.sum_congr rfl fun half hh ↦ ?_
    rw [skipBlock_eq hP h _ s hm (by have := h.written_le; omega) (Finset.mem_range.1 hh) hi]
    simp only [Φ, show skipVars = 4 from rfl, show g + nb * m = nb * m + g by ring]
    ring
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_subset (Finset.range_subset_range.2 h.written_le) fun g hg hg' ↦
    hzero g (by simpa using hg') (Finset.mem_range.1 hg)

/-! ## The first sums -/

theorem mixedPoints_toList :
    mixedPoints.toList = (List.range 65).map fun i ↦ mixedPoints.getD i 0 := by
  have hs : mixedPoints.size = 65 := by simp [mixedPoints, mixedCount]
  apply List.ext_getElem (by simp [hs])
  intro i h1 h2
  simp [Array.getD_eq_getD_getElem?, show i < mixedPoints.size by simpa using h1]

/-- **The bit-level rounds' first sums stand for the statement's first pack state.** -/
theorem skipInv_start {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) (s : E) :
    SkipInv (sumE (keccakInstanceWeights s)) claim.weights.toArray claim.point 4
      (skipSums W step claim s (binarySums claim (packProducts W step claim) s))
      (packStart masks (keccakInstanceWeights s) claim.point) where
  le := le_refl _
  len := by omega
  rest := rfl
  size := by
    rw [skipSums, size_foldl_set, size_foldl_set, Array.size_replicate]; rfl
  get p hp := by
    have hperm := mixedPoints_ternary_perm
    rw [mixedPoints_toList] at hperm
    have hmem : p ∈ (List.range 65).map (fun i ↦ mixedPoints.getD i 0) ++
        (List.range groupPacks).map ternary :=
      hperm.mem_iff.2 (List.mem_range.2 (show p < ternaryPoints from hp))
    have hnd := hperm.nodup_iff.2 List.nodup_range
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hdis⟩ := hnd
    have hA1 : ((List.range mixedCount).foldl (fun (acc : Array E) i ↦ acc.setIfInBounds
        (mixedPoints.getD i 0) ((mixedSums W step claim s).getD i 0))
        (Array.replicate ternaryPoints 0)).size = 81 := by
      rw [size_foldl_set, Array.size_replicate]; rfl
    have hlen4 : claim.point.length - 4 = P - 3 := by omega
    rw [hlen4, skipSums]
    rcases List.mem_append.1 hmem with hm | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
      have hi := List.mem_range.1 hi
      rw [getD_foldl_set_miss _ _ _ _ _ fun q hq he ↦ hdis _
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) _ (List.mem_map.2 ⟨q, hq, rfl⟩) he.symm,
        getD_foldl_set_hit _ _ (List.range mixedCount) _ i hnd1 (List.mem_range.2 hi)
          (by rw [Array.size_replicate]; exact hp),
        getD_mixedSums hP h claim s hi]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [ternSum, hasInf_mixedPoints i hi, ite_eq_left (rfl : true = true),
        packStart_get masks _ claim.point]
      rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      have hq : q < 16 := List.mem_range.1 hq
      rw [getD_foldl_set_hit _ _ (List.range groupPacks) _ q hnd2 (List.mem_range.2 hq)
          (by rw [hA1]; exact hp), getD_binarySums hP h claim hlen s hq]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      obtain ⟨hE, hI, -⟩ := ternE_ternary 4 le_rfl (fun _ ↦ (0 : E)) q (by norm_num; omega)
      have hE' (u : ℕ → E) := (ternE_ternary 4 le_rfl u q (by norm_num; omega)).1
      rw [ternSum, hI, packStart_get masks _ claim.point]
      simp only [hE', Bool.false_eq_true, ite_false, show 2 ^ 4 = 16 from rfl]

end

end ProverAsm.Model.KeccakGkr.Layer
