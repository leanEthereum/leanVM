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

end

end ProverAsm.Model.KeccakGkr.Layer
