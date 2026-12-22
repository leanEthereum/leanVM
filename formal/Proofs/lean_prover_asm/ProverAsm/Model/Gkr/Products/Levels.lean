module

public import ProverAsm.Model.Gkr.Products.Rows
public import Mathlib.Tactic.Linarith

/-!
# The trees' levels

A stored level represents a level of the specification's tree (`LevelRep`) when it is a nonempty
prefix of it, the identity past it. `next_level` of a stored level represents the level two up
(`levelRep_nextLevel`), so `build_layers` stores every even level and the root
(`levelRep_buildLayers`); and a level's entry over leaves all the identity is the identity
(`treeLevel_ones`), so the leaves' runs of ones coarsen to valid runs of identity rows
(`onesValid_level`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- The level `k` of the tree of the leaves `P`: `k` levels of pair products. -/
def treeLevel (P : Array E) : Nat → Array E
  | 0 => P
  | k + 1 => mulPairsA (treeLevel P k)

theorem treeLevel_mulPairsA (t : Array E) : ∀ k, treeLevel (mulPairsA t) k = treeLevel t (k + 1)
  | 0 => rfl
  | k + 1 => by rw [treeLevel, treeLevel_mulPairsA t k]; rfl

theorem getD_treeLayers : ∀ (n : Nat) (t : Array E) (k : Nat), k ≤ n →
    (treeLayers n t).getD k #[] = treeLevel t k
  | 0, t, k, hk => by rw [Nat.le_zero.mp hk]; rfl
  | n + 1, t, 0, _ => rfl
  | n + 1, t, k + 1, hk => by
    rw [treeLayers, List.getD_cons_succ, getD_treeLayers n _ k (by omega), treeLevel_mulPairsA]

theorem size_mulPairsA (t : Array E) : (mulPairsA t).size = t.size / 2 := by simp [mulPairsA]

theorem size_treeLevel (P : Array E) (k : Nat) : (treeLevel P k).size = P.size / 2 ^ k := by
  induction k with
  | zero => simp [treeLevel]
  | succ k ih => rw [treeLevel, size_mulPairsA, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem getD_mulPairsA (t : Array E) {i : Nat} (hi : i < t.size / 2) (d : E) :
    (mulPairsA t).getD i d = t.getD (2 * i) 0 * t.getD (2 * i + 1) 0 := by
  simp [mulPairsA, Array.getD_eq_getD_getElem?, hi, show 2 * i < t.size by omega,
    show 2 * i + 1 < t.size by omega]

/-- **A level's entry over leaves all the identity is the identity.** -/
theorem treeLevel_ones (P : Array E) : ∀ (k i : Nat), i < P.size / 2 ^ k →
    (∀ p, i * 2 ^ k ≤ p → p < (i + 1) * 2 ^ k → P.getD p 1 = 1) → (treeLevel P k).getD i 0 = 1
  | 0, i, hi, h => by
    have := h i (by simp) (by simp)
    rw [treeLevel, getD_of_lt (by simpa using hi) 0 1, this]
  | k + 1, i, hi, h => by
    have hk : i < P.size / 2 ^ k / 2 := by rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [Nat.pow_succ] at h
    have h0 : (treeLevel P k).getD (2 * i) 0 = 1 :=
      treeLevel_ones P k (2 * i) (by omega) fun p h1 h2 ↦ h p (by nlinarith) (by nlinarith)
    have h1 : (treeLevel P k).getD (2 * i + 1) 0 = 1 :=
      treeLevel_ones P k (2 * i + 1) (by omega) fun p h1 h2 ↦ h p (by nlinarith) (by nlinarith)
    rw [treeLevel, getD_mulPairsA _ (by rw [size_treeLevel]; omega), h0, h1, mul_one]

/-- The leaves' runs of the identity (`ones`, in leaves). -/
def LeafOnes (P : Array E) (ones : List (Nat × Nat)) : Prop :=
  ∀ r ∈ ones, ∀ p, r.1 ≤ p → p < r.2 → P.getD p 1 = 1

/-- **The leaves' runs coarsened to a level's rows are valid**: a row of four-tuples of level `k`
covers `2^(k + 2)` leaves. -/
theorem onesValid_level {P : Array E} {ones : List (Nat × Nat)} (h : LeafOnes P ones) (k : Nat) :
    OnesValid (treeLevel P k) (coarsen ones (k + 2)) := by
  intro r hr j hj1 hj2 c hc
  obtain ⟨-, q, hq, h1, h2⟩ := mem_coarsen hr
  by_cases hi : 4 * j + c < P.size / 2 ^ k
  · rw [getD_of_lt (by rw [size_treeLevel]; exact hi) 1 0]
    apply treeLevel_ones P k _ hi
    intro p hp1 hp2
    apply h q hq p
    · have : r.1 * 2 ^ (k + 2) ≤ (4 * j + c) * 2 ^ k := by
        rw [Nat.pow_add]; nlinarith
      omega
    · have : (4 * j + c + 1) * 2 ^ k ≤ r.2 * 2 ^ (k + 2) := by
        rw [Nat.pow_add]; nlinarith
      omega
  · rw [getD_ge (by rw [size_treeLevel]; omega)]

/-! ## Stored levels -/

/-- A stored level `s` of the level `T`: a nonempty prefix, the identity past it. -/
def LevelRep (s T : Array E) : Prop :=
  0 < s.size ∧ s.size ≤ T.size ∧ ∀ i < T.size, T.getD i 0 = s.getD i 1

/-- `prod4` with the identity past the end. -/
def prod4One (c : Array E) (i : Nat) : E :=
  c.getD (4 * i) 1 * c.getD (4 * i + 1) 1 * (c.getD (4 * i + 2) 1 * c.getD (4 * i + 3) 1)

theorem prod4_eq_prod4One {c : Array E} {i : Nat} (hi : 4 * i + 4 ≤ c.size) :
    prod4 c i = prod4One c i := by
  rw [prod4, prod4One, getD_of_lt (by omega) 0 1, getD_of_lt (by omega) 0 1,
    getD_of_lt (by omega) 0 1, getD_of_lt (by omega) 0 1]

/-- **`products_into` writes the products of the four-tuples.** -/
theorem productsInto_toList {V : VerticalKernels} (hV : V.Sound) (c : Array E) :
    (productsInto V c).toList = (List.range (c.size / 4)).map (prod4 c) := by
  obtain ⟨hsz, hval⟩ := hV.productsInto c
  apply List.ext_getElem
  · simp [productsInto]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, productsInto]
    by_cases hi : i < (V.productsInto c).size
    · rw [Array.getElem_append_left hi, ← hval i hi, Array.getElem_eq_getD 0]
    · rw [Array.getElem_append_right (by omega), Array.getElem_ofFn]
      congr 1
      exact Nat.add_sub_cancel' (by omega)

/-- Entry `i` of a slice's four-tuple products. -/
theorem prod4_extract (c : Array E) {a b i : Nat} (hb : b ≤ c.size) (ha : a % 4 = 0)
    (hi : 4 * i + 4 ≤ b - a) : prod4 (c.extract a b) i = prod4 c (a / 4 + i) := by
  have e : ∀ j < 4, (c.extract a b).getD (4 * i + j) 0 = c.getD (4 * (a / 4 + i) + j) 0 := by
    intro j hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    split
    · rw [show a + (4 * i + j) = 4 * (a / 4 + i) + j by omega]
    · omega
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  rw [prod4, prod4, e0, e 1 (by omega), e 2 (by omega), e 3 (by omega)]

/-- `products_into` of a slice `a .. b` of whole four-tuples. -/
theorem productsInto_extract {V : VerticalKernels} (hV : V.Sound) (c : Array E) {a b : Nat}
    (hb : b ≤ c.size) (ha : a % 4 = 0) :
    (productsInto V (c.extract a b)).toList =
      (List.range' (a / 4) ((b - a) / 4)).map (prod4 c) := by
  rw [productsInto_toList hV, Array.size_extract, Nat.min_eq_left hb, List.range'_eq_map_range,
    List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Function.comp_apply, prod4_extract c hb ha (by omega)]

/-- **`next_level`: the four-tuples' products, an incomplete last one padded with the
identity.** -/
theorem nextLevel_toList {V : VerticalKernels} (hV : V.Sound) (c : Array E) :
    (nextLevel V c).toList = (List.range ((c.size + 3) / 4)).map (prod4One c) := by
  have hpar : ∀ R, 0 < R →
      ((List.range ((c.size / 4 + R - 1) / R)).foldl (fun acc task ↦
        acc ++ productsInto V (c.extract (4 * R * task)
          (4 * R * task + 4 * min R (c.size / 4 - R * task)))) #[]).toList =
      (List.range (c.size / 4)).map (prod4 c) := by
    intro R hR
    rw [foldl_append_toList, Array.toList_empty, List.nil_append]
    rw [List.flatMap_congr (g := fun task ↦ (List.range' (task * R)
        (min (task * R + R) (c.size / 4) - task * R)).map (prod4 c)) (fun task htask ↦ by
      rw [List.mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.succ_mul] at htask
      have e0 : 4 * R * task = 4 * (task * R) := by rw [Nat.mul_assoc, Nat.mul_comm R]
      have e1 : R * task = task * R := Nat.mul_comm _ _
      rw [e0, e1, productsInto_extract hV c (by omega) (by omega),
        Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel_left,
        Nat.mul_div_cancel_left _ (by omega)]
      congr 2
      omega)]
    rw [← List.map_flatMap, windows_range' _ _ hR, List.range_eq_range']
  have hseq : (productsInto V (c.extract 0 (4 * (c.size / 4)))).toList =
      (List.range (c.size / 4)).map (prod4 c) := by
    rw [productsInto_extract hV c (by omega) (by omega), List.range_eq_range', Nat.zero_div,
      Nat.sub_zero, Nat.mul_div_cancel_left _ (by omega)]
  have hbody : (if parThreshold ≤ c.size / 4 then
      (List.range ((c.size / 4 + nextLevelRows - 1) / nextLevelRows)).foldl (fun acc task ↦
        acc ++ productsInto V (c.extract (4 * nextLevelRows * task)
          (4 * nextLevelRows * task + 4 * min nextLevelRows (c.size / 4 - nextLevelRows * task)))) #[]
      else productsInto V (c.extract 0 (4 * (c.size / 4)))).toList =
      (List.range (c.size / 4)).map (prod4 c) := by
    split
    · exact hpar nextLevelRows (by simp [nextLevelRows])
    · exact hseq
  have hmap : (List.range (c.size / 4)).map (prod4 c) = (List.range (c.size / 4)).map (prod4One c) :=
    List.map_congr_left fun i hi ↦ prod4_eq_prod4One (by rw [List.mem_range] at hi; omega)
  simp only [nextLevel]
  split
  · rename_i h0
    rw [hbody, hmap, show (c.size + 3) / 4 = c.size / 4 by omega]
  · rename_i h0
    rw [Array.toList_push, hbody, hmap, show (c.size + 3) / 4 = c.size / 4 + 1 by omega,
      List.range_succ, List.map_append, List.map_singleton]
    rfl

theorem getD_nextLevel {V : VerticalKernels} (hV : V.Sound) (c : Array E) {i : Nat}
    (hi : i < (c.size + 3) / 4) (d : E) : (nextLevel V c).getD i d = prod4One c i := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, nextLevel_toList hV, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem size_nextLevel {V : VerticalKernels} (hV : V.Sound) (c : Array E) :
    (nextLevel V c).size = (c.size + 3) / 4 := by
  rw [← Array.length_toList, nextLevel_toList hV, List.length_map, List.length_range]

/-- **`next_level` of a stored level is the level two up.** -/
theorem levelRep_nextLevel {V : VerticalKernels} (hV : V.Sound) {s T : Array E}
    (h : LevelRep s T) (h4 : T.size % 4 = 0) :
    LevelRep (nextLevel V s) (mulPairsA (mulPairsA T)) := by
  obtain ⟨h0, hle, hval⟩ := h
  have hsz : (mulPairsA (mulPairsA T)).size = T.size / 4 := by
    rw [size_mulPairsA, size_mulPairsA]; omega
  refine ⟨by rw [size_nextLevel hV]; omega, by rw [size_nextLevel hV, hsz]; omega, ?_⟩
  intro i hi
  rw [hsz] at hi
  rw [getD_mulPairsA _ (by rw [size_mulPairsA]; omega),
    getD_mulPairsA _ (by omega), getD_mulPairsA _ (by omega),
    hval _ (by omega), hval _ (by omega), hval _ (by omega), hval _ (by omega)]
  by_cases hs : i < (s.size + 3) / 4
  · rw [getD_nextLevel hV s hs, prod4One]
    rw [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega]
  · rw [getD_ge (v := nextLevel V s) (by rw [size_nextLevel hV]; omega),
      getD_ge (v := s) (i := 2 * (2 * i)) (by omega),
      getD_ge (v := s) (i := 2 * (2 * i) + 1) (by omega),
      getD_ge (v := s) (i := 2 * (2 * i + 1)) (by omega),
      getD_ge (v := s) (i := 2 * (2 * i + 1) + 1) (by omega)]
    simp

end ProverAsm.Model.Gkr

end
