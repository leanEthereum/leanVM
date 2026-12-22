module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Layer.Basic

/-!
# The next claim's weights and instance weights

* `muAt_eq`: `protocol::mu_at` is the statement's `keccakInstanceWeights`;
* `chiWeights_eq`: `protocol::chi_weights`, which scatters each equality weight to the three
  positions it reaches, is the statement's `batchWeights`, which gathers them;
* `linearTranspose_eq`: `verifier::keccak::linear_transpose`, which scatters θ's column sums, is
  the statement's `keccakLinearTranspose`, which gathers them.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Instance weights -/

theorem filterMap_ite {α β : Type} (p : α → Bool) (f : α → β) (l : List α) :
    l.filterMap (fun b ↦ if p b then some (f b) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- **`mu_at` is `keccakInstanceWeights`.** -/
theorem muAt_eq (s : E) : muAt s = keccakInstanceWeights s := by
  simp only [muAt, keccakInstanceWeights, filterMap_ite]

/-! ## Arrays, read -/

theorem getD_modify (a : Array E) (i k : ℕ) (f : E → E) :
    (a.modify i f).getD k 0 = if i = k ∧ k < a.size then f (a.getD k 0) else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : k < a.size
  · by_cases hik : i = k <;> simp [Array.getElem?_eq_getElem hk, hik, Nat.not_le.2 hk]
  · simp [hk]

theorem sumE_map_range (n : ℕ) (f : ℕ → E) :
    sumE ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  have h : ∀ (l : List ℕ) (a : E), (l.map f).foldl (· + ·) a = a + (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro a; simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih]; ring
  rw [sumE, h, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Arrays equal entry by entry. -/
theorem ext_getD {a b : Array E} (hs : a.size = b.size) (h : ∀ i < a.size, a.getD i 0 = b.getD i 0) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

theorem getD_map_range_toArray (n : ℕ) (f : ℕ → E) {i : ℕ} (h : i < n) :
    ((List.range n).map f).toArray.getD i 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, h]

/-! ## Positions along a row -/

theorem along_lt {j : ℕ} (hj : j < 1600) (k : ℕ) : keccakAlong j k < 1600 := by
  simp only [keccakAlong]; omega

theorem along_along_14 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 1) 4 = j := by
  simp only [keccakAlong]; omega

theorem along_along_41 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 4) 1 = j := by
  simp only [keccakAlong]; omega

theorem along_along_23 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 2) 3 = j := by
  simp only [keccakAlong]; omega

theorem along_along_32 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 3) 2 = j := by
  simp only [keccakAlong]; omega

/-- A sum over the positions of the weights scattered to `i` by a bijection `σ` with inverse
`τ`. -/
theorem sum_scatter (f : ℕ → E) (σ τ : ℕ → ℕ) (hστ : ∀ j < 1600, σ (τ j) = j)
    (hτσ : ∀ j < 1600, τ (σ j) = j) (hτ : ∀ j < 1600, τ j < 1600) {i : ℕ} (hi : i < 1600) :
    ∑ j ∈ Finset.range 1600, (if σ j = i then f j else 0) = f (τ i) := by
  rw [Finset.sum_eq_single_of_mem (τ i) (Finset.mem_range.2 (hτ i hi)), ite_eq_left (hστ i hi)]
  intro j hj hne
  rw [ite_eq_right]
  rintro rfl
  exact hne (hτσ j (Finset.mem_range.1 hj)).symm

/-! ## `chi_weights` -/

theorem size_chiWeightsLoop (eq : Array E) (beta : E) (n : ℕ) :
    ((List.range n).foldl (fun (out : Array E) j ↦
      let e := eq.getD j 0
      let out := out.modify j (· + e)
      let out := out.modify (keccakAlong j 1) (· + beta * e)
      out.modify (keccakAlong j 2) (· + beta * beta * e))
      (Array.replicate keccakBits 0)).size = 1600 := by
  induction n with
  | zero => rw [List.range_zero, List.foldl_nil, Array.size_replicate]; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Array.size_modify, ih]

theorem getD_chiWeightsLoop (eq : Array E) (beta : E) {i : ℕ} (hi : i < 1600) (n : ℕ) :
    ((List.range n).foldl (fun (out : Array E) j ↦
      let e := eq.getD j 0
      let out := out.modify j (· + e)
      let out := out.modify (keccakAlong j 1) (· + beta * e)
      out.modify (keccakAlong j 2) (· + beta * beta * e))
      (Array.replicate keccakBits 0)).getD i 0 =
      ∑ j ∈ Finset.range n, ((if j = i then eq.getD j 0 else 0) +
        (if keccakAlong j 1 = i then beta * eq.getD j 0 else 0) +
        (if keccakAlong j 2 = i then beta * beta * eq.getD j 0 else 0)) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.sum_range_zero, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> rfl
  | succ n ih =>
    have hs := size_chiWeightsLoop eq beta n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [getD_modify, Array.size_modify, hs, hi, and_true]
    rw [ih, Finset.sum_range_succ]
    split_ifs <;> ring

theorem getD_chiWeights (eq : Array E) (beta : E) {i : ℕ} (hi : i < 1600) :
    (chiWeights eq beta).getD i 0 =
      ∑ j ∈ Finset.range keccakBits, ((if j = i then eq.getD j 0 else 0) +
        (if keccakAlong j 1 = i then beta * eq.getD j 0 else 0) +
        (if keccakAlong j 2 = i then beta * beta * eq.getD j 0 else 0)) := by
  unfold chiWeights
  exact getD_chiWeightsLoop eq beta hi keccakBits

theorem size_chiWeights (eq : Array E) (beta : E) : (chiWeights eq beta).size = 1600 := by
  unfold chiWeights
  exact size_chiWeightsLoop eq beta keccakBits

/-- **`chi_weights` is `batchWeights`.** -/
theorem chiWeights_eq (p : List E) (beta : E) :
    chiWeights (eqTable p) beta = (batchWeights p beta).toArray := by
  have hsz := size_chiWeights (eqTable p) beta
  refine ext_getD (by simp [hsz, batchWeights, keccakBits]) fun i h1 ↦ ?_
  have hi : i < 1600 := by omega
  have h := getD_chiWeights (eqTable p) beta hi
  rw [show keccakBits = 1600 from rfl] at h
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 hi),
    sum_scatter (fun j ↦ beta * (eqTable p).getD j 0) _ _ (along_along_41 · ·)
      (along_along_14 · ·) (fun j hj ↦ along_lt hj 4) hi,
    sum_scatter (fun j ↦ beta * beta * (eqTable p).getD j 0) _ _ (along_along_32 · ·)
      (along_along_23 · ·) (fun j hj ↦ along_lt hj 3) hi]
  simp only [batchWeights]
  rw [getD_map_range_toArray _ _ (show i < keccakBits from hi)]
  ring

/-! ## `linear_transpose` -/

/-- A list of lists over a rectangle, flattened, is one list over its `a·b` points. -/
theorem flatMap_range_map {α : Type} (a b : ℕ) (f : ℕ → ℕ → α) :
    (List.range a).flatMap (fun x ↦ (List.range b).map (f x)) =
      (List.range (a * b)).map fun k ↦ f (k / b) (k % b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.flatMap_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx := List.mem_range.1 hx
    simp only [Function.comp_apply]
    rw [show (a * b + x) / b = a by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero],
      Nat.mul_add_mod_of_lt hx]

theorem getD_setIfInBounds (A : Array E) (i k : ℕ) (a : E) :
    (A.setIfInBounds i a).getD k 0 = if i = k ∧ i < A.size then a else A.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hik : i = k
  · subst hik
    by_cases hi : i < A.size
    · simp [hi]
    · simp [hi]
  · simp [hik]

/-- The inner loop of the statement's `g`: lane `lane`'s `Z` first positions set. -/
theorem getD_setLane (v : ℕ → ℕ → E) (lane : ℕ) : ∀ (Z : ℕ) (A : Array E), 64 * lane + Z ≤ A.size →
    ∀ k, ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (v lane z)) A).getD k 0 =
      if 64 * lane ≤ k ∧ k < 64 * lane + Z then v lane (k - 64 * lane) else A.getD k 0
  | 0, A, _, k => by simp
  | Z + 1, A, hA, k => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_setIfInBounds,
      getD_setLane v lane Z A (by omega) k]
    have hs : ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (v lane z)) A).size =
        A.size := by
      clear hA
      induction Z with
      | zero => rfl
      | succ Z ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Array.size_setIfInBounds, ih]
    rw [hs]
    by_cases h1 : 64 * lane + Z = k
    · subst h1; simp [show 64 * lane + Z < A.size by omega]
    · rw [ite_eq_right (by omega)]
      by_cases h2 : 64 * lane ≤ k ∧ k < 64 * lane + Z
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem size_setLane (v : ℕ → ℕ → E) (lane Z : ℕ) (A : Array E) :
    ((List.range Z).foldl (fun g z ↦ g.setIfInBounds (64 * lane + z) (v lane z)) A).size =
      A.size := by
  induction Z with
  | zero => rfl
  | succ Z ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_setIfInBounds, ih]

/-- The statement's `g`: every lane's `64` positions set. -/
theorem getD_setLanes (v : ℕ → ℕ → E) : ∀ (L : ℕ) (A : Array E), 64 * L ≤ A.size → ∀ k,
    ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl
      (fun g z ↦ g.setIfInBounds (64 * lane + z) (v lane z)) g) A).getD k 0 =
      if k < 64 * L then v (k / 64) (k % 64) else A.getD k 0
  | 0, A, _, k => by simp
  | L + 1, A, hA, k => by
    have hs : ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl
        (fun g z ↦ g.setIfInBounds (64 * lane + z) (v lane z)) g) A).size = A.size := by
      clear hA
      induction L with
      | zero => rfl
      | succ L ih =>
        rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil, size_setLane,
          ih]
    rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil,
      getD_setLane v L 64 _ (by rw [hs]; omega) k, getD_setLanes v L A (by omega) k]
    by_cases h1 : 64 * L ≤ k ∧ k < 64 * L + 64
    · rw [ite_eq_left h1, ite_eq_left (by omega), show k / 64 = L by omega,
        show k % 64 = k - 64 * L by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : k < 64 * L
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The Rust's column sums: position `j`'s weight added to its column and slice. -/
theorem getD_columnsLoop (g : Array E) {c : ℕ} (hc : c < 320) (n : ℕ) :
    ((List.range n).foldl (fun (col : Array E) j ↦
      col.modify (64 * (j / 64 % 5) + j % 64) (· + g.getD j 0)) (Array.replicate 320 0)).getD c 0 =
      ∑ j ∈ Finset.range n, if 64 * (j / 64 % 5) + j % 64 = c then g.getD j 0 else 0 := by
  have hs : ∀ n, ((List.range n).foldl (fun (col : Array E) j ↦
      col.modify (64 * (j / 64 % 5) + j % 64) (· + g.getD j 0)) (Array.replicate 320 0)).size =
      320 := by
    intro n
    induction n with
    | zero => rw [List.range_zero, List.foldl_nil, Array.size_replicate]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_modify, ih]
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.sum_range_zero, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getD_modify, hs, ih,
      Finset.sum_range_succ]
    simp only [hc, and_true]
    split_ifs <;> ring

/-- Column `x`, slice `z`, of the Rust's column sums: the sum over the column's five rows. -/
theorem columnSum (G : ℕ → E) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ∑ j ∈ Finset.range 1600, (if 64 * (j / 64 % 5) + j % 64 = 64 * x + z then G j else 0) =
      ∑ y ∈ Finset.range 5, G (64 * (x + 5 * y) + z) := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range 1600).filter (fun j ↦ 64 * (j / 64 % 5) + j % 64 = 64 * x + z) =
      (Finset.range 5).image fun y ↦ 64 * (x + 5 * y) + z := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, he⟩
      exact ⟨j / 320, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hset, Finset.sum_image]
  intro y1 _ y2 _ h
  simp only at h
  omega

/-- Column `x`, slice `z` of `columnSums`: the sum over the column's five rows. -/
theorem getD_columnSums (g : Array E) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    (columnSums g).getD (64 * x + z) 0 = ∑ y ∈ Finset.range 5, g.getD (64 * (x + 5 * y) + z) 0 := by
  unfold columnSums
  rw [getD_columnsLoop g (by omega) keccakBits, show keccakBits = 1600 from rfl,
    columnSum (fun j ↦ g.getD j 0) hx hz]

/-- The statement's column sums, read at column `x`, slice `z`. -/
theorem getD_specColumns (g : Array E) {x z : ℕ} (hx : x < 5) (hz : z < 64) :
    ((List.range 320).map fun k ↦
        sumE ((List.range 5).map fun y ↦ g.getD (64 * (k / 64 + 5 * y) + k % 64) 0)).toArray.getD
      (64 * x + z) 0 = ∑ y ∈ Finset.range 5, g.getD (64 * (x + 5 * y) + z) 0 := by
  rw [getD_map_range_toArray _ _ (by omega), sumE_map_range,
    show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]

/-- The statement's `g` is `transposeG`. -/
theorem specG_eq (a : Array E) :
    (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
      g.setIfInBounds (64 * lane + z)
        (a.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
      (Array.replicate keccakBits 0) = transposeG a := by
  have hs : ∀ L, ((List.range L).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
      g.setIfInBounds (64 * lane + z)
        (a.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
      (Array.replicate keccakBits 0)).size = 1600 := by
    intro L
    induction L with
    | zero => rw [List.range_zero, List.foldl_nil, Array.size_replicate]; rfl
    | succ L ih =>
      rw [List.range_succ (n := L), List.foldl_append, List.foldl_cons, List.foldl_nil,
        size_setLane (fun lane z ↦ a.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0),
        ih]
  refine ext_getD (by rw [hs, transposeG, Array.size_ofFn]; rfl) fun k hk ↦ ?_
  rw [hs] at hk
  rw [getD_setLanes (fun lane z ↦ a.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)
    25 _ (by rw [Array.size_replicate]; decide) k, ite_eq_left (by omega), transposeG,
    getD_ofFn_lt _ (show k < keccakBits from hk)]

/-- **`linear_transpose` is `keccakLinearTranspose`.** -/
theorem linearTranspose_eq (a : Array E) : linearTranspose a = keccakLinearTranspose a.toList := by
  unfold linearTranspose keccakLinearTranspose
  simp only [Array.toArray_toList, specG_eq, flatMap_range_map]
  rw [show keccakBits = 1600 from rfl]
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.1 hj
  have hx : j / 64 % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hz : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [getD_columnSums _ (Nat.mod_lt _ (by norm_num)) hz,
    getD_columnSums _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
    getD_specColumns _ (Nat.mod_lt _ (by norm_num)) hz,
    getD_specColumns _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
    Nat.div_add_mod]

end

end ProverAsm.Model.KeccakGkr.Layer
