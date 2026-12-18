module

public import LeanVM.Pcs.Zk.Alg.Frobenius
import Mathlib.Algebra.CharP.Two

/-!
# Functions on the cube: `eq`, multilinear extensions, separation, the novel basis at a point

A cube point is `x : Fin m → Bool`, a point `p : Fin m → R`.

* `cubeEq p x = Π_b (x_b ? p_b : 1 − p_b)` is `eq(p, x)`, and `mle G p = Σ_x G(x) eq(p, x)` the
  multilinear extension of `G`; `prodW a c x = Π_b (x_b ? a_b : c_b)` covers `eq` and the novel
  basis. They split along `Fin (r + s)` (`cubeEq_append`, `mle_append`), and a tensor product
  `tensor U V` has the product of the extensions (`mle_tensor`).
* **Separation** (`linearIndependent_cubeEq`): the vectors `eq(P_i, ·)` are linearly independent
  when, for each `i`, a product `Π_{b ∈ B} (t_b − κ_b)` over distinct coordinates is nonzero at
  `P_i` and zero at every other `P_j` (`Separated`).
* **Over `K ⊂ E`**: the Frobenius acts on the point (`frob_iter_cubeEq`); `mleK V p` is the
  extension of a table over `K` at a point over `E`; `V ↦ (V(z_k))_k` is onto `E^κ` when the
  conjugate points have independent `eq` vectors (`mleK_pi_surjective`), and `V ↦ V(p)` is onto `E`
  when two coordinates of `p` are outside `K` (`mleK_surjective_of_two`).
* **The novel basis at a point**: `novel Wd g = Σ_x g(x) Π_{b ∈ x} Wd_b`, a lane's polynomial at a
  point where the normalized subspace polynomials take the values `Wd`; `laneEval`, the subspace
  `GQ` of the lanes that vanish on a set of points, and its tensor products
  (`tensor_mem_GQ`, `exists_GQ_values`).
-/

@[expose] public section

namespace LeanPcs.ZkAlg

open LeanVM.Parameters

variable {R : Type*} [CommRing R]

/-! ## Product weights -/

/-- `Π_b (x_b ? a_b : c_b)`. -/
def prodW {m : ℕ} (a c : Fin m → R) (x : Fin m → Bool) : R := ∏ b, if x b then a b else c b

/-- **`eq(p, x) = Π_b (x_b ? p_b : 1 − p_b)`.** -/
def cubeEq {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) : R := ∏ b, if x b then p b else 1 - p b

/-- `eq(p, ·)` as a product of weights. -/
theorem cubeEq_eq_prodW {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) : cubeEq p x = prodW p (1 - p) x
    := rfl

/-- In characteristic `2`, `eq(p, x) = Π_b (1 + p_b + x_b)`. -/
theorem cubeEq_charTwo [CharP R 2] {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) :
    cubeEq p x = ∏ b, (1 + p b + if x b then 1 else 0) := by
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  split_ifs
  · linear_combination (-1 : R) * h2
  · linear_combination (-(p b)) * h2

/-- **The sum of a product over the cube is the product of the sums.** -/
theorem sum_prod_cube {m : ℕ} (h : Fin m → Bool → R) :
    ∑ x : Fin m → Bool, ∏ b, h b (x b) = ∏ b, (h b true + h b false) := by
  classical
  rw [← Fintype.prod_sum (fun b v ↦ h b v)]
  exact Finset.prod_congr rfl fun b _ ↦ (Fintype.sum_bool _)


/-! ## The split along `Fin (r + s)` -/

/-- A sum over a cube of `r + s` coordinates as a sum over its two parts. -/
theorem sum_cube_append {r s : ℕ} {M : Type*} [AddCommMonoid M] (G : (Fin (r + s) → Bool) → M) :
    ∑ z, G z = ∑ y : Fin s → Bool, ∑ x : Fin r → Bool, G (Fin.append x y) := by
  rw [← (Fin.appendEquiv r s).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- A product of weights splits along `Fin (r + s)`. -/
theorem prodW_append {r s : ℕ} (a c : Fin r → R) (a' c' : Fin s → R) (x : Fin r → Bool) (y : Fin s
    → Bool) :
    prodW (Fin.append a a') (Fin.append c c') (Fin.append x y) = prodW a c x * prodW a' c' y := by
  simp only [prodW, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- `eq` splits along `Fin (r + s)`. -/
theorem cubeEq_append {r s : ℕ} (p : Fin r → R) (q : Fin s → R) (x : Fin r → Bool) (y : Fin s →
    Bool) :
    cubeEq (Fin.append p q) (Fin.append x y) = cubeEq p x * cubeEq q y := by
  simp only [cubeEq, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- **The split**: summing against a product weight on `r + s` coordinates, the last `s` outside. -/
theorem sum_prodW_append {r s : ℕ} (G : (Fin (r + s) → Bool) → R) (a c : Fin r → R) (a' c' : Fin s
    → R) :
    ∑ z, G z * prodW (Fin.append a a') (Fin.append c c') z =
      ∑ y, prodW a' c' y * ∑ x, G (Fin.append x y) * prodW a c x := by
  rw [sum_cube_append]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [prodW_append]; ring

/-- The tensor `U ⊗ V` on `r + s` coordinates: `(U ⊗ V)(x ++ y) = U x · V y`. -/
def tensor {r s : ℕ} {S : Type*} [Mul S] (U : (Fin r → Bool) → S) (V : (Fin s → Bool) → S) :
    (Fin (r + s) → Bool) → S :=
  fun z ↦ U (fun b ↦ z (Fin.castAdd s b)) * V (fun b ↦ z (Fin.natAdd r b))

/-- The tensor product at a point of two parts is the product of the values. -/
theorem tensor_append {r s : ℕ} {S : Type*} [Mul S] (U : (Fin r → Bool) → S) (V : (Fin s → Bool) →
    S)
    (x : Fin r → Bool) (y : Fin s → Bool) : tensor U V (Fin.append x y) = U x * V y := by
  simp only [tensor, Fin.append_left, Fin.append_right]

/-- A multiplicative map commutes with the tensor product. -/
theorem tensor_map {r s : ℕ} {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (U : (Fin r → Bool) → S)
    (V : (Fin s → Bool) → S) :
    (fun z ↦ f (tensor U V z)) = tensor (fun x ↦ f (U x)) (fun y ↦ f (V y)) := by
  funext z; simp only [tensor, map_mul]

/-- **The tensor's sum is the product of the sums.** -/
theorem sum_prodW_tensor {r s : ℕ} (U : (Fin r → Bool) → R) (V : (Fin s → Bool) → R) (a c : Fin r →
    R)
    (a' c' : Fin s → R) :
    ∑ z, tensor U V z * prodW (Fin.append a a') (Fin.append c c') z =
      (∑ x, U x * prodW a c x) * ∑ y, V y * prodW a' c' y := by
  rw [sum_prodW_append, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [tensor_append]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-! ## Multilinear extensions -/

/-- **The multilinear extension** `G(p) = Σ_x G(x) eq(p, x)`. -/
def mle {m : ℕ} (G : (Fin m → Bool) → R) (p : Fin m → R) : R := ∑ x, G x * cubeEq p x

/-- The multilinear extension is additive in the table. -/
theorem mle_add {m : ℕ} (G H : (Fin m → Bool) → R) (p : Fin m → R) : mle (G + H) p = mle G p + mle
    H p := by
  simp [mle, add_mul, Finset.sum_add_distrib]

/-- The multilinear extension commutes with a scalar. -/
theorem mle_smul {m : ℕ} (a : R) (G : (Fin m → Bool) → R) (p : Fin m → R) : mle (a • G) p = a * mle
    G p := by
  simp [mle, Finset.mul_sum, mul_assoc]

/-- **The extension at a point of two parts**: `G(p ++ q) = Σ_y eq(q, y) G(·, y)(p)`. -/
theorem mle_append {r s : ℕ} (G : (Fin (r + s) → Bool) → R) (p : Fin r → R) (q : Fin s → R) :
    mle G (Fin.append p q) = ∑ y, cubeEq q y * mle (fun x ↦ G (Fin.append x y)) p := by
  unfold mle
  have h1 : (1 : Fin (r + s) → R) - Fin.append p q = Fin.append (1 - p) (1 - q) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp
  simp only [cubeEq_eq_prodW, h1]
  exact sum_prodW_append G p (1 - p) q (1 - q)

/-- **The tensor's extension**: `(U ⊗ V)(p ++ q) = U(p) V(q)`. -/
theorem mle_tensor {r s : ℕ} (U : (Fin r → Bool) → R) (V : (Fin s → Bool) → R) (p : Fin r → R)
    (q : Fin s → R) : mle (tensor U V) (Fin.append p q) = mle U p * mle V q := by
  unfold mle
  have h1 : (1 : Fin (r + s) → R) - Fin.append p q = Fin.append (1 - p) (1 - q) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp
  simp only [cubeEq_eq_prodW, h1]
  exact sum_prodW_tensor U V p (1 - p) q (1 - q)

/-- **A product of affine functions of the coordinates is its own multilinear extension**:
`Σ_x Π_b (u_b + v_b x_b) eq(p, x) = Π_b (u_b + v_b p_b)`. -/
theorem mle_affine {m : ℕ} (u v : Fin m → R) (p : Fin m → R) :
    mle (fun x ↦ ∏ b, (u b + v b * if x b then 1 else 0)) p = ∏ b, (u b + v b * p b) := by
  unfold mle cubeEq
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prod_cube (fun b v' ↦ (u b + v b * if v' then 1 else 0) * if v' then p b else 1 - p b)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [ite_true, ite_false, Bool.false_eq_true]
  ring

/-- **Separation's products**: `t ↦ Π_{b ∈ B} (t_b − κ_b)` on the cube extends to itself. -/
theorem mle_prod_sub {m : ℕ} (B : Finset (Fin m)) (κ : Fin m → R) (p : Fin m → R) :
    mle (fun x ↦ ∏ b ∈ B, ((if x b then 1 else 0) - κ b)) p = ∏ b ∈ B, (p b - κ b) := by
  classical
  have key := mle_affine (fun b ↦ if b ∈ B then -κ b else 1) (fun b ↦ if b ∈ B then 1 else 0) p
  have e : ∀ t : Fin m → R, ∏ b, ((if b ∈ B then -κ b else 1) + (if b ∈ B then 1 else 0) * t b) =
      ∏ b ∈ B, (t b - κ b) := by
    intro t
    rw [← Finset.prod_subset (Finset.subset_univ B) (fun b _ hb ↦ by simp [hb])]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    simp only [hb, ite_true]; ring
  rw [e p] at key
  rw [← key]
  unfold mle
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact congrArg (· * cubeEq p x) (e (fun b ↦ if x b then 1 else 0)).symm


/-! ## Separation, over any field -/

section B

variable {F : Type*} [Field F] {ι : Type*} {m : ℕ}

/-- `Π_{b ∈ B} (t_b − κ_b)` separates `P i` from the other points. -/
def Separates (P : ι → Fin m → F) (i : ι) (B : Finset (Fin m)) (κ : Fin m → F) : Prop :=
  (∏ b ∈ B, (P i b - κ b)) ≠ 0 ∧ ∀ j, j ≠ i → ∏ b ∈ B, (P j b - κ b) = 0

/-- Every point is separated from the others by some product over distinct coordinates. -/
def Separated (P : ι → Fin m → F) : Prop := ∀ i, ∃ B κ, Separates P i B κ

/-- **Separation.** Separated points have linearly independent `eq` vectors. -/
theorem linearIndependent_cubeEq [Fintype ι] {P : ι → Fin m → F} (h : Separated P) :
    LinearIndependent F (fun i ↦ cubeEq (P i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨B, κ, hne, hzero⟩ := h i
  -- pair the relation with the separating product
  have hpair : ∑ x, (∏ b ∈ B, ((if x b then 1 else 0) - κ b)) * (∑ j, g j • cubeEq (P j)) x = 0 :=
      by
    rw [hg]; simp
  have : ∑ x, (∏ b ∈ B, ((if x b then 1 else 0) - κ b)) * (∑ j, g j • cubeEq (P j)) x =
      ∑ j, g j * ∏ b ∈ B, (P j b - κ b) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mle_prod_sub B κ (P j), mle, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [this, Finset.sum_eq_single i (fun j _ hj ↦ by rw [hzero j hj, mul_zero]) (by simp)] at hpair
  exact (mul_eq_zero.1 hpair).resolve_right hne

end B

/-! ## Conjugate points over `K ⊂ E` -/


variable {m : ℕ}

/-- **`φ^t (eq(p, x)) = eq(φ^t p, x)`.** -/
theorem frob_iter_cubeEq (t : ℕ) (p : Fin m → E) (x : Fin m → Bool) :
    frob^[t] (cubeEq p x) = cubeEq (fun b ↦ frob^[t] (p b)) x := by
  unfold cubeEq
  rw [frob_iter_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  split_ifs
  · rfl
  · rw [frob_iter_sub, frob_iter_one]

/-- The multilinear extension of a `K`-valued function at an `E`-point. -/
def mleK (V : (Fin m → Bool) → K) (p : Fin m → E) : E := mle (fun x ↦ algebraMap K E (V x)) p

/-- `φ^t (V(p)) = V(φ^t p)` for `K`-valued `V`. -/
theorem frob_iter_mleK (t : ℕ) (V : (Fin m → Bool) → K) (p : Fin m → E) :
    frob^[t] (mleK V p) = mleK V (fun b ↦ frob^[t] (p b)) := by
  unfold mleK mle
  rw [frob_iter_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [frob_iter_mul, frob_iter_algebraMap, frob_iter_cubeEq]

/-- **Tables over `K` reach `E^κ` at points over `E`**: if the `eq` vectors of the conjugates
`φ^t(z_k)` are linearly independent, then `V ↦ (V(z_k))_k` maps the tables over `K` onto `E^κ`. -/
theorem mleK_pi_surjective {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → Fin m → E)
    (h : LinearIndependent E (fun q : κ × Fin 3 ↦ cubeEq (fun b ↦ frob^[q.2] (z q.1 b)))) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ fun k ↦ mleK V (z k)) := by
  have hs := combo_surjective (fun k x ↦ cubeEq (z k) x) (by
    convert h using 2 with q
    funext x
    exact frob_iter_cubeEq _ _ _)
  intro e
  obtain ⟨V, hV⟩ := hs e
  refine ⟨V, ?_⟩
  rw [← hV]
  funext k
  rw [combo_apply]
  rfl

/-- Tables over `K` reach `E^κ` at points whose conjugates are separated. -/
theorem mleK_pi_surjective_of_separated {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → Fin m → E)
    (h : Separated (fun q : κ × Fin 3 ↦ fun b ↦ frob^[q.2] (z q.1 b))) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ fun k ↦ mleK V (z k)) :=
  mleK_pi_surjective z (linearIndependent_cubeEq h)

/-- An element outside `K` differs from its Frobenius, at every iterate. -/
theorem frob_iter_ne_succ {x : E} (hx : x ∉ Set.range (algebraMap K E)) (t : ℕ) :
    frob^[t] x ≠ frob^[t + 1] x := by
  intro h
  rw [Function.iterate_succ_apply'] at h
  have := frob_iter_injective t
  rw [← Function.iterate_succ_apply' (frob), Function.iterate_succ_apply] at h
  exact frob_ne_self_of_notMem hx (this h).symm

/-- An element outside `K` differs from the Frobenius of its Frobenius, at every iterate. -/
theorem frob_iter_ne_succ_succ {x : E} (hx : x ∉ Set.range (algebraMap K E)) (t : ℕ) :
    frob^[t] x ≠ frob^[t + 2] x := by
  intro h
  rw [show t + 2 = 2 + t by omega, Function.iterate_add_apply] at h
  have h' : frob^[t] x = frob^[t] (frob^[2] x) := by
    rw [h, ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  exact frob_frob_ne_self_of_notMem hx (frob_iter_injective t h').symm

/-- **Two coordinates outside `K` separate the three conjugates of a point.** -/
theorem separated_conj_of_two {κ : Type*} (p : Fin m → E) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (h₁ : p b₁ ∉ Set.range (algebraMap K E)) (h₂ : p b₂ ∉ Set.range (algebraMap K E))
    [Subsingleton κ] :
    Separated (fun q : κ × Fin 3 ↦ fun b ↦ frob^[q.2] (p b)) := by
  classical
  rintro ⟨k, t⟩
  refine ⟨{b₁, b₂}, fun b ↦ if b = b₁ then frob^[t + 1] (p b₁) else frob^[t + 2] (p b₂), ?_, ?_⟩
  · rw [Finset.prod_pair hb]
    simp only [hb.symm, ite_true, ite_false]
    exact mul_ne_zero (sub_ne_zero.2 (frob_iter_ne_succ h₁ t)) (sub_ne_zero.2
        (frob_iter_ne_succ_succ h₂ t))
  · rintro ⟨k', s⟩ hne
    have hs : s ≠ t := fun hst ↦ hne (by rw [Subsingleton.elim k' k, hst])
    rw [Finset.prod_pair hb]
    simp only [hb.symm, ite_true, ite_false]
    have hst : (t.val + 1) % 3 = s.val ∨ (t.val + 2) % 3 = s.val := by
      have := s.isLt; have := t.isLt
      have : s.val ≠ t.val := fun h ↦ hs (Fin.ext h)
      omega
    rcases hst with h | h
    · apply mul_eq_zero_of_left
      rw [← h, frob_iter_mod_three, sub_self]
    · apply mul_eq_zero_of_right
      rw [← h, frob_iter_mod_three, sub_self]

/-- **Tables over `K` reach `E` at a point with two coordinates outside `K`**: `V ↦ V(p)` is onto
`E`. -/
theorem mleK_surjective_of_two (p : Fin m → E) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (h₁ : p b₁ ∉ Set.range (algebraMap K E)) (h₂ : p b₂ ∉ Set.range (algebraMap K E)) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ mleK V p) := by
  have := mleK_pi_surjective_of_separated (κ := Unit) (fun _ ↦ p)
    (separated_conj_of_two p hb h₁ h₂)
  intro e
  obtain ⟨V, hV⟩ := this (fun _ ↦ e)
  exact ⟨V, congrFun hV ()⟩


/-! ## The novel basis at a point -/

section Ring

variable {R : Type*} [CommRing R]

/-- **A lane at a point, in the novel basis**: `Σ_x g(x) Π_{b ∈ x} Wd_b`, `Wd_b = Ŵ_b(y)`. -/
def novel {m : ℕ} (Wd : Fin m → R) (g : (Fin m → Bool) → R) : R := ∑ x, g x * prodW Wd 1 x

/-- A lane at a point is additive in its coefficients. -/
theorem novel_add {m : ℕ} (Wd : Fin m → R) (g h : (Fin m → Bool) → R) :
    novel Wd (g + h) = novel Wd g + novel Wd h := by
  simp [novel, add_mul, Finset.sum_add_distrib]

/-- The constant `1` on `Fin (r + s)` is the constant `1` on its two parts. -/
theorem one_append {r s : ℕ} : (1 : Fin (r + s) → R) = Fin.append (1 : Fin r → R) (1 : Fin s → R)
    := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp

/-- **The split of a lane**: the last `s` bits outside. -/
theorem novel_append {r s : ℕ} (Wd : Fin r → R) (Wd' : Fin s → R) (G : (Fin (r + s) → Bool) → R) :
    novel (Fin.append Wd Wd') G = ∑ y, prodW Wd' 1 y * novel Wd (fun x ↦ G (Fin.append x y)) := by
  unfold novel
  rw [one_append]
  exact sum_prodW_append G Wd 1 Wd' 1

/-- **The top bit (`h` of §2)**: `L = A + Ŵ_top · B`, `A` the half at bit `0`, `B` at bit `1`. -/
theorem novel_top {r : ℕ} (Wd : Fin r → R) (w : R) (G : (Fin (r + 1) → Bool) → R) :
    novel (Fin.append Wd (fun _ ↦ w)) G =
      novel Wd (fun x ↦ G (Fin.append x (fun _ ↦ false))) +
        w * novel Wd (fun x ↦ G (Fin.append x (fun _ ↦ true))) := by
  rw [novel_append]
  have hcube : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : y 0
    · left; funext i; rw [Subsingleton.elim i 0, h]
    · right; funext i; rw [Subsingleton.elim i 0, h]
  rw [hcube, Finset.sum_pair (by intro h; simpa using congrFun h 0)]
  simp [prodW]

/-- **A tensor's lane is the product of the lanes**: `(U ⊗ V)(y) = U(y) · V'(y)`. -/
theorem novel_tensor {r s : ℕ} (Wd : Fin r → R) (Wd' : Fin s → R) (U : (Fin r → Bool) → R)
    (V : (Fin s → Bool) → R) : novel (Fin.append Wd Wd') (tensor U V) = novel Wd U * novel Wd' V :=
        by
  unfold novel
  rw [one_append]
  exact sum_prodW_tensor U V Wd 1 Wd' 1

end Ring

/-! ## `G_Q` over `K` -/



/-- **A lane of coefficients over `K` at a point `y` of `K`**, the normalized subspace polynomials
given as functions `Wh b : K → K`. -/
def laneEval {m : ℕ} (Wh : Fin m → K → K) (g : (Fin m → Bool) → K) (y : K) : K :=
  novel (fun b ↦ Wh b y) g

/-- **`G_Q`**: the coefficient vectors whose lane vanishes at every point of `Q`. -/
def GQ {m : ℕ} (Wh : Fin m → K → K) (Q : Set K) : Submodule K ((Fin m → Bool) → K) where
  carrier := {g | ∀ y ∈ Q, laneEval Wh g y = 0}
  add_mem' {g h} hg hh y hy := by
    rw [laneEval, novel_add, ← laneEval, ← laneEval, hg y hy, hh y hy, add_zero]
  zero_mem' y _ := by simp [laneEval, novel]
  smul_mem' a g hg y hy := by
    have := hg y hy
    simp only [laneEval, novel, Pi.smul_apply, smul_eq_mul] at this ⊢
    calc ∑ x, a * g x * prodW (fun b ↦ Wh b y) 1 x = a * ∑ x, g x * prodW (fun b ↦ Wh b y) 1 x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]

/-- A lane is in `GQ Wh Q` when it vanishes at every point of `Q`. -/
theorem mem_GQ {m : ℕ} {Wh : Fin m → K → K} {Q : Set K} {g : (Fin m → Bool) → K} :
    g ∈ GQ Wh Q ↔ ∀ y ∈ Q, laneEval Wh g y = 0 := Iff.rfl

/-- Functions appended along `Fin (r + s)`, applied to an argument. -/
theorem append_apply_fun {r s : ℕ} {α β : Type*} (u : Fin r → α → β) (v : Fin s → α → β) (y : α) :
    (fun b ↦ Fin.append u v b y) = Fin.append (fun b ↦ u b y) (fun b ↦ v b y) := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp

/-- **`U ⊗ V ∈ G_Q` when `U ∈ G_Q`** (on the low bits): its lane is `U(Y) V'(Y)`. -/
theorem tensor_mem_GQ {r s : ℕ} {Wlo : Fin r → K → K} {Whi : Fin s → K → K} {Q : Set K}
    {U : (Fin r → Bool) → K} (hU : U ∈ GQ Wlo Q) (V : (Fin s → Bool) → K) :
    tensor U V ∈ GQ (Fin.append Wlo Whi) Q := by
  intro y hy
  simp only [laneEval]
  rw [append_apply_fun, novel_tensor]
  have := hU y hy
  simp only [laneEval] at this
  rw [this, zero_mul]

/-! ## Lanes that vanish on a set and take values at points -/

/-- The extension of a tensor product over `K` is the product of the extensions. -/
theorem mleK_tensor {r s : ℕ} (U : (Fin r → Bool) → K) (V : (Fin s → Bool) → K) (p : Fin r → E)
    (q : Fin s → E) : mleK (tensor U V) (Fin.append p q) = mleK U p * mleK V q := by
  unfold mleK
  rw [show (fun x ↦ algebraMap K E (tensor U V x)) =
      tensor (fun x ↦ algebraMap K E (U x)) (fun y ↦ algebraMap K E (V y)) from
    tensor_map (algebraMap K E : K →ₙ* E) U V]
  exact mle_tensor _ _ p q

/-- **A tensor product with any values**: with `U` nonzero at the low coordinates of each point and
`V ↦ (V(z_k,hi))_k` onto `E^κ`, some `U ⊗ V` takes any prescribed values at the points. -/
theorem exists_tensor_values {r s : ℕ} {κ : Type*} (U : (Fin r → Bool) → K) (zlo : κ → Fin r → E)
    (zhi : κ → Fin s → E) (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hV : Function.Surjective (fun V : (Fin s → Bool) → K ↦ fun k ↦ mleK V (zhi k))) (e : κ → E) :
    ∃ V : (Fin s → Bool) → K, ∀ k, mleK (tensor U V) (Fin.append (zlo k) (zhi k)) = e k := by
  obtain ⟨V, hV⟩ := hV (fun k ↦ e k / mleK U (zlo k))
  refine ⟨V, fun k ↦ ?_⟩
  have h := congrFun hV k
  simp only at h
  rw [mleK_tensor, h, mul_div_cancel₀ _ (hU k)]

/-- **The lanes that vanish on `Q` reach `E^κ`**: given `U` in `GQ` of the low coordinates, nonzero
at the low coordinates of each point, and `V ↦ (V(z_k,hi))_k` onto `E^κ`, some `G` in `GQ` takes
any prescribed values at the points. -/
theorem exists_GQ_values {r s : ℕ} {κ : Type*} {Wlo : Fin r → K → K} (Whi : Fin s → K → K) {Q : Set
    K}
    {U : (Fin r → Bool) → K} (hUQ : U ∈ GQ Wlo Q) (zlo : κ → Fin r → E) (zhi : κ → Fin s → E)
    (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hV : Function.Surjective (fun V : (Fin s → Bool) → K ↦ fun k ↦ mleK V (zhi k))) (e : κ → E) :
    ∃ G ∈ GQ (Fin.append Wlo Whi) Q, ∀ k, mleK G (Fin.append (zlo k) (zhi k)) = e k := by
  obtain ⟨V, hV⟩ := exists_tensor_values U zlo zhi hU hV e
  exact ⟨tensor U V, tensor_mem_GQ hUQ V, hV⟩

/-- The lanes that vanish on `Q` reach `E^κ`, the high coordinates' conjugates being separated. -/
theorem exists_GQ_values_of_separated {r s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Wlo : Fin r → K → K} (Whi : Fin s → K → K) {Q : Set K} {U : (Fin r → Bool) → K} (hUQ : U ∈ GQ
        Wlo Q)
    (zlo : κ → Fin r → E) (zhi : κ → Fin s → E) (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hsep : Separated (fun q : κ × Fin 3 ↦ fun b ↦ frob^[q.2] (zhi q.1 b))) (e : κ → E) :
    ∃ G ∈ GQ (Fin.append Wlo Whi) Q, ∀ k, mleK G (Fin.append (zlo k) (zhi k)) = e k :=
  exists_GQ_values Whi hUQ zlo zhi hU (mleK_pi_surjective_of_separated zhi hsep) e


end LeanPcs.ZkAlg

end
