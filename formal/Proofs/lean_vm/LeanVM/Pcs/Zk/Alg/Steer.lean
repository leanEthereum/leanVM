module

public import LeanVM.Pcs.Zk.Alg.Cube

/-!
# Solving for words of `K` under conditions over `E`

The two systems that the construction of a cancelling mask solves.

* **Steering by relations** (`steer_pairing`): for weights `w` over `E`, forms `R_j` that are
  linearly independent of the three conjugates of `w` (`exists_annih_pairing`), and a `K`-linear
  map `ev` onto `E^κ`, there are `X_u` whose `w`-combination is zero under every `K`-linear form
  and whose values `ev (X_u)` have any prescribed pairings with the `R_j`.
* **Lanes with prescribed values and a zero combination** (`exists_lanes`): where lanes
  interpolate on a set `Y` of points and the weights `c` span `E` over `K`, targets on `Y` whose
  `c`-combination vanishes on `Y` are met by lanes whose `c`-combination is zero.
-/

@[expose] public section

namespace LeanPcs.ZkAlg

open LeanVM.Parameters

/-! ## Independent forms have every pairing -/

section Pairing

variable {F : Type*} [Field F] {ι U : Type*} [Fintype ι] [Fintype U] [DecidableEq ι] [DecidableEq U]

/-- `ℓ ↦ (Σ_u v_i(u) ℓ_u)_i`. -/
def pairing (v : ι → U → F) : (U → F) →ₗ[F] (ι → F) where
  toFun ℓ i := ∑ u, v i u * ℓ u
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by funext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Linearly independent forms take every tuple of values.** -/
theorem pairing_surjective {v : ι → U → F} (hv : LinearIndependent F v) : Function.Surjective
    (pairing v) := by
  by_contra hns
  have hlt : LinearMap.range (pairing v) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hfy : ∀ y : ι → F, f y = ∑ i, y i * f (Pi.single i 1) := fun y ↦ by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (y i) = y i • (Pi.single i 1 : ι → F) by
      funext j; by_cases h : j = i <;> simp [h], map_smul, smul_eq_mul]
  have hvan : ∀ u, ∑ i, v i u * f (Pi.single i 1) = 0 := fun u ↦ by
    have h' : f (pairing v (Pi.single u 1)) ∈ Submodule.map f (LinearMap.range (pairing v)) :=
      ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hf] at h'
    have h'' : f (pairing v (Pi.single u 1)) = 0 := h'
    rw [hfy] at h''
    convert h'' using 2 with i
    congr 1
    simp [pairing, Pi.single_apply]
  have hrel : ∑ i, f (Pi.single i 1) • v i = 0 := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hvan u]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hz := Fintype.linearIndependent_iff.1 hv _ hrel
  apply hf0
  refine LinearMap.ext fun y ↦ ?_
  rw [hfy]
  simp [hz]

end Pairing

/-! ## Steering by relations -/

section Steer

variable {U J : Type*} [Fintype U] [Fintype J] [DecidableEq U] [DecidableEq J]

/-- **A vector orthogonal to the conjugates with prescribed pairings**: when the forms `R_j` and the
three conjugates `φ^t ∘ w` are linearly independent over `E`. -/
theorem exists_annih_pairing (R : J → U → E) (w : U → E)
    (hli : LinearIndependent E (Sum.elim R (fun t : Fin 3 ↦ fun u ↦ frob^[t] (w u))))
    (τ : J → E) :
    ∃ ℓ ∈ annih w, ∀ j, ∑ u, R j u * ℓ u = τ j := by
  classical
  obtain ⟨ℓ, hℓ⟩ := pairing_surjective hli (Sum.elim τ 0)
  refine ⟨ℓ, ?_, fun j ↦ ?_⟩
  · rw [mem_annih]
    intro t
    have := congrFun hℓ (Sum.inr t)
    simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · have := congrFun hℓ (Sum.inl j)
    simpa [pairing] using this

omit [DecidableEq U] in
/-- **Steering.** Given `ev : M → E^κ` onto and, for every `k`, a vector `ℓ_k` orthogonal to the
conjugates of `w`, some `X : U → M` has `ev (X_u) k = ℓ_k(u)` and is a relation of `w` over `K`
under every `K`-linear form `f`: `Σ_u f(X_u) w_u = 0`. -/
theorem steer {M : Type*} [AddCommGroup M] [Module K M] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : U → E) (ev : M →ₗ[K] (κ → E)) (hev : Function.Surjective ev) (ℓ : κ → U → E)
    (hℓ : ∀ k, ℓ k ∈ annih w) :
    ∃ X : U → M, (∀ f : M →ₗ[K] K, ∑ u, algebraMap K E (f (X u)) * w u = 0) ∧
      ∀ k u, ev (X u) k = ℓ k u := by
  obtain ⟨b, θ, hb⟩ := exists_trace_dual_basis
  let ν : κ → Fin 3 → U → K := fun k j u ↦ trK (θ j * ℓ k u)
  have hν : ∀ k j, ν k j ∈ rel w := fun k j ↦ trK_mem_rel (hℓ k) (θ j)
  choose H hH using fun (p : κ × Fin 3) ↦ hev (Pi.single p.1 (b p.2))
  refine ⟨fun u ↦ ∑ k, ∑ j, ν k j u • H (k, j), fun f ↦ ?_, fun k' u ↦ ?_⟩
  · have e1 : ∀ u, algebraMap K E (f (∑ k, ∑ j, ν k j u • H (k, j))) * w u =
        ∑ k, ∑ j, algebraMap K E (f (H (k, j))) * (algebraMap K E (ν k j u) * w u) := fun u ↦ by
      simp only [map_sum, map_smul, smul_eq_mul, map_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have := (mem_rel).1 (hν k j)
    rw [this, mul_zero]
  · simp only [map_sum, map_smul, Finset.sum_apply, hH, Algebra.smul_def]
    rw [Finset.sum_eq_single k' (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    rw [hb (ℓ k' u)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ν]

/-- **Steering with prescribed pairings.** With forms `R_{k,j}` that are linearly independent of the
conjugates of `w` for every `k`, and `ev` onto, some `X` is a relation of `w` under every
`K`-linear form and has the prescribed pairings `Σ_u R_{k,j}(u) ev(X_u)_k`. -/
theorem steer_pairing {M : Type*} [AddCommGroup M] [Module K M] {κ : Type*} [Fintype κ]
    [DecidableEq κ]
    (w : U → E) (ev : M →ₗ[K] (κ → E)) (hev : Function.Surjective ev) (R : κ → J → U → E)
    (hli : ∀ k, LinearIndependent E (Sum.elim (R k) (fun t : Fin 3 ↦ fun u ↦ frob^[t] (w u))))
    (τ : κ → J → E) :
    ∃ X : U → M, (∀ f : M →ₗ[K] K, ∑ u, algebraMap K E (f (X u)) * w u = 0) ∧
      ∀ k j, ∑ u, R k j u * ev (X u) k = τ k j := by
  choose ℓ hℓ hτ using fun k ↦ exists_annih_pairing (R k) w (hli k) (τ k)
  obtain ⟨X, hX, hev'⟩ := steer w ev hev ℓ hℓ
  exact ⟨X, hX, fun k j ↦ by simp only [hev']; exact hτ k j⟩

end Steer

/-! ## Lanes with prescribed values on `Y` and a zero combination -/

section Lanes

variable {U : Type*} [Fintype U] {e : ℕ}

/-- A lane at a point commutes with subtraction of the coefficients. -/
theorem laneEval_sub (Wh : Fin e → K → K) (g h : (Fin e → Bool) → K) (y : K) :
    laneEval Wh (g - h) y = laneEval Wh g y - laneEval Wh h y := by
  simp [laneEval, novel, sub_mul, Finset.sum_sub_distrib]

/-- A lane at a point as a sum over its coefficients. -/
theorem laneEval_eq (Wh : Fin e → K → K) (g : (Fin e → Bool) → K) (y : K) :
    laneEval Wh g y = ∑ x, g x * prodW (fun b ↦ Wh b y) 1 x := rfl

/-- **Lanes with prescribed values and a zero combination.** With lanes that interpolate on `Y`
(`hI`) and weights `c` that span `E` over `K` (`hc`), targets `T u` on `Y` whose `c`-combination
vanishes on `Y` are met by lanes `A u` whose `c`-combination is zero coefficient by coefficient. -/
theorem exists_lanes (Wh : Fin e → K → K) (Y : Set K)
    (hI : ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Y, laneEval Wh A y = t y)
    (c : U → E) (hc : ∀ x : E, ∃ lam : U → K, ∑ u, algebraMap K E (lam u) * c u = x)
    (T : U → K → K) (hT : ∀ y ∈ Y, ∑ u, algebraMap K E (T u y) * c u = 0) :
    ∃ A : U → (Fin e → Bool) → K, (∀ u, ∀ y ∈ Y, laneEval Wh (A u) y = T u y) ∧
      ∀ x, ∑ u, algebraMap K E (A u x) * c u = 0 := by
  classical
  choose A₁ hA₁ using fun u ↦ hI (T u)
  obtain ⟨b, θ, hb⟩ := exists_trace_dual_basis
  choose lam hlam using fun j : Fin 3 ↦ hc (b j)
  -- the defect and its `K`-coordinates
  let D : (Fin e → Bool) → E := fun x ↦ ∑ u, algebraMap K E (A₁ u x) * c u
  let Dj : Fin 3 → (Fin e → Bool) → K := fun j x ↦ trK (θ j * D x)
  have hDj : ∀ j, ∀ y ∈ Y, laneEval Wh (Dj j) y = 0 := fun j y hy ↦ by
    have hsum : ∑ x, D x * algebraMap K E (prodW (fun b ↦ Wh b y) 1 x) = 0 := by
      have : ∑ x, D x * algebraMap K E (prodW (fun b ↦ Wh b y) 1 x) =
          ∑ u, algebraMap K E (laneEval Wh (A₁ u) y) * c u := by
        simp only [D, laneEval_eq, map_sum, map_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      rw [this]
      simp only [hA₁ _ y hy]
      exact hT y hy
    rw [laneEval_eq]
    have : ∑ x, Dj j x * prodW (fun b ↦ Wh b y) 1 x =
        trK (θ j * ∑ x, D x * algebraMap K E (prodW (fun b ↦ Wh b y) 1 x)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, mul_comm _ (algebraMap K E _), ← Algebra.smul_def, map_smul, smul_eq_mul,
          mul_comm]
    rw [this, hsum, mul_zero, map_zero]
  let corr : U → (Fin e → Bool) → K := fun u ↦ ∑ j, lam j u • Dj j
  refine ⟨fun u ↦ A₁ u - corr u, fun u y hy ↦ ?_, fun x ↦ ?_⟩
  · rw [laneEval_sub, hA₁ u y hy]
    have : laneEval Wh (corr u) y = 0 := by
      have hmem : corr u ∈ GQ Wh Y :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_GQ.2 fun y hy ↦ hDj j y hy)
      exact mem_GQ.1 hmem y hy
    rw [this, sub_zero]
  · have hcorr : ∑ u, algebraMap K E (corr u x) * c u = D x := by
      simp only [corr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
          Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [hb (D x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hlam j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hcorr]
    exact sub_self _

end Lanes


end LeanPcs.ZkAlg

end
