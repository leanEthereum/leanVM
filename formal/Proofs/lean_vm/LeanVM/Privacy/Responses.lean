module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A certificate from observations of polar responses

For one label the observation map factors through the retained linear data
and a table of responses to fixed columns. The observed rank can certify that
each nonzero combination of the forms still gives independent responses on
the kernel of the retained data. The factorization and rank are premises.
See `doc/zk/recursion/certificate.md` for the application.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

variable {𝕜 D Y V O I : Type*} [Field 𝕜] [AddCommGroup D] [Module 𝕜 D]
    [AddCommGroup Y] [Module 𝕜 Y] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup O] [Module 𝕜 O]

/-- Observing enough independent linear functions of a map proves it is onto. -/
theorem onto_of_readout [FiniteDimensional 𝕜 Y] (f : D →ₗ[𝕜] Y) (read : Y →ₗ[𝕜] O)
    (h : finrank 𝕜 Y ≤ finrank 𝕜 (range (read.comp f))) :
    Function.Surjective f := by
  rw [range_comp] at h
  exact range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((range f).finrank_le.antisymm (h.trans (Submodule.finrank_map_le read (range f)))))

/-- Combine the forms at each column, restricted to changes that fix the linear data. -/
def onKernel (y : D →ₗ[𝕜] Y) (b : D →ₗ[𝕜] (I → V)) (a : V →ₗ[𝕜] 𝕜) :
    ker y →ₗ[𝕜] (I → 𝕜) :=
  (LinearMap.pi fun i ↦ a.comp ((LinearMap.proj i).comp b)).domRestrict (ker y)

/-- The response at a column is the same linear combination as at all other columns. -/
theorem onKernel_apply (y : D →ₗ[𝕜] Y) (b : D →ₗ[𝕜] (I → V)) (a : V →ₗ[𝕜] 𝕜)
    (x : ker y) (i : I) : onKernel y b a x i = a (b x i) := rfl

/-- A nonzero combination can prescribe every response, leaving all linear data zero. -/
theorem onKernel_onto (y : D →ₗ[𝕜] Y) (b : D →ₗ[𝕜] (I → V))
    (h : Function.Surjective (y.prod b)) {a : V →ₗ[𝕜] 𝕜} (ha : a ≠ 0) :
    Function.Surjective (onKernel y b a) := by
  have hne : ∃ v : V, a v ≠ 0 := by
    by_contra! hz
    exact ha (LinearMap.ext hz)
  obtain ⟨v, hv⟩ := hne
  intro w
  obtain ⟨x, hx⟩ := h (0, fun i ↦ (w i / a v) • v)
  have hy : y x = 0 := congrArg Prod.fst hx
  have hb : b x = fun i ↦ (w i / a v) • v := congrArg Prod.snd hx
  refine ⟨⟨x, hy⟩, ?_⟩
  funext i
  rw [onKernel_apply]
  change a (b x i) = w i
  rw [hb, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- A rank certificate for the combined observations gives the full column count. -/
theorem response_rank [Fintype I] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 V]
    (y : D →ₗ[𝕜] Y) (b : D →ₗ[𝕜] (I → V)) (read : Y × (I → V) →ₗ[𝕜] O)
    (h : finrank 𝕜 Y + Fintype.card I * finrank 𝕜 V ≤
      finrank 𝕜 (range (read.comp (y.prod b))))
    {a : V →ₗ[𝕜] 𝕜} (ha : a ≠ 0) :
    finrank 𝕜 (range (onKernel y b a)) = Fintype.card I := by
  have hj : Function.Surjective (y.prod b) := by
    apply onto_of_readout _ read
    simpa only [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] using h
  rw [range_eq_top.mpr (onKernel_onto y b hj ha), finrank_top, finrank_pi]

/-- With 200 live coordinates and sixteen columns the target is `200 + 16 * m`. -/
theorem sixteen_responses {m : ℕ} (y : D →ₗ[𝕜] (Fin 200 → 𝕜))
    (b : D →ₗ[𝕜] (Fin 16 → Fin m → 𝕜))
    (read : (Fin 200 → 𝕜) × (Fin 16 → Fin m → 𝕜) →ₗ[𝕜] O)
    (h : 200 + 16 * m ≤ finrank 𝕜 (range (read.comp (y.prod b))))
    {a : (Fin m → 𝕜) →ₗ[𝕜] 𝕜} (ha : a ≠ 0) :
    finrank 𝕜 (range (onKernel y b a)) = 16 := by
  have hc : Fintype.card (Fin 16) = 16 := Fintype.card_fin _
  exact (response_rank y b read (by simpa only [finrank_pi, Fintype.card_fin] using h)
    ha).trans hc

end

end LeanVM.Privacy
