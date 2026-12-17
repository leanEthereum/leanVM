module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Ranks along a line of linear maps

Along `g - t f` the rank is at least that of `f` except at most its rank many
scalars. This is an eigenvalue count after projection to the image of `f`.
If `f` has maximum rank in a space of matrices over a large enough field, every
member of the space sends the kernel of `f` into its image. The application is to
the responses of several polar forms to a common probe.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

variable {𝕜 A F : Type*} [Field 𝕜] [Fintype 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
    [AddCommGroup F] [Module 𝕜 F]

/-- A projected pencil is onto off at most as many scalars as the image dimension. -/
theorem pencil_onto (f g : A →ₗ[𝕜] F) (π : F →ₗ[𝕜] range f)
    (hπ : π.comp (range f).subtype = LinearMap.id) :
    ∃ s : Finset 𝕜, s.card ≤ finrank 𝕜 (range f) ∧ ∀ t ∉ s,
      Function.Surjective (π.comp (range (g - t • f)).subtype) := by
  classical
  obtain ⟨u, hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let L : Module.End 𝕜 (range f) := (π.comp g).comp u
  let s := Finset.univ.filter L.HasEigenvalue
  refine ⟨s, ?_, ?_⟩
  · have he (i : s) : L.HasEigenvalue i.val := (Finset.mem_filter.mp i.prop).2
    choose x hx using fun i : s ↦ (he i).exists_hasEigenvector
    have hi := L.eigenvectors_linearIndependent' Subtype.val Subtype.val_injective x hx
    simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank
  intro t ht y
  have hker : ker (L - t • 1) = ⊥ := by
    rw [← Module.End.eigenspace_def]
    by_contra hn
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Module.End.hasEigenvalue_iff.mpr hn⟩)
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (ker_eq_bot.mp hker) y
  have hx' : π (f (u x)) = x := by
    change (π.comp (range f).subtype) ((f.rangeRestrict.comp u) x) = x
    rw [hu, hπ, id_apply, id_apply]
  refine ⟨⟨_, (g - t • f).mem_range_self (u x)⟩, ?_⟩
  change π (g (u x) - t • f (u x)) = y
  rw [map_sub, map_smul, hx']
  exact hx

/-- Maximal rank on a line forces the kernel at its direction into the image. -/
theorem pencil_kernel (f g : A →ₗ[𝕜] F) (hq : finrank 𝕜 (range f) < Fintype.card 𝕜)
    (hmax : ∀ t : 𝕜, finrank 𝕜 (range (g - t • f)) ≤ finrank 𝕜 (range f))
    {a : A} (ha : f a = 0) : g a ∈ range f := by
  classical
  by_contra hn
  obtain ⟨π, hπ, hz⟩ := LinearMap.exists_extend_of_notMem LinearMap.id hn (0 : range f)
  obtain ⟨s, hs, hs'⟩ := pencil_onto f g π hπ
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset 𝕜).card by rw [Finset.card_univ]; exact hs.trans_lt hq)
  have onto := hs' t ht
  have hdim := le_antisymm (hmax t) (finrank_le_finrank_of_surjective onto)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr onto
  have hmem : g a ∈ range (g - t • f) := ⟨a, by simp [ha]⟩
  have heq : (⟨g a, hmem⟩ : range (g - t • f)) = 0 := inj (by rw [map_zero]; exact hz)
  apply hn
  rw [show g a = 0 from congrArg Subtype.val heq]
  exact (range f).zero_mem

variable {H : Type*} [AddCommGroup H] [Module 𝕜 H] [Fintype H]

/-- The fraction of probes of rank below a given rank is at most that rank over field size. -/
theorem pencil_loss (M : H →ₗ[𝕜] A →ₗ[𝕜] F) (v : H) :
    (∑ h, if finrank 𝕜 (range (M h)) < finrank 𝕜 (range (M v)) then 1 else 0) *
      Fintype.card 𝕜 ≤ Fintype.card H * finrank 𝕜 (range (M v)) := by
  classical
  let r := finrank 𝕜 (range (M v))
  let loss (h : H) : ℕ := if finrank 𝕜 (range (M h)) < r then 1 else 0
  have along (h : H) : ∑ t : 𝕜, loss (h - t • v) ≤ r := by
    obtain ⟨π, hπ⟩ := (LinearMap.id : range (M v) →ₗ[𝕜] range (M v)).exists_extend
    obtain ⟨s, hs, ht⟩ := pencil_onto (M v) (M h) π hπ
    calc
      _ ≤ ∑ t : 𝕜, if t ∈ s then 1 else 0 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hit : t ∈ s
        · rw [ite_eq_left hit]
          unfold loss
          split <;> simp
        · have hd := finrank_le_finrank_of_surjective (ht t hit)
          unfold loss
          rw [map_sub, map_smul, ite_eq_right (not_lt.mpr hd), ite_eq_right hit]
      _ = s.card := by simp
      _ ≤ r := hs
  have shift (t : 𝕜) : ∑ h, loss (h - t • v) = ∑ h, loss h := by
    exact Fintype.sum_equiv (Equiv.addRight (-(t • v))) _ _ fun h ↦
      congrArg loss (sub_eq_add_neg h _)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun h _ ↦ along h)
  rw [Finset.sum_comm] at total
  simp only [shift, Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
  rw [mul_comm]
  exact total

end

end LeanVM.Privacy
