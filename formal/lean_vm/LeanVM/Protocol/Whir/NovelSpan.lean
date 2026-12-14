/-
  LeanVM.Protocol.Whir.NovelSpan

  The message polynomials of leanVM's encoder span exactly the polynomials of degree `< 2^κ`, and
  the message polynomial is injective.
-/

module

public import LeanVM.Protocol.Whir.NovelBasis
public import Mathlib.RingTheory.Polynomial.Basic
import LeanVM.Parameters.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The message polynomials' span

`range_msgPoly`: the `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ`;
`msgPoly_injective`: they are linearly independent (for `κ ≤ 64`).
-/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters Polynomial

@[expose] public section

/-- `deg X_⟨u⟩ < 2^κ` for `κ ≤ 64`. -/
private theorem novelE_mem_degreeLT {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) :
    novelE (bitsToNat u) ∈ degreeLT E (2 ^ κ) := by
  have hlt : bitsToNat u < 2 ^ 64 :=
    lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [natDegree_map, natDegree_novel hlt]
  exact_mod_cast bitsToNat_lt u

/-- `X_⟨u⟩` is the message polynomial of the indicator of `u`. -/
private theorem msgPoly_single {κ : ℕ} (u : Fin κ → Bool) :
    msgPoly κ (Pi.single u 1) = novelE (bitsToNat u) := by
  simp only [msgPoly, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ` (for `κ ≤ 64`). -/
theorem range_msgPoly {κ : ℕ} (hκ : κ ≤ 64) :
    LinearMap.range (msgPoly κ) = degreeLT E (2 ^ κ) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (novelE_mem_degreeLT hκ u)
  · suffices H : ∀ n ≤ 2 ^ κ, degreeLT E n ≤ LinearMap.range (msgPoly κ) from H _ le_rfl
    intro n
    induction n with
    | zero =>
      intro _ p hp
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
      have hp0 : p = 0 :=
        AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by simpa using hp m (Nat.zero_le m)
      rw [hp0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro hn p hp
      set u := (bitsEquiv κ).symm ⟨n, hn⟩ with hu_def
      have hu : bitsToNat u = n := by rw [← bitsEquiv_val, hu_def, Equiv.apply_symm_apply]
      have hn64 : n < 2 ^ 64 :=
        lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ)
      set q := novelE n
      have hqdeg : q.natDegree = n := by rw [natDegree_map, natDegree_novel hn64]
      have hq0 : q ≠ 0 := by
        rw [Ne, Polynomial.map_eq_zero_iff (algebraMap K E).injective]
        exact novel_ne_zero n
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      set c := p.coeff n / q.leadingCoeff
      have hp' : p - c • q ∈ degreeLT E n := by
        rw [mem_degreeLT, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hm with hm | hm
        · subst hm
          rw [← hqdeg, coeff_natDegree, hqdeg, div_mul_cancel₀ _ hlc, sub_self]
        · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
          rw [hp m (by exact_mod_cast hm), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
            sub_zero]
      have hq : q ∈ LinearMap.range (msgPoly κ) := ⟨Pi.single u 1, by rw [msgPoly_single, hu]⟩
      have := Submodule.add_mem _ (ih (by omega) hp') (Submodule.smul_mem _ c hq)
      rwa [sub_add_cancel] at this

/-- The message polynomial is injective (for `κ ≤ 64`): the `X_j`, `j < 2^κ`, are linearly
independent, by dimension count against `range_msgPoly`. -/
theorem msgPoly_injective {κ : ℕ} (hκ : κ ≤ 64) : Function.Injective (msgPoly κ) := by
  have hmem : ∀ g, msgPoly κ g ∈ degreeLT E (2 ^ κ) := fun g ↦
    range_msgPoly hκ ▸ LinearMap.mem_range_self _ g
  set f := (msgPoly κ).codRestrict (degreeLT E (2 ^ κ)) hmem
  have hrank : Module.finrank E ((Fin κ → Bool) → E) = Module.finrank E (degreeLT E (2 ^ κ)) := by
    rw [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv E (2 ^ κ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have : FiniteDimensional E (degreeLT E (2 ^ κ)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv E (2 ^ κ)).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    rw [← range_msgPoly hκ] at hp
    obtain ⟨g, rfl⟩ := hp
    exact ⟨g, rfl⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro a b hab
  exact hinj (Subtype.ext hab)

end
end LeanVM.Protocol.Whir
