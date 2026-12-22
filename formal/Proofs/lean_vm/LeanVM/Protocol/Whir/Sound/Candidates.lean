module

public import LeanVM.Protocol.Whir.NovelBasis
public import LeanVM.Parameters.Field
import LeanVM.Protocol.Whir.NovelCode
import LeanVM.Protocol.ToArkLib.Whir.Interleaved
import Mathlib.Algebra.Polynomial.Roots

/-!
# `K`-valuedness of WHIR's level-0 candidates

The facts the level-0 list's candidates rest on, limb by limb:

* `isInK_of_agree`: a codeword of the `E`-code whose entries lie in `K` on at least `2^κ`
  coordinates has a `K`-valued message: the message's limbs `1` and `2` encode `K`-codewords
  vanishing on those coordinates, hence vanish.
* `exists_map_of_isInK`: a polynomial over `E` of degree at most `d` with values in `K` at more
  than `d` points of `K` is over `K`.
-/

namespace LeanVM.Protocol.Whir.Sound

@[expose] public section

open LeanVM.Parameters LeanVM.Protocol.Whir

/-! ### `K`-valuedness -/

section Limbs

variable {κ R : ℕ}

/-- The limb `i` of a message, as a `K`-valued message. -/
def msgLimb (g : (Fin κ → Bool) → E) (i : Fin 3) : (Fin κ → Bool) → K := fun u ↦ (g u).limb i

/-- A message is the sum of its limbs in the basis `1, y, y²`. -/
theorem msg_eq_limbs (g : (Fin κ → Bool) → E) :
    g = (fun u ↦ ofK (msgLimb g 0 u)) + y • (fun u ↦ ofK (msgLimb g 1 u)) +
      (y ^ 2) • (fun u ↦ ofK (msgLimb g 2 u)) := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, msgLimb]
  conv_lhs => rw [E.eq_sum_limbs (g u)]
  ring

/-- The encoding of a message, limb by limb: limb `i` of a codeword entry is the `K`-encoding of
limb `i` of the message. -/
theorem enc_eq_ofLimbs (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = E.ofLimbs (encK κ R (msgLimb g 0) v) (encK κ R (msgLimb g 1) v)
      (encK κ R (msgLimb g 2) v) := by
  conv_lhs => rw [msg_eq_limbs g]
  rw [map_add, map_add, map_smul, map_smul, enc_ofK, enc_ofK, enc_ofK, ofLimbs_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Limb `i` of a codeword entry is the `K`-encoding of limb `i` of the message. -/
theorem limb_enc (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) (i : Fin 3) :
    (enc κ R g v).limb i = encK κ R (msgLimb g i) v := by
  rw [enc_eq_ofLimbs, limb_ofLimbs]
  fin_cases i <;> rfl

/-- A `K`-message whose encoding vanishes on `2^κ` coordinates is zero. -/
theorem eq_zero_of_encK_vanish (h : κ + R ≤ 64) (a : (Fin κ → Bool) → K)
    (S : Finset (Fin (2 ^ (κ + R)))) (hS : 2 ^ κ ≤ S.card) (hv : ∀ v ∈ S, encK κ R a v = 0) :
    a = 0 := by
  have hmem : enc κ R (fun u ↦ ofK (a u)) ∈ ReedSolomon.code (domain κ R h) (2 ^ κ) := by
    rw [← range_enc h]; exact LinearMap.mem_range_self _ _
  have h0 : enc κ R (fun u ↦ ofK (a u)) = 0 :=
    eq_of_mem_code_of_agreeOn (domain κ R h) hmem (Submodule.zero_mem _) S hS fun v hvS ↦ by
      rw [enc_ofK]; simp [hv v hvS]
  have h1 : (fun u ↦ ofK (a u)) = 0 := enc_injective h (h0.trans (map_zero _).symm)
  funext u
  exact ofK_injective ((congrFun h1 u).trans (by simp))

/-- **`K`-valuedness.** If the encoding of a message lies in `K` on at least `2^κ` coordinates,
every entry of the message lies in `K`. -/
theorem isInK_of_agree (h : κ + R ≤ 64) (g : (Fin κ → Bool) → E)
    (S : Finset (Fin (2 ^ (κ + R)))) (hS : 2 ^ κ ≤ S.card) (hK : ∀ v ∈ S, IsInK (enc κ R g v)) :
    ∀ u, IsInK (g u) := by
  have h1 := eq_zero_of_encK_vanish h (msgLimb g 1) S hS fun v hv ↦ by
    rw [← limb_enc]; exact (hK v hv).1
  have h2 := eq_zero_of_encK_vanish h (msgLimb g 2) S hS fun v hv ↦ by
    rw [← limb_enc]; exact (hK v hv).2
  exact fun u ↦ ⟨congrFun h1 u, congrFun h2 u⟩

end Limbs

/-! ### Polynomials over `K` -/

open Polynomial in
/-- **`K`-valuedness of a polynomial.** A polynomial over `E` of degree at most `d` whose values at
more than `d` points of `K` lie in `K` is over `K`: its limb `1` and `2` polynomials vanish there. -/
theorem exists_map_of_isInK {P : E[X]} {d : ℕ} (hP : P.natDegree ≤ d) (S : Finset K)
    (hS : d < S.card) (hK : ∀ x ∈ S, IsInK (P.eval (ofK x))) :
    ∃ P₀ : K[X], P = P₀.map (algebraMap K E) := by
  classical
  have hφ : ∀ a : K, algebraMap K E a = ofK a := fun _ ↦ rfl
  let L : Fin 3 → K[X] := fun i ↦ ∑ n ∈ Finset.range (d + 1), monomial n ((P.coeff n).limb i)
  have hcoeff : ∀ i n, (L i).coeff n = (P.coeff n).limb i := by
    intro i n
    simp only [L, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    by_cases hn : n < d + 1
    · rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr hn) h)]
      simp
    · have h0 : ∀ b ∈ Finset.range (d + 1),
          (if b = n then (P.coeff b).limb i else 0) = 0 := fun b hb ↦ by
        have : b ≠ n := by rintro rfl; exact hn (Finset.mem_range.mp hb)
        simp [this]
      rw [Finset.sum_eq_zero h0, coeff_eq_zero_of_natDegree_lt (by omega), limb_zero]
  have hdeg : ∀ i, (L i).natDegree ≤ d := fun i ↦ natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by exact_mod_cast hn)), limb_zero]
  have hsplit : P = (L 0).map (algebraMap K E) + C y * (L 1).map (algebraMap K E) +
      C (y ^ 2) * (L 2).map (algebraMap K E) := by
    ext n
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, coeff_map, hcoeff,
      hcoeff, hcoeff, hφ, hφ, hφ]
    conv_lhs => rw [E.eq_sum_limbs (P.coeff n)]
    ring
  have heval : ∀ x : K,
      P.eval (ofK x) = E.ofLimbs ((L 0).eval x) ((L 1).eval x) ((L 2).eval x) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [ofLimbs_eq, eval_add, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_map, eval_map,
      eval_map, ← hφ x, eval₂_hom, eval₂_hom, eval₂_hom, hφ, hφ, hφ]
    ring
  have hvan : ∀ i : Fin 3, i ≠ 0 → L i = 0 := by
    intro i hi
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun x hx ↦ ?_) ((hdeg i).trans_lt hS)
    have := hK x hx
    rw [heval] at this
    fin_cases i
    · exact absurd rfl hi
    · simpa [IsInK] using this.1
    · simpa [IsInK] using this.2
  exact ⟨L 0, by rw [hsplit, hvan 1 (by native_decide), hvan 2 (by native_decide), Polynomial.map_zero,
    mul_zero, mul_zero, add_zero, add_zero]⟩

end
end LeanVM.Protocol.Whir.Sound
