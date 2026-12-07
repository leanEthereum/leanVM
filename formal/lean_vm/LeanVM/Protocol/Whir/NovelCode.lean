/-
  LeanVM.Protocol.Whir.NovelCode

  The range of leanVM's encoder `Enc_{κ,R}`: exactly the Reed-Solomon code of degree `2^κ` on
  `D_{κ,R}`, and the encoder injective.
-/

module

public import LeanVM.Protocol.Whir.NovelSpan
public import ArkLib.Data.CodingTheory.ReedSolomon
import LeanVM.Parameters.Field

/-!
# The encoder's range

The claims of Annex D Definition `def:enc` on the definitions of `NovelBasis`, for
`κ + R ≤ 64`: `enc_eq_evalOnPoints`, `range_enc` and `enc_injective`, from the message
polynomials' span (`NovelSpan`).
-/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters Polynomial

@[expose] public section

/-- `Enc_{κ,R}(g)` is `P_g` evaluated on `D_{κ,R}`. -/
theorem enc_eq_evalOnPoints {κ R : ℕ} (h : κ + R ≤ 64) (g : (Fin κ → Bool) → E) :
    enc κ R g = ReedSolomon.evalOnPoints (domain κ R h) (msgPoly κ g) := by
  funext v
  simp only [enc_apply, ReedSolomon.evalOnPoints, msgPoly, LinearMap.coe_mk, AddHom.coe_mk,
    eval_finsetSum, eval_smul, smul_eq_mul, domain, Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_map, show ofK (K.ofBits v) = algebraMap K E (K.ofBits v) from rfl, eval₂_hom,
    eval_novel]
  rfl

/-- The range of `Enc_{κ,R}` is the Reed-Solomon code of degree `2^κ` on `D_{κ,R}`. -/
theorem range_enc {κ R : ℕ} (h : κ + R ≤ 64) :
    LinearMap.range (enc κ R) = ReedSolomon.code (domain κ R h) (2 ^ κ) := by
  have : enc κ R = (ReedSolomon.evalOnPoints (domain κ R h)).comp (msgPoly κ) :=
    LinearMap.ext fun g ↦ enc_eq_evalOnPoints h g
  rw [this, LinearMap.range_comp, range_msgPoly (by omega), ReedSolomon.code]

/-- `Enc_{κ,R}` is injective for `κ + R ≤ 64`: a polynomial of degree `< 2^κ` vanishing on the
`2^(κ+R)` points of `D_{κ,R}` is zero. -/
theorem enc_injective {κ R : ℕ} (h : κ + R ≤ 64) : Function.Injective (enc κ R) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  apply msgPoly_injective (show κ ≤ 64 by omega)
  rw [map_zero]
  have hmem : msgPoly κ g ∈ degreeLT E (2 ^ κ) :=
    range_msgPoly (show κ ≤ 64 by omega) ▸ LinearMap.mem_range_self _ g
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (domain κ R h).injective
    (fun v ↦ ?_) ?_
  · have := congrFun (enc_eq_evalOnPoints h g) v
    rw [hg] at this
    exact this.symm
  · rw [Fintype.card_fin]
    rw [mem_degreeLT] at hmem
    have hlt : (msgPoly κ g).natDegree < 2 ^ κ := by
      by_cases h0 : msgPoly κ g = 0
      · rw [h0, natDegree_zero]
        exact Nat.two_pow_pos κ
      · exact (natDegree_lt_iff_degree_lt h0).mpr hmem
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))

end
end LeanVM.Protocol.Whir
