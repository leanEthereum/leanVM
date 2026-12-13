/-
  LeanVM.Protocol.Whir.ColumnWeight

  The column weights of leanVM's binary Reed-Solomon code: a codeword entry is the inner product
  of the message with a tensor weight, whose multilinear extension is a `κ`-factor product.
-/

module

public import LeanVM.Protocol.Whir.NovelBasis
public import LeanVM.Protocol.ToArkLib.InnerProduct
import LeanVM.Protocol.ToCompPoly.Multilinear
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# Column weights

Annex D, Lemma `lem:colweight` (`doc/leanvm/body/d-novel-basis.tex`): for `x ∈ D_{κ,R}` the weight
`W_x(u) = ∏_i Ŵ_i(x)^{u_i}` (`colWeight`) satisfies

* `Enc_{κ,R}(g)[x] = ⟨W_x, g⟩ = Σ_u W_x(u)·g(u)` (`enc_eq_sum_colWeight`, for `κ ≤ 64`), and
* `mle(W_x)(r) = ∏_{i<κ} ((1 + r_i) + r_i·Ŵ_i(x))` (`eval₂Mle_colWeightTable`), where
  `colWeightTable κ x` is `W_x` as CompPoly's value table (bit `i` of the index is `u_i`) and the
  extension is `CMlPolynomialEval.eval₂Mle` into `E`, the one `answer_eqWeight` speaks of.

`colWeightE κ x` packages the two as a `Weight E κ` of the inner-product interface
(`LeanVM.Protocol.ToArkLib.InnerProduct`), whose evaluator is the product; `msgTable g` is the
message as a table.

`mle(W_x)` is the multilinear extension of the weight over the *message* cube `{0,1}^κ`, not over
the domain.
-/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval

@[expose] public section

/-! ## The column weight -/

/-- The column weight `W_x(u) = ∏_i Ŵ_i(x)^{u_i}`. -/
def colWeight {κ : ℕ} (x : K) (u : Fin κ → Bool) : K :=
  ∏ i : Fin κ, if u i then normVanishingAt i x else 1

/-- Lemma `lem:colweight`, first identity: `Enc_{κ,R}(g)[x_v] = Σ_u W_{x_v}(u)·g(u)`. -/
theorem enc_eq_sum_colWeight {κ : ℕ} (R : ℕ) (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E)
    (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = ∑ u, ofK (colWeight (K.ofBits v) u) * g u := by
  rw [enc_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelAt_bitsToNat hκ, colWeight, mul_comm]

/-- `W_x` as a value table on `κ` variables: entry `j` is `W_x` at the cube point with bits
`j`, bit `0` first. -/
def colWeightTable (κ : ℕ) (x : K) : CMlPolynomialEval K κ :=
  Vector.ofFn fun j ↦ colWeight x ((bitsEquiv κ).symm j)

/-- A message as a value table on `κ` variables. -/
def msgTable {κ : ℕ} (g : (Fin κ → Bool) → E) : CMlPolynomialEval E κ :=
  Vector.ofFn fun j ↦ g ((bitsEquiv κ).symm j)

/-- Lemma `lem:colweight`, second identity: `mle(W_x)(r) = ∏_{i<κ} ((1 + r_i) + r_i·Ŵ_i(x))`. -/
theorem eval₂Mle_colWeightTable (κ : ℕ) (x : K) (r : Vector E κ) :
    eval₂Mle (colWeightTable κ x) (algebraMap K E) r =
      ∏ i : Fin κ, ((1 + r[i]) + r[i] * ofK (normVanishingAt i x)) := by
  set f : Fin κ → Bool → E := fun i b ↦ if b then r[i] * ofK (normVanishingAt i x) else 1 + r[i]
  have hterm : ∀ j : Fin (2 ^ κ),
      (map (algebraMap K E) (colWeightTable κ x))[j] * (lagrangeBasis r)[j] =
        ∏ i : Fin κ, f i ((bitsEquiv κ).symm j i) := by
    intro j
    simp only [Fin.getElem_fin]
    rw [lagrangeBasis_getElem_nat r j.isLt]
    simp only [map, colWeightTable, colWeight, Vector.getElem_map, Vector.getElem_ofFn, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [bitsEquiv_symm_apply]
    simp only [f, CharTwo.sub_eq_add]
    split
    · rw [mul_comm]
      rfl
    · rw [map_one, one_mul]
  rw [eval₂Mle, evalMle_eq_sum, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Equiv.sum_comp (bitsEquiv κ).symm (fun u ↦ ∏ i, f i (u i)), ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [f, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- `W_x` as a weight of the inner-product interface: its cube values, and the product as the
evaluator of its extension. -/
def colWeightE (κ : ℕ) (x : K) : Weight E κ where
  onCube := map (algebraMap K E) (colWeightTable κ x)
  mle r := ∏ i : Fin κ, ((1 + r[i]) + r[i] * ofK (normVanishingAt i x))
  mle_eq r := (eval₂Mle_colWeightTable κ x r).symm

end
end LeanVM.Protocol.Whir
