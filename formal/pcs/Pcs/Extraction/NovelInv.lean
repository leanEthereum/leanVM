/-
  Pcs.Extraction.NovelInv

  The inverse novel-basis transform the knowledge extractor decodes a committed word's lanes with:
  the subspace polynomials, the novel basis, and the inverse additive NTT on `U_κ`.
-/

module

public import Common.Statement.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The inverse novel-basis transform

* `subspacePoly i a`: the subspace polynomial `W_i(a) = ∏_{v < 2^i} (a + x_v)`, `x_v = K.ofBits v`;
  `normSubspacePoly`, its normalization `Ŵ_i`, and `novelBasis j`, the novel basis polynomial
  `X_j = ∏_{i < 64, bit i of j} Ŵ_i` (Annex D, `doc/leanvm/body/d-novel-basis.tex`).
* `novelInv κ y`: the inverse additive NTT in the novel basis on the points `x_v`, `v < 2^κ`
  (`Pcs/Extraction/Novel.lean` proves it inverts the encoding).

The knowledge extractor (`Snark/Extraction/Extractor.lean`) and the agreement-set extractor's
descent (`Pcs/Whir/Sound/DescentV.lean`) decode with it. Every definition is computable.

**Credits.** The inverse novel-basis transform is the inverse additive NTT of Lin, Chung and Han
(FOCS 2014), as in Diamond and Posen, *Polylogarithmic proofs for multilinears over binary towers*
(2024), Algorithm 2, in the point order of CompPoly's `AdditiveNTT` (Chung Thai Nguyen and Quang
Dao); no code of it is copied.
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters

/-! ## The subspace polynomials and the novel basis -/

/-- The subspace polynomial `W_i(a) = ∏_{v < 2^i} (a + x_v)`, `x_v = K.ofBits v`: it vanishes
exactly on `U_i = {x_v | v < 2^i}`. -/
def subspacePoly (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + K.ofBits v)

/-- The normalized subspace polynomial `Ŵ_i(a) = W_i(a) / W_i(x_{2^i})`. -/
def normSubspacePoly (i : ℕ) (a : K) : K :=
  subspacePoly i a * (subspacePoly i (K.ofBits (2 ^ i)))⁻¹

/-- The novel basis polynomial `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`. -/
def novelBasis (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normSubspacePoly i a else 1

/-! ## Novel-basis coefficients from evaluations

The inverse additive NTT in the novel basis `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`, `Ŵ_i` the
normalized subspace polynomial `W_i(a) / W_i(x_{2^i})`, on the points `x_v`. Stage `i` pairs the
positions `p` and `p + 2^i` (bit `i` of `p` clear) with the twiddle
`t = Ŵ_i(x_{⌊p/2^(i+1)⌋·2^(i+1)})` and maps `(lo, hi)` to `(lo + t·(lo + hi), lo + hi)`. -/

/-- Stage `i`'s twiddles over a buffer of `2^m`: entry `w` is `Ŵ_i(x_{w·2^(i+1)})`. -/
def novelTwiddles (m i : ℕ) : Array K :=
  let nrm := (subspacePoly i (K.ofBits (2 ^ i)))⁻¹
  Array.ofFn fun w : Fin (2 ^ (m - (i + 1))) ↦ subspacePoly i (K.ofBits (w.val * 2 ^ (i + 1))) * nrm

/-- The inverse butterfly stage `i` over a buffer of `2^m`. -/
def novelInvStage (m i : ℕ) (b : Array K) : Array K :=
  let tw := novelTwiddles m i
  Array.ofFn fun p : Fin (2 ^ m) ↦
    let t := tw.getD (p.val / 2 ^ (i + 1)) 0
    if p.val.testBit i then
      b.getD (p.val - 2 ^ i) 0 + b.getD p.val 0
    else
      b.getD p.val 0 + t * (b.getD p.val 0 + b.getD (p.val + 2 ^ i) 0)

/-- **The inverse transform** on `U_κ`: the evaluations `y_v`, `v < 2^κ`, through stages
`0, …, κ − 1`, give the novel-basis coefficients. -/
def novelInv (κ : ℕ) (y : Array K) : Array K :=
  (List.range κ).foldl (fun b i ↦ novelInvStage κ i b) y

end LeanVM.Extraction

end
