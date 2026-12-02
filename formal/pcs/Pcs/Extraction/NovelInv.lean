module

public import Common.Statement.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The subspace polynomials and the inverse novel-basis transform

The subspace polynomials (`subspacePoly`), their normalized forms and the novel basis
(`normSubspacePoly`, `novelBasis`), and the novel-basis coefficients from evaluations (`novelInv`): the
inverse additive NTT of Annex D (`doc/leanvm/body/d-novel-basis.tex`), which the knowledge extractor
(`Extraction/Extractor.lean`) runs.
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters

/-! ## The subspace polynomials -/

/-- The subspace polynomial `W_i(a) = ∏_{v < 2^i} (a + x_v)`, `x_v = K.ofBits v`: it vanishes
exactly on `U_i = {x_v | v < 2^i}`. -/
def subspacePoly (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + K.ofBits v)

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

/-- The normalized subspace polynomial `Ŵ_i(a) = W_i(a) / W_i(x_{2^i})`. -/
def normSubspacePoly (i : ℕ) (a : K) : K :=
  subspacePoly i a * (subspacePoly i (K.ofBits (2 ^ i)))⁻¹

/-- The novel basis polynomial `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`. -/
def novelBasis (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normSubspacePoly i a else 1

end LeanVM.Extraction

end
