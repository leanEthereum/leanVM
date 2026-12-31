/-
  LeanVM.Guest.B1.Opening.Level0Weights

  The weights a level-0 row's cells fold by (`level0_weights`), and the fold they give.
-/

module

public import LeanVM.Core.Value.Conjugate
public import LeanVM.Guest.B1.Opening.FoldAlg
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# A level-0 row's fold, from its cells

A level-0 row is `64` lanes of `K`, two a cell: cell `j` is `p = v_(2j) + y·v_(2j+1)`. Its fold at the
level's challenges `α_0 .. α_5` is `Σ_j e_j·((1 + α_0)·v_(2j) + α_0·v_(2j+1))`, `e` the eq table of
`α_1 .. α_5`, and `conjK_fold_cell` writes the pair as `A·p + s(B'·p)`, `A = y⁵ + y²·α_0` (`l0Seed`) and
`B' = y² + y³·s⁻¹(α_0)` (`l0ConjSeed`). So the fold is `u + s(v)` for two dot products `u`, `v` of the
cells (`foldRow_eq_cells`), their weights `A·e_j` and `B'·s⁻¹(e_j)`. The guest keeps each table `e` as the
product of its `8` first weights, which take the factor `A` or `B'`, and `4` more: `l0Weights`, `24`
words.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Core.Value LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- The factor of a cell in a fold by `α`: `y⁵ + y²·α` (`Y_FIFTH + Y_SQ·α`). -/
def l0Seed (α : E) : E := E.ofLimbs 1 1 1 + E.ofLimbs 0 0 1 * α

/-- The factor of a cell under the conjugation, `s⁻¹(y⁴ + y⁶·α)`, from `β = s⁻¹(α)`: `y² + y³·β`
(`Y_SQ + Y_CUBE·β`). -/
def l0ConjSeed (β : E) : E := E.ofLimbs 0 0 1 + E.ofLimbs 1 1 0 * β

/-- **A cell's two lanes, folded by `α`**: the cell `a + y·b` holds the even lane `a` and the odd lane
`b`. -/
theorem conjK_fold_cell (a b : K) (α : E) :
    (1 + α) * ofK a + α * ofK b =
      l0Seed α * E.ofLimbs a b 0 + conjK (l0ConjSeed (unconjK α) * E.ofLimbs a b 0) := by
  rw [conjK_mul, l0ConjSeed, conjK_add, conjK_mul, conjK_unconjK, l0Seed]
  conv_lhs => rw [eq_ofLimbs α]
  conv_rhs => rw [eq_ofLimbs α]
  generalize α.limb 0 = c0, α.limb 1 = c1, α.limb 2 = c2
  simp only [conjK, one_eq_ofLimbs, ofK_eq_ofLimbs, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, mul_limbs,
    add_limbs, ofLimbs_inj]
  exact ⟨by linear_combination (-(a * c1) - b - b * c1 - b * c2) * k_two,
    by linear_combination (-a - a * c1 - a * c2 - 2 * b - b * c0 - b * c1 - 2 * b * c2) * k_two,
    by linear_combination (-a - a * c0 - a * c2 - b - b * c0 - b * c1 - b * c2) * k_two⟩

/-- One half of the weights at the point `pt`: the eq table of its coordinates `1` to `3` times `seed`, then
that of the others. -/
def l0Half (seed : E) (pt : List E) : List E :=
  (eqKernel ((pt.drop 1).take 3)).map (seed * ·) ++ eqKernel (pt.drop 4)

/-- **The weights of a level-0 row's cells** at the level's six challenges (`level0_weights`): a half for
`u`, a half at their images by `s⁻¹` for `v`. -/
def l0Weights (alphas : List E) : List E :=
  l0Half (l0Seed (alphas.getD 0 0)) alphas ++
    l0Half (l0ConjSeed ((alphas.map unconjK).getD 0 0)) (alphas.map unconjK)

theorem length_l0Half (seed : E) {pt : List E} (h : pt.length = 6) : (l0Half seed pt).length = 12 := by
  simp [l0Half, eqKernel_length, h]

theorem length_l0Weights {alphas : List E} (h : alphas.length = 6) : (l0Weights alphas).length = 24 := by
  rw [l0Weights, List.length_append, length_l0Half _ h, length_l0Half _ (by simpa using h)]

/-- A half's two weights of cell `n` multiply to its seed times the eq weight of `n`. -/
private theorem l0Half_mul (seed : E) {pt : List E} (h : pt.length = 6) {n : ℕ} (hn : n < 32) :
    (l0Half seed pt).getD (n % 8) 0 * (l0Half seed pt).getD (8 + n / 8) 0 = seed * eqAt (pt.drop 1) n := by
  have hl : ((pt.drop 1).take 3).length = 3 := by simp [h]
  have hm : ((eqKernel ((pt.drop 1).take 3)).map (seed * ·)).length = 8 := by
    rw [List.length_map, eqKernel_length, hl]; rfl
  have h4 : (pt.drop 4).length = 2 := by simp [h]
  have hs : pt.drop 1 = (pt.drop 1).take 3 ++ pt.drop 4 := by
    conv_lhs => rw [← List.take_append_drop 3 (pt.drop 1)]
    rw [List.drop_drop]
  unfold l0Half
  rw [List.getD_append _ _ _ _ (by rw [hm]; omega), List.getD_append_right _ _ _ _ (by rw [hm]; omega), hm,
    Nat.add_sub_cancel_left, eqKernel_getD, ite_eq_left (by rw [h4]; omega)]
  conv_rhs => rw [hs, eqAt_append, hl]
  rw [show (List.map (seed * ·) (eqKernel ((pt.drop 1).take 3))).getD (n % 8) 0 =
      seed * eqAt ((pt.drop 1).take 3) (n % 8) by
    rw [List.getD_eq_getElem _ _ (by rw [hm]; omega), List.getElem_map]
    have he := eqKernel_getD ((pt.drop 1).take 3) (n % 8)
    rw [ite_eq_left (by rw [hl]; omega), List.getD_eq_getElem _ _ (by rw [eqKernel_length, hl]; omega)] at he
    rw [he], mul_assoc, eqAt_mod ((pt.drop 1).take 3) n, hl]
  rfl

/-- The conjugation takes the eq weights at `s⁻¹` of a point to the point's. -/
private theorem conjK_eqAt : ∀ (pt : List E) (w : ℕ), conjK (eqAt (pt.map unconjK) w) = eqAt pt w
  | [], _ => conjK_one
  | r :: rs, w => by
    rw [List.map_cons, eqAt_cons, eqAt_cons, conjK_mul, conjK_eqAt rs]
    split
    · rw [conjK_unconjK]
    · rw [conjK_add, conjK_one, conjK_unconjK]

/-- Cell `c` of a row, its words `2c` and `2c + 1`. -/
def rowCell (row : List K) (c : ℕ) : E := E.ofLimbs (row.getD (2 * c) 0) (row.getD (2 * c + 1) 0) 0

/-- **A level-0 row's fold is `u + s(v)`**, `u` and `v` its cells' dot products with the weights: for
`64` lanes `vs`, lane `l` the row's word `l`. -/
theorem foldRow_eq_cells {vs : List E} {row : List K} (hvs : vs.length = 64)
    (hget : ∀ l < 64, vs.getD l 0 = ofK (row.getD l 0)) {alphas : List E} (h : alphas.length = 6) :
    foldRow vs alphas =
      (∑ j ∈ range 32, (l0Weights alphas).getD (j % 8) 0 * (l0Weights alphas).getD (8 + j / 8) 0 *
          rowCell row j) +
        conjK (∑ j ∈ range 32, (l0Weights alphas).getD (12 + j % 8) 0 *
          (l0Weights alphas).getD (20 + j / 8) 0 * rowCell row j) := by
  obtain ⟨α, rs, rfl⟩ : ∃ α rs, alphas = α :: rs := by
    cases alphas with
    | nil => simp at h
    | cons α rs => exact ⟨α, rs, rfl⟩
  have hb : ((α :: rs).map unconjK).length = 6 := by simpa using h
  have hA := length_l0Half (l0Seed α) h
  have hrs : rs.length = 5 := by simpa using h
  -- the weights of cell `j`
  have hu : ∀ j < 32, (l0Weights (α :: rs)).getD (j % 8) 0 * (l0Weights (α :: rs)).getD (8 + j / 8) 0 =
      l0Seed α * eqAt rs j := fun j hj ↦ by
    unfold l0Weights
    rw [List.getD_cons_zero, List.getD_append _ _ _ _ (by rw [hA]; omega),
      List.getD_append _ _ _ _ (by rw [hA]; omega), l0Half_mul _ h hj]
    rfl
  have hv : ∀ j < 32, (l0Weights (α :: rs)).getD (12 + j % 8) 0 * (l0Weights (α :: rs)).getD (20 + j / 8) 0 =
      l0ConjSeed (unconjK α) * eqAt (rs.map unconjK) j := fun j hj ↦ by
    unfold l0Weights
    rw [List.getD_cons_zero, List.getD_append_right _ _ _ _ (by rw [hA]; omega),
      List.getD_append_right _ _ _ _ (by rw [hA]; omega), hA, Nat.add_sub_cancel_left,
      show 20 + j / 8 - 12 = 8 + j / 8 by omega, l0Half_mul _ hb hj]
    rfl
  rw [foldRow_eq_sum _ _ (by simp [hvs, hrs]), List.length_cons, hrs, sum_cube_succ, conjK_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < 32 := Finset.mem_range.mp hj
  rw [hu j hj, hv j hj, hget _ (by omega), hget _ (by omega), eqKernel_getD, eqKernel_getD,
    ite_eq_left (by rw [List.length_cons, hrs]; omega), ite_eq_left (by rw [List.length_cons, hrs]; omega),
    eqAt_cons, eqAt_cons, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega,
    show (2 * j + 1) / 2 = j by omega, mul_right_comm (l0ConjSeed _), conjK_mul, conjK_eqAt,
    mul_right_comm (l0Seed _), ← add_mul, rowCell, ← conjK_fold_cell]
  ring

end
end LeanVM.Guest.B1
