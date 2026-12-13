/-
  Guest.Functions.Whir.CHonStatic

  The configuration facts the honest buffers' reads take, as one decidable proposition.
-/

module

public import Guest.Functions.Whir.CHead
public import Guest.Functions.Place.OsBos

/-!
# The honest buffers' configuration facts

`HonStatic c`: the levels' segments of `queries` in order within its buffer, the
out-of-domain rows and the high parts within their strides, the fold rounds' offsets, and the
buffers' sizes (`osSizesL`) at the indices the reads use, the positions' total the rate's `pos_totals` entry. `Whir/CHonStaticAll.lean` decides it for the 28 candidates.
`chain_disj`: segments in order are disjoint.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions

@[expose] public section

/-- The positions one squeeze decodes at a level. -/
abbrev sqPer (lv : OsLv) : ℕ := 128 / lv.depth

/-- **The honest buffers' configuration facts.** -/
def HonStatic (c : OsCfg) : Prop :=
  let n := c.levels.length
  let lv := fun l ↦ c.levels.getD l default
  2 ≤ n ∧ c.yrLevel + 1 = n ∧ c.yrLog ≤ yrLogCap ∧
  (∀ l < n, (lv l).posOff + (lv l).squeezes * sqPer (lv l) ≤
    (if l + 1 < n then (lv (l + 1)).posOff else osPosTotal c)) ∧
  (∀ l < n, 1 ≤ sqPer (lv l)) ∧
  (∀ l < c.yrLevel, (lv l).logCols ≤ ligColsCap ∧ (lv l).folds ≤ hsStride) ∧
  (lv 0).foldsOff = 0 ∧ (∀ l < c.yrLevel, (lv (l + 1)).foldsOff = (lv l).foldsOff + (lv l).folds) ∧
  (lv c.yrLevel).foldsOff + (lv c.yrLevel).folds = c.nFolds ∧
  osPosTotal c ≤ qWins ∧
  (osSizesL c).length = 19 + c.yrLevel ∧
  (∀ j < 11, (osSizesL c).getD j 0 = (headSizes c (osPosTotal c)).getD j 0) ∧
  (∀ l < c.yrLevel, (osSizesL c).getD (11 + l) 0 = 2 + (lv l).folds) ∧
  (osSizesL c).getD (11 + c.yrLevel) 0 = c.yrLen + (lv c.yrLevel).folds ∧
  (∀ k < 7, (osSizesL c).getD (12 + c.yrLevel + k) 0 =
    [yrLogCap, pointCap, pointCap, n * ligColsCap, n, n, 2 * n].getD k 0) ∧
  (∀ ri < ligNRates, c.levelsAt.getD ri [] = c.levels → c.posTotal.getD ri 0 = osPosTotal c) ∧
  c.posTotal.length = ligNRates ∧ (∀ r < ligNRates, c.posTotal.getD r 0 < u128Bound)

instance (c : OsCfg) : Decidable (HonStatic c) := by
  unfold HonStatic; dsimp only; infer_instance

/-- **Segments in order are disjoint.** -/
theorem chain_disj {n top : ℕ} {a w : ℕ → ℕ}
    (h : ∀ l < n, a l + w l ≤ (if l + 1 < n then a (l + 1) else top)) :
    (∀ l l', l < n → l' < n → l < l' → a l + w l ≤ a l') ∧ ∀ l < n, a l + w l ≤ top := by
  have step : ∀ l, l + 1 < n → a l + w l ≤ a (l + 1) := fun l hl ↦ by
    have := h l (by omega); simpa only [hl, ↓reduceIte] using this
  have up : ∀ d l, l + d < n → a l + w l ≤ a (l + d) + w (l + d) := by
    intro d
    induction d with
    | zero => intro l _; exact le_rfl
    | succ d ih =>
      intro l hl
      have h1 := ih l (by omega)
      have h2 := step (l + d) (by omega)
      rw [show l + (d + 1) = l + d + 1 by omega]
      omega
  refine ⟨fun l l' _ hl' hll ↦ ?_, fun l hl ↦ ?_⟩
  · have h1 := up (l' - 1 - l) l (by omega)
    have h2 := step (l + (l' - 1 - l)) (by omega)
    rw [show l + (l' - 1 - l) + 1 = l' by omega] at h2
    omega
  · have h1 := up (n - 1 - l) l (by omega)
    have h2 := h (l + (n - 1 - l)) (by omega)
    simp only [show ¬ (l + (n - 1 - l) + 1 < n) by omega, ↓reduceIte] at h2
    omega

end
end LeanVM.Guest.Functions.Whir
