module

public import LeanVM.Ram.Price.Decoder.Basic
public import LeanVM.Guest.DecodeR.Tables

/-!
# The fast decoder's prices: the lane table and its reads

The models of the dictionary's keys (`tagKey`: `85` at a lane, `4m + 61` below `2^(64m)`) and of
`Guest/DecodeR/Tables.lean`'s lane table: its fill (`powTableD`, `700` a power), a read of it
(`indexR`, `465`), the memory's read (`rdR`, `666`, and `wordR`, `896`), the fetch (`fetchR`,
`702`), the logarithm (`dlR`, `439` and the fallback's price `Dl`). A lane key is below
`laneKeyMax` (`tagKey_lane_lt`), so the dictionary is read and written at its price
(`dict_laneKeyMax`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Ram

@[expose] public section

/-- `laneCode a`: the lane as is (`Rule.kLane`, `Rule.wToNat`), the body. -/
def laneCode.priceModel : ℕ := Price.body

end

end LeanVM.Guest.Located

namespace LeanVM.Ram

open LeanVM.Parameters LeanVM.Guest.Located
open LeanVM.Machine (Op limbs)

@[expose] public section

/-- `tagKey t k = k <<< 8 ||| t`: the shift, the `or`. -/
def tagKey.priceModel (t k : ℕ) : ℕ :=
  Price.op .shiftLeft k 8 + Price.op .bitwiseOr (k <<< 8) t + Price.body

/-- At a key below `2^(64m)` (shifted), `4m + 61`. -/
theorem tagKey.priceModel_le {t k m : ℕ} (ht : t < 256) (hm : 1 ≤ m)
    (hk : k * 256 < 2 ^ (64 * m)) : tagKey.priceModel t k ≤ 4 * m + 61 := by
  have hs : k <<< 8 = k * 256 := Nat.shiftLeft_eq k 8
  have h1 : 256 ≤ 2 ^ (64 * m) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by omega) (show 8 ≤ 64 * m by omega))
  have l1 := Glue.limbs_le hm (show k <<< 8 < 2 ^ (64 * m) by omega)
  have l2 := Glue.limbs_le hm (show k < 2 ^ (64 * m) by omega)
  have l3 := Glue.limbs_le hm (show (8 : ℕ) < 2 ^ (64 * m) by omega)
  have h2 := Glue.op_le_limbs (o := .bitwiseOr) hm (show k <<< 8 < 2 ^ (64 * m) by omega)
    (show t < 2 ^ (64 * m) by omega) (by simp) (by simp)
  simp only [tagKey.priceModel, Price.op, Price.opBody, Op.price, Op.eval] at h2 ⊢
  simp only [Glue.values] at h2 ⊢
  omega

/-- At a lane: `85`. -/
theorem tagKey_lane_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    tagKey.priceModel t k ≤ 2 * Glue.wide + Price.body := by
  have := tagKey.priceModel_le (m := 2) ht (by omega) (show k * 256 < 2 ^ (64 * 2) by omega)
  simp only [Glue.values]; omega

/-- Above every lane key. -/
def laneKeyMax : ℕ := 2 ^ 72

theorem tagKey_lane_lt {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) : tagKey t k < laneKeyMax := by
  rw [tagKey_eq ht]; unfold laneKeyMax; omega

/-- The dictionary's read and write at a key below `2^127`: `25`, `31`. -/
theorem dict_le {k : ℕ} (hk : k < 2 ^ 127) : Price.dictGet k ≤ 25 ∧ Price.dictSet k ≤ 31 := by
  have := Price.limbs_le_two (x := k + 1) (by omega)
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, Glue.values, A]
  omega

/-- **A lane key read or written: at most `25`, `31`.** -/
theorem dict_lane_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    Price.dictGet (tagKey t k) ≤ 25 ∧ Price.dictSet (tagKey t k) ≤ 31 :=
  dict_le ((tagKey_lane_lt ht hk).trans (by unfold laneKeyMax; omega))

theorem limbs_laneKeyMax : limbs (laneKeyMax + 1) = 2 := by
  have h2 := Price.limbs_le_two (x := laneKeyMax + 1) (by unfold laneKeyMax; omega)
  have h1 : ¬ limbs (laneKeyMax + 1) ≤ 1 := fun h ↦ by
    have := (LeanVM.Cost.limbs_le_iff (le_refl 1)).1 h
    unfold laneKeyMax at this; omega
  omega

theorem dict_laneKeyMax : Price.dictGet laneKeyMax = 25 ∧ Price.dictSet laneKeyMax = 31 := by
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, limbs_laneKeyMax, Glue.values, A]
  decide

/-- At a lane key, the read and the write cost at most at `laneKeyMax`. -/
theorem dict_lane_le_max {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    Price.dictGet (tagKey t k) ≤ Price.dictGet laneKeyMax ∧
      Price.dictSet (tagKey t k) ≤ Price.dictSet laneKeyMax := by
  have := dict_lane_le ht hk
  rw [dict_laneKeyMax.1, dict_laneKeyMax.2]
  exact this

/-- A key of table `t`, at a lane: the lane (a call of `laneCode`, or as is), `tagKey`. -/
def laneKeyP : ℕ := Price.call 1 + laneCode.priceModel + Price.call 2 + 2 * Glue.wide + Price.body

/-- **`powTableD t d n i x`**: per power the test of `n` and its predecessor, the key of `x`'s
lane, the write, `i + 1` twice, `x · g`, the recursive call. -/
def powTableD.priceModel : ℕ → ℕ
  | 0 => Glue.caseNat 0 0 + Price.body
  | n + 1 => powTableD.priceModel n + Glue.caseNat 0 (laneKeyP + Price.dictSet laneKeyMax +
      2 * Glue.wide + Glue.kMul + Price.call 5) + Price.body

/-- **The fill: `700` a power.** -/
theorem powTableD.priceModel_eq : ∀ n, powTableD.priceModel n = 700 * n + 126
  | 0 => by simp only [powTableD.priceModel, Glue.values]
  | n + 1 => by
    rw [powTableD.priceModel, powTableD.priceModel_eq n]
    simp only [laneKeyP, laneCode.priceModel, dict_laneKeyMax, Glue.values]
    omega

end

end LeanVM.Ram

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Located

@[expose] public section

/-- **`indexR d n a`**: the lane key, the read, then on `c + 1` the bound `2^n` (`1 <<< n`,
`n < 64`), the comparison, `some`. -/
def indexR.priceModel : ℕ :=
  laneKeyP + Price.dictGet laneKeyMax + Price.letIn +
    Glue.caseNat 0 (2 * Glue.wide + Price.case + Price.ctor 1) + Price.body

/-- **`rdR d L a`**: `indexR`, then on `some i` the memory's word (`L` an array,
`Rule.finFunApp`), `some`. -/
def rdR.priceModel : ℕ :=
  Price.call 3 + indexR.priceModel + Price.letIn + Price.case + Price.fields 1 + Price.arrGet +
    Price.ctor 1 + Price.body

/-- **`wordR d L a`**: `rdR`, the default. -/
def wordR.priceModel : ℕ := Price.call 3 + rdR.priceModel + Glue.optGetD + Price.body

/-- **`fetchR d prog pc`**: `rdR`'s, the program's size and instructions two fields. -/
def fetchR.priceModel : ℕ := rdR.priceModel + 2 * Price.field

/-- **`dlR d dl₀ x`**: the lane key, the read, on `0` the fallback `dl₀ x` applied (its price
`Dl`), on `c + 1` `some c`. -/
def dlR.priceModel (Dl : ℕ) : ℕ :=
  laneKeyP + Price.dictGet laneKeyMax + Price.letIn +
    Glue.caseNat (Price.apply 1 + Dl) (Price.ctor 1) + Price.body

/-- **The lane table's prices.** -/
theorem lanes_values :
    laneKeyP = 188 ∧ indexR.priceModel = 465 ∧ rdR.priceModel = 666 ∧ wordR.priceModel = 896 ∧
      fetchR.priceModel = 702 ∧ ∀ Dl, dlR.priceModel Dl = 439 + Dl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun Dl ↦ ?_⟩ <;>
    simp only [laneKeyP, indexR.priceModel, rdR.priceModel, wordR.priceModel, fetchR.priceModel,
      dlR.priceModel, laneCode.priceModel, dict_laneKeyMax, Glue.values]
  omega

end

end LeanVM.Guest.DecodeR
