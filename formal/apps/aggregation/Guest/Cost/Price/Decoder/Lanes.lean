module

public import Cost.Price.Kit
public import Guest.Cost.Lang
public import Cost.Tables.Keys
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The fast decoder's prices: the dictionary's keys

A table's key (`tagKey t k = k <<< 8 ||| t`): `4m + 61` below `2^(64m)`, `85` at a lane
(`tagKey_lane_le`); a lane key's read and write `25` and `31` (`dict_lane_le`). The compiled reads
of the lane table are bounded in `LinkLanes.lean`.
-/

namespace LeanVM.Guest.Located

open LeanVM.Ram Cost.Ram

@[expose] public section

/-- `laneCode a`: the lane as is (`Rule.kLane`, `Rule.wToNat`), the body. -/
def laneCode.priceModel : ℕ := Price.body

end

end LeanVM.Guest.Located

namespace LeanVM.Ram

open Cost.Ram

open LeanVM.Parameters LeanVM.Guest.Located
open Cost.Machine
open Cost.Machine (Op limbs)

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
  have l1 := Price.limbs_le hm (show k <<< 8 < 2 ^ (64 * m) by omega)
  have l2 := Price.limbs_le hm (show k < 2 ^ (64 * m) by omega)
  have l3 := Price.limbs_le hm (show (8 : ℕ) < 2 ^ (64 * m) by omega)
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

end

end LeanVM.Ram
