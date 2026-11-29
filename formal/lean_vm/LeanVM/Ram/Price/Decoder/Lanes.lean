module

public import LeanVM.Ram.Price.Decoder.Basic

/-!
# The fast decoder's prices: the lane table and its reads

The models of `Guest/DecodeR/Tables.lean`'s lane table: its fill (`fillLanes`, `746` a power), a
read of it (`indexR`, `523`), the memory's read (`rdR`, `724`), the fetch (`fetchR`, `760`), the
logarithm (`dlR`, `497` and the fallback's price `Dl`). A lane key is below `laneKeyMax`
(`laneKey_lt`), so the dictionary is read and written at its price (`dictGet_laneKey_le`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Ram

@[expose] public section

/-- `laneCode a`: the lane as is (`Rule.kLane`, `Rule.wToNat`), the body. -/
def laneCode.priceModel : ℕ := Price.body

end

end LeanVM.Guest.Located

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Located
open LeanVM.Machine (limbs)

@[expose] public section

/-- `tagKey t k = 8·k + t`: the product, the sum. -/
def tagKey.priceModel (t k : ℕ) : ℕ :=
  Price.op .multiply 8 k + Price.op .add (8 * k) t + Price.body

/-- `tagKey 0` at a lane: both operations `wide`. -/
theorem tagKey_lane_le {k : ℕ} (hk : k < 2 ^ 64) :
    tagKey.priceModel 0 k ≤ 2 * Glue.wide + Price.body := by
  have h1 := Glue.op_mul_le_wide (a := 8) (by norm_num) hk
  have h2 := Glue.op_le_wide (o := .add) (a := 8 * k) (b := 0) (by omega) (by omega)
    (by decide) (by decide) (by decide)
  unfold tagKey.priceModel; omega

/-- Above every lane key. -/
def laneKeyMax : ℕ := 2 ^ 67

theorem laneKey_lt (x : K) : laneKey x < laneKeyMax := by
  have := x.lane.toNat_lt
  unfold laneKey tagKey laneCode laneKeyMax; omega

theorem limbs_laneKeyMax : limbs (laneKeyMax + 1) = 2 := by
  have h2 := Price.limbs_le_two (x := laneKeyMax + 1) (by unfold laneKeyMax; norm_num)
  have h1 : ¬ limbs (laneKeyMax + 1) ≤ 1 := fun h ↦ by
    have := (LeanVM.Cost.limbs_le_iff (le_refl 1)).1 h
    unfold laneKeyMax at this; norm_num at this
  omega

/-- A read or a write of the dictionary at a lane key costs at most at `laneKeyMax`. -/
theorem dictGet_laneKey_le (x : K) :
    Price.dictGet (laneKey x) ≤ Price.dictGet laneKeyMax ∧
      Price.dictSet (laneKey x) ≤ Price.dictSet laneKeyMax := by
  have : limbs (laneKey x + 1) ≤ limbs (laneKeyMax + 1) :=
    LeanVM.Cost.limbs_mono (by have := laneKey_lt x; omega)
  simp only [Price.dictGet, Price.dictSet, Price.dictCell]
  omega

theorem dict_laneKeyMax : Price.dictGet laneKeyMax = 25 ∧ Price.dictSet laneKeyMax = 31 := by
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, limbs_laneKeyMax, Glue.values, A]
  decide

/-- **`laneKey x`**: `laneCode`, then `tagKey 0` at a lane (`tagKey_lane_le`). -/
def laneKey.priceModel : ℕ :=
  Price.call 1 + laneCode.priceModel + Price.call 2 + (2 * Glue.wide + Price.body) + Price.body

/-- **`fillLanes n d x i`**: per power the test of `n` and its predecessor, `laneKey x`, the
store, `i + 1` twice, `g · x`, the recursive call. -/
def fillLanes.priceModel : ℕ → ℕ
  | 0 => Glue.caseNat 0 0 + Price.body
  | n + 1 => fillLanes.priceModel n + Glue.caseNat 0 (Price.call 1 + laneKey.priceModel +
      Price.dictSet laneKeyMax + 2 * Glue.wide + Glue.kMul + Price.call 4) + Price.body

/-- **`indexR d n a`**: `laneKey a`, the read, then on `c + 1` the bound `2^n` (`1 <<< n`), the
comparison, `some`. -/
def indexR.priceModel : ℕ :=
  Price.call 1 + laneKey.priceModel + Price.dictGet laneKeyMax + Price.letIn +
    Glue.caseNat 0 (2 * Glue.wide + Price.case + Price.ctor 1) + Price.body

/-- **`rdR d L a`**: `indexR`, then on `some i` the memory's word (`L` an array,
`Rule.finFunApp`), `some`. -/
def rdR.priceModel : ℕ :=
  Price.call 3 + indexR.priceModel + Price.letIn + Price.case + Price.fields 1 + Price.arrGet +
    Price.ctor 1 + Price.body

/-- **`fetchR d prog pc`**: `rdR`'s, the program's size and instructions two fields. -/
def fetchR.priceModel : ℕ := rdR.priceModel + 2 * Price.field

/-- **`dlR d dl₀ x`**: `laneKey x`, the read, on `0` the fallback `dl₀ x` applied (its price
`Dl`), on `c + 1` `some c`. -/
def dlR.priceModel (Dl : ℕ) : ℕ :=
  Price.call 1 + laneKey.priceModel + Price.dictGet laneKeyMax + Price.letIn +
    Glue.caseNat (Price.apply 1 + Dl) (Price.ctor 1) + Price.body

/-- **The lane table's prices.** -/
theorem lanes_values :
    laneKey.priceModel = 213 ∧ indexR.priceModel = 523 ∧ rdR.priceModel = 724 ∧
      fetchR.priceModel = 760 ∧ ∀ Dl, dlR.priceModel Dl = 497 + Dl := by
  have := dict_laneKeyMax
  refine ⟨?_, ?_, ?_, ?_, fun Dl ↦ ?_⟩ <;>
    simp only [laneKey.priceModel, indexR.priceModel, rdR.priceModel, fetchR.priceModel,
      dlR.priceModel, laneCode.priceModel, this, Glue.values]
  omega

/-- The reader `rdR d L` applied: a closure of `d`, `κ`, `L`. -/
def rdApp : ℕ := Price.apply 1 + Price.capture 3 + rdR.priceModel

/-- The logarithm `dlR d dl₀` applied: a closure of `d`, `dl₀`. -/
def dlApp (Dl : ℕ) : ℕ := Price.apply 1 + Price.capture 2 + dlR.priceModel Dl

theorem app_values : rdApp = 838 ∧ ∀ Dl, dlApp Dl = 594 + Dl := by
  refine ⟨?_, fun Dl ↦ ?_⟩ <;> simp only [rdApp, dlApp, lanes_values, Glue.values]
  omega

/-- **The fill: `746` a power.** -/
theorem fillLanes.priceModel_eq : ∀ n, fillLanes.priceModel n = 746 * n + 126
  | 0 => by simp only [fillLanes.priceModel, Glue.values]
  | n + 1 => by
    rw [fillLanes.priceModel, fillLanes.priceModel_eq n]
    simp only [lanes_values, dict_laneKeyMax, Glue.values]
    omega

end

end LeanVM.Guest.DecodeR
