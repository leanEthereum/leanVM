module

import Guest.Cost.Price.Decoder.LinkKit
public import Guest.Cost.Price.Decoder.Lanes
public import Guest.Cost.Decoder.CompiledTables
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# The decoder compiled: the lane table's reads

The compiled reads of the lane table (`Guest/DecodeR/Tables.lean`), on a dictionary whose lane
values are words (`LanesSmall`, from a lane table of at most `2^64 − 1` powers): a lane's key
`85` (`tagKey_c0_le`), the index `465` (`indexRC_le`), the memory's word `902` as an option
(`rdR_c0_le`) and `1074` with its default (`wordRC_le`), the fetch `909` (`fetchRC_le`), the
logarithm `306` and the fallback's price `Dl` (`dlRC_le`).
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located Common.Parameters

@[expose] public section

/-- **The lane table's values are words**: an index plus one, below `2^64`. -/
def LanesSmall (d : Dict) : Prop := ∀ x : K, d.get (tagKey tagLanes (laneCode x)) < 2 ^ 64

theorem lanesSmall_of_powsOK {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N)
    (hN : N ≤ 2 ^ 64 - 1) : LanesSmall d := fun x ↦ by
  rcases h : d.get (tagKey tagLanes (laneCode x)) with _ | c
  · omega
  · have := ((hd x c).mp h).1
    omega

theorem laneCode_lt64 (x : K) : laneCode x < 2 ^ 64 := UInt64.toNat_lt_size _

theorem tagKey_c0_eq (t k : ℕ) : Cost.Ram.Auto.Cost.Ram.tagKey.c0.price t k = tagKey.priceModel t k := by
  rw [Cost.Ram.Auto.Cost.Ram.tagKey.c0.price_eq]; rfl

/-- **A lane's key**: `85`. -/
theorem tagKey_c0_le {t : ℕ} (ht : t < 256) (x : K) :
    Cost.Ram.Auto.Cost.Ram.tagKey.c0.price t (laneCode x) ≤ 85 := by
  have := tagKey_lane_le ht (laneCode_lt64 x)
  rw [tagKey_c0_eq]
  simp only [Glue.values] at this
  omega

/-- **The index**: `465`. -/
theorem indexRC_le {d : Dict} (hd : LanesSmall d) {n : ℕ} (hn : n < 64) (a : K) :
    indexRC.price d n a ≤ 465 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) a
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 a)).1
  have hv := hd a
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  rw [indexRC.price_eq]
  generalize d.get (tagKey tagLanes (laneCode a)) = v at *
  generalize Cost.Ram.Auto.Cost.Ram.tagKey.c0.price tagLanes (laneCode a) = u at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k =>
    simp only []
    bound_ops
    dl_omega

/-- **The memory's word, as an option**: `902`. -/
theorem rdR_c0_le {d : Dict} (hd : LanesSmall d) {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ)
    (a : K) : LeanVM.Guest.DecodeR.rdR.c0.price d L a ≤ 902 := by
  have := indexRC_le hd hκ a
  rw [LeanVM.Guest.DecodeR.rdR.c0.price_eq, Option.map.c0.price_eq]
  generalize indexRC.price d κ a = u at *
  rcases indexR d κ a with _ | i
  · dl_omega
  · simp only [LeanVM.Guest.DecodeR.rdR.c0.lam0.price_eq]; dl_omega

/-- **The memory's word**: `1074`. -/
theorem wordRC_le {d : Dict} (hd : LanesSmall d) {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ)
    (a : K) : wordRC.price d L a ≤ 1074 := by
  have := rdR_c0_le hd hκ L a
  rw [wordRC.price_eq]
  generalize LeanVM.Guest.DecodeR.rdR.c0.price d L a = u at *
  rcases rdR d L a with _ | w <;> dl_omega

/-- **The fetch**: `909`. -/
theorem fetchRC_le {d : Dict} (hd : LanesSmall d) (prog : LeanIsaProgram)
    (hℓ : prog.logSize < 64) (pc : K) : fetchRC.price d prog pc ≤ 909 := by
  have := indexRC_le hd hℓ pc
  rw [fetchRC.price_eq, Option.map.c0.price_eq]
  generalize indexRC.price d prog.logSize pc = u at *
  rcases indexR d prog.logSize pc with _ | i
  · dl_omega
  · simp only [fetchRC.lam0.price_eq]; dl_omega

/-- **The logarithm**: `306` and the fallback's price. -/
theorem dlRC_le {d : Dict} (hd : LanesSmall d) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} {Dl : ℕ}
    (hdl : ∀ x, pdl₀ x ≤ Dl) (x : K) : dlRC.price d dl₀ pdl₀ x ≤ 306 + Dl := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) x
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 x)).1
  have hv := hd x
  have h3 := hdl x
  rw [dlRC.price_eq]
  generalize d.get (tagKey tagLanes (laneCode x)) = v at *
  generalize Cost.Ram.Auto.Cost.Ram.tagKey.c0.price tagLanes (laneCode x) = u at *
  generalize pdl₀ x = p at *
  cases v with
  | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
  | succ k => simp only []; bound_ops; dl_omega

/-- **The logarithm off the table**, a lane the table holds: `306`, no fallback. -/
theorem dlRC_le_hit {d : Dict} (hd : LanesSmall d) (dl₀ : K → Option ℕ) {pdl₀ : K → ℕ} {x : K}
    {k : ℕ} (hk : d.get (tagKey tagLanes (laneCode x)) = k + 1) :
    dlRC.price d dl₀ pdl₀ x ≤ 306 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) x
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 x)).1
  have hv := hd x
  rw [dlRC.price_eq, hk]
  rw [hk] at hv
  generalize Cost.Ram.Auto.Cost.Ram.tagKey.c0.price tagLanes (laneCode x) = u at *
  simp only []
  bound_ops
  dl_omega

end

end LeanVM.Ram.Price.Dec
