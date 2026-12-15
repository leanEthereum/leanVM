module

public import NativeVm.Model.Transcript
public import NativeVm.Equiv.Bytes

/-!
# `RowsW.leaf` word by word

The model's leaf words (`leafWord_zero`; `leafWord_row`: a word of the row is the proof's bytes'
word at `start + 8 j`, `start` the row's first byte) and the search for the position
(`findIdx_some`, `findIdx_none`).
-/

namespace NativeRustcVm.Transcript.RowsLeaf

open NativeVm NativeVm.Model

public section

theorem leafWord_zero {r : RowsW} {k i : Nat} (h : i < r.zeros) : r.leafWord k i = 0 := by
  simp [RowsW.leafWord, h]

/-- The `k`-th row ends `k` rows before the bytes' end. -/
theorem rowEnd_le {r : RowsW} {k : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.row * r.positions.size) :
    (k + 1) * (8 * r.row) ≤ r.bytes.length := by
  rw [hlen, Nat.mul_comm (8 * r.row)]
  exact Nat.mul_le_mul_right _ hk

/-- **A word of the row**: the proof's bytes' word at the row's start plus `8 (i - zeros)`. -/
theorem leafWord_row {r : RowsW} {k i : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.row * r.positions.size) (h1 : r.zeros ≤ i)
    (h2 : i < r.zeros + r.row) :
    r.leafWord k i = wordAt r.bytes (r.bytes.length - (k + 1) * (8 * r.row) + 8 * (i - r.zeros)) := by
  have hkk := rowEnd_le hk hlen
  rw [Nat.add_mul] at hkk
  simp only [RowsW.leafWord, show ¬ i < r.zeros by omega, ↓reduceIte, RowsW.rowBytes, wordAt]
  apply NativeVm.Equiv.littleEndianLane_congr
  intro t ht
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take]
  have hlt : r.bytes.length - k * (8 * r.row) - 8 * r.row + (8 * (i - r.zeros) + t) <
      r.bytes.length - k * (8 * r.row) := by omega
  simp only [hlt, ↓reduceIte]
  congr 2
  rw [Nat.add_mul]
  omega

theorem findIdx_some {ps : Array UInt64} {x : UInt64} {j : Nat} (hj : j < ps.size)
    (hne : ∀ i (h : i < j), ps[i] ≠ x) (heq : ps[j] = x) : ps.findIdx? (· == x) = some j := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  exact ⟨hj, by simp [heq], fun i hi ↦ by simp [hne i hi]⟩

theorem findIdx_none {ps : Array UInt64} {x : UInt64} (hne : ∀ i (h : i < ps.size), ps[i] ≠ x) :
    ps.findIdx? (· == x) = none := by
  rw [Array.findIdx?_eq_none_iff]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp [hne i hi]

theorem leafAt_getElem {r : RowsW} {k j : Nat} (h : j < (r.leafAt k).size) :
    (r.leafAt k)[j] = r.leafWord k j := by
  simp [RowsW.leafAt]

theorem leafAt_size (r : RowsW) (k : Nat) : (r.leafAt k).size = r.zeros + r.row := by
  simp [RowsW.leafAt]

end

end NativeRustcVm.Transcript.RowsLeaf
