module

public import NativeVm.Model.Transcript
public import NativeVm.Equiv.Bytes

/-!
# `RowsW.leaf` word by word

The model's leaf words (`leafWord_row`: a word of the leaf is the proof's bytes' word at
`start + 8 i`, `start` the leaf's first byte) and the search for the position
(`findIdx_some`, `findIdx_none`).
-/

namespace NativeRustcVm.Transcript.RowsLeaf

open NativeVm NativeVm.Model

public section

/-- The `k`-th leaf ends `k` leaves before the bytes' end. -/
theorem rowEnd_le {r : RowsW} {k : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.width * r.positions.size) :
    (k + 1) * (8 * r.width) ≤ r.bytes.length := by
  rw [hlen, Nat.mul_comm (8 * r.width)]
  exact Nat.mul_le_mul_right _ hk

/-- **A word of the leaf**: the proof's bytes' word at the leaf's start plus `8 i`. -/
theorem leafWord_row {r : RowsW} {k i : Nat} (hk : k < r.positions.size)
    (hlen : r.bytes.length = 8 * r.width * r.positions.size) (h : i < r.width) :
    r.leafWord k i = wordAt r.bytes (r.bytes.length - (k + 1) * (8 * r.width) + 8 * i) := by
  have hkk := rowEnd_le hk hlen
  rw [Nat.add_mul] at hkk
  simp only [RowsW.leafWord, RowsW.leafBytes, wordAt]
  apply NativeVm.Equiv.littleEndianLane_congr
  intro t ht
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take]
  have hlt : r.bytes.length - k * (8 * r.width) - 8 * r.width + (8 * i + t) <
      r.bytes.length - k * (8 * r.width) := by omega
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

theorem leafAt_size (r : RowsW) (k : Nat) : (r.leafAt k).size = r.width := by
  simp [RowsW.leafAt]

end

end NativeRustcVm.Transcript.RowsLeaf
