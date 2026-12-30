module

public import NativeVm.Model.Transcript

/-!
# An opening's rows
-/

@[expose] public section

namespace NativeVm.Math

open NativeVm.Model

/-- A leaf of an opening is its `width` words. -/
theorem size_leafAt (r : RowsW) (k : Nat) : (r.leafAt k).size = r.width := by
  simp [RowsW.leafAt]

/-- A queried position's leaf is the leaf of its index among the distinct positions. -/
theorem leaf_some {r : RowsW} {position : UInt64} {row : Array UInt64}
    (h : r.leaf position = some row) : row.size = r.width := by
  unfold RowsW.leaf at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact size_leafAt r k

end NativeVm.Math
