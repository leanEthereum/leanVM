module

public import Aggregation.Cost.Decoder.GuestTables

/-!
# Bound: the guest's tables, their largest entries, by evaluation

The largest entry pc (below `2^19`), argument count (`56`, `main_loop2`'s) and return count (`10`)
of the guest's tables (`Cost/Decoder/GuestTables.lean`, literals of the decoder program), and how
often an entry pc repeats (never: they increase, a linear check). The entry table's bounds
(`Bounds/Decoder/EntryTable.lean`) read these; the frame cells' bound is
`Decoder.guestLocsList_lt` (`DecoderSize/Locs.lean`).
-/

namespace LeanVM.Cost.Bounds

open LeanVM.Cost.Decoder LeanVM.Guest

public section

/-- Every entry pc is below `2^19`. -/
theorem guestEntriesList_lt : guestEntriesList.all (· < 2 ^ 19) = true := by decide +kernel

/-- Every argument count is at most `56`. -/
theorem guestArgCountsList_le : guestArgCountsList.all (· ≤ 56) = true := by decide +kernel

/-- Every return count is at most `10`. -/
theorem guestRetCountsList_le : guestRetCountsList.all (· ≤ 10) = true := by decide +kernel

/-- The entry pcs increase, a linear check (the quadratic count of each peaked over `12 GB`). -/
theorem guestEntriesList_chain : guestEntriesList.IsChain (· < ·) := by decide +kernel

/-- An entry pc is the entry of at most two functions (of one: they increase). -/
theorem guestEntriesList_count : guestEntriesList.all (fun e ↦ guestEntriesList.count e ≤ 2) =
    true := by
  have hp : guestEntriesList.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp guestEntriesList_chain
  have hn : guestEntriesList.Nodup := hp.imp Nat.ne_of_lt
  rw [List.all_eq_true]
  intro e _
  have := List.nodup_iff_count_le_one.mp hn e
  exact decide_eq_true (by omega)

end

end LeanVM.Cost.Bounds
