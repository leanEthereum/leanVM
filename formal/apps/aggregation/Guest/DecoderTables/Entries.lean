module

public import Guest.DecoderTables.GuestTablesCheck
public import Guest.Located.ReplayFast

/-!
# The replay's entry keys, from the guest's tables

The replayed frame map files each state under the key of every function entered at its pc
(`Located.pcTable`, `Located.entryKey`). Restated with the guest's tables (`GuestTables.lean`,
literals of the decoder program):

* `pcTableT`: the functions entered at each pc, from `guestEntries`;
* `entryKeyT`: a state's key under a function entered at its pc, the argument and return counts
  from `guestArgCounts` and `guestRetCounts`.

At the guest's tables (`GuestTablesCheck.lean`) they are the deployed ones (`pcTableT_eq`,
`entryKeyT_eq`).
-/

namespace LeanVM.Guest.DecoderTables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Located
  Common.Parameters
open LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- Function `j`'s entry filed at its entry pc's code. -/
def addEntry (m : SortedMap ℕ (List ℕ)) (j : ℕ) : SortedMap ℕ (List ℕ) :=
  addAt m (laneCode (addressOfIndex (guestEntries.getD j 0))) j

/-- **The functions entered at each pc** (`pcTable`), from the table of entries. -/
def pcTableT : SortedMap ℕ (List ℕ) := (List.range nFns).foldl addEntry .empty

/-- The key under which state `r`, at function `j`'s entry, files its frame (`entryKey`). -/
def entryKeyT (rd : Reader) (r : Registers K) (j : ℕ) : CallKey :=
  callKey j (wordsWith rd r.fp 2 (guestArgCounts.getD j 0))
    (wordsWith rd r.fp (2 + guestArgCounts.getD j 0) (guestRetCounts.getD j 0))

/-- **The table of entries is the guest's.** -/
theorem pcTableT_eq : pcTableT = pcTable := by
  unfold pcTableT pcTable
  refine List.foldl_ext _ _ _ fun m j hj ↦ ?_
  rw [addEntry, guestEntries_eq j (List.mem_range.mp hj)]

theorem entryKeyT_eq (rd : Reader) (r : Registers K) {j : ℕ} (hj : j < nFns) :
    entryKeyT rd r j = entryKey rd r j := by
  rw [entryKeyT, entryKey, guestArgCounts_eq j hj, guestRetCounts_eq j hj]

end

end LeanVM.Guest.DecoderTables
