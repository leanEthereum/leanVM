module

public import LeanVM.Guest.Located.ReplayFast

/-!
# The replay's pc table, one entry at a time

The replayed frame map files each state under the key of every function entered at its pc
(`Located.pcTable`). `pcTableT` is that table as a fold of `addEntry`, function `j`'s entry filed
at its entry pc's code, the step the decoder's fill and its price follow (`pcTableT_eq`).
-/

namespace LeanVM.Guest.DecoderTables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Located
open LeanVM.Extraction.Fast

attribute [local instance] lexOrd

@[expose] public section

/-- Function `j`'s entry filed at its entry pc's code. -/
def addEntry (m : SortedMap ℕ (List ℕ)) (j : ℕ) : SortedMap ℕ (List ℕ) :=
  addAt m (laneCode (addressOfIndex (guestEntries.getD j 0))) j

/-- **The functions entered at each pc** (`pcTable`), from the table of entries. -/
def pcTableT : SortedMap ℕ (List ℕ) := (List.range nFns).foldl addEntry .empty

/-- **The table of entries is the guest's.** -/
theorem pcTableT_eq : pcTableT = pcTable := rfl

end

end LeanVM.Guest.DecoderTables
