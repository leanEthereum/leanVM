/-
  The input of `scripts/decoder-tables`, from the built guest alone: the line `entries: …`
  (`--entries`). `scripts/regen-guest.sh` runs it before `decoder-tables` writes
  `Guest/DecoderTables/GuestTables.lean`, which `decoder-tables-inputs.lean` imports.
-/
import LeanVM.Guest.CoreData
import LeanVM.Guest.Data.Functions

open LeanVM.Core LeanVM.Guest

#eval IO.println s!"entries: {(Data.headers.take nFns).map (·.entryPc)}"
