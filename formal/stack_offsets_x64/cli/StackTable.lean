module

import StackOffsetsX64.TableStateBridge

/-!
# The stack table writer

`lake exe stack-table PATH` writes `stockTableBytes` (`TableStateBridge.lean`), the 784 bytes that the
admission theorems take as the table in the file (`StockHostAt`'s and `StockEntryImage`'s `tableFile`): for
each length `n` below `stackTableLength`, the entry `stackRequired n` as an eight-byte little-endian word.
`replay/replay.sh` assembles the output into the stub (`replay/start-stack-table.S` includes it with
`.incbin`), and `replay/check-image.py` compares the linked table with it. `replay/replay-stack-table.sh`, in
the gate, compares the SHA-256 of its output with the table's pinned digest, which `check-image.py` also checks
in the linked images. The entries are the test values of `StackTable.lean`, not proved stack bounds.
-/

open StackOffsetsX64.Admission in
/-- Writes `stockTableBytes` to the file named by the one argument. -/
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected an output filename")
  IO.FS.writeBinFile path ⟨stockTableBytes.toArray⟩
