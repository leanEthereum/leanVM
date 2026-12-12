module

import StackOffsetsX64.StackTable

/-!
# The stack table writer

`lake exe stack-table PATH` writes the stack table that the stub reads: for each length `n` below
`stackTableLength`, the entry `stackRequired n` as an eight-byte little-endian word. `replay/replay.sh`
assembles the output into the stub (`replay/start-stack-table.S` includes it with `.incbin`), and
`replay/check-image.py` compares the linked table with it. `replay/replay-stack-table.sh`, in the gate,
compares the SHA-256 of its output with the table's pinned digest, which `check-image.py` also checks in the
linked images. The entries are the test values of `StackTable.lean`, not proved stack bounds.
-/

/-- Writes the `stackTableLength` entries `stackRequired n` to the file named by the one argument, as
little-endian 64-bit words. Fails if an entry does not fit in 64 bits. -/
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected an output filename")
  let mut bytes : ByteArray := ByteArray.empty
  for n in [:stackTableLength] do
    let requirement := stackRequired n
    if requirement >= 2^64 then
      throw (IO.userError s!"Unrepresentable stack requirement for length {n}")
    bytes := bytes ++ ⟨littleEndian64 requirement⟩
  IO.FS.writeBinFile path bytes
