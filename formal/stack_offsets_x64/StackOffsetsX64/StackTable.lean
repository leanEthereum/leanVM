module

/-!
# The stack table's test values

The stock stub's budget guard reads a stack table with one entry per input length: the bytes of stack that
`stack_offsets` may use for that length. The entries here are test values for the admission path, not stack
bounds derived from the code. `lake exe stack-table` (`cli/StackTable.lean`) writes them as 98
little-endian 64-bit words, which the replay links into the image at `0x4049f8`.
-/

@[expose] public section

/-- The number of entries in the stack table: one per length from 0 to 97. -/
def stackTableLength : Nat := 98

/-- The table's entry for length `n`: `4096 + 128 * n` bytes. These are test values for the admission path,
not stack bounds derived from the code. With the guard's `0x4000`-byte budget they admit the lengths up
to 96. -/
def stackRequired (n : Nat) : Nat := 4096 + 128 * n

/-- The eight little-endian bytes of `requirement`, its higher bits dropped. -/
def littleEndian64 (requirement : Nat) : Array UInt8 :=
  (List.range 8).toArray.map fun byte => (requirement >>> (8 * byte)).toUInt8
