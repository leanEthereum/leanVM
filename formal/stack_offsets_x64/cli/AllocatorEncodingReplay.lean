module

import StackOffsetsX64.Allocator
import StackOffsetsX64.EncodingReplay

/-!
# The encoding replay of the allocator rows

`lake exe allocator-encoding` (run by `replay/replay-allocator-encoding.sh`) prints the rows of `__rust_alloc`,
`__rust_alloc_zeroed` and `memset` (`rustAllocCode`, `rustAllocZeroedCode`, `memsetCode`), each row after the labels
bound at its address, with Kraken's AT&T printer, with three exceptions. Kraken prints the GOT jump without the `*`
that GNU as requires for an indirect jump, so the replay writes `jmp *0x473b(%rip)`. A NOP row of at most 11 bytes
is rendered as GNU as `.nops n`; a longer one, which `.nops` would split, as the bytes of the single long NOP that
the linked image holds: one `0x66` prefix per byte beyond 9, then `2e 0f 1f 84 00 00 00 00 00`. GNU as assembles
each function on its own after `.org` at its offset from `0x400000`, with `--fatal-warnings`. The replay rejects
any relocation, checks each row's start and size, each label's address and the end of the bytes, and `objdump`
must decode the reassembled function into one instruction per row. The SHA-256 of each function's bytes must be
the pinned digest of the linked slice, which `replay/check-image.py` checks in the GNU ld and LLD images.

Four controls each change one row: the displacement of `__rust_alloc`'s load of `NEXT` plus one, the immediate of
its arena bound `0x78000001` plus one, the displacement of `__rust_alloc_zeroed`'s GOT jump plus one, and the
scale of `memset`'s qword store 2 instead of 1. Each control must fail its function's digest and change only its
own row's bytes. The replay does not check the binutils version: a different assembler can make the comparison
fail, not pass with different bytes.
-/

namespace StackOffsetsX64.Allocator

open EncodingReplay

/-- One linked function: its name, rows, labels, address range and the SHA-256 of its linked bytes. -/
private structure Slice where
  name : String
  rows : List (Int64 × Kraken.Sized Directive)
  labels : List (Label × Int64)
  start : Int64
  stop : Int64
  digest : String

private def slices : List Slice :=
  [ ⟨"__rust_alloc", rustAllocCode, rustAllocLabels, 0x400520, 0x400575,
      "dc309fbd3373068c31eb9a30a2bebeab4abfa86a03c261c77b4fb642aa9a0fe8"⟩
  , ⟨"__rust_alloc_zeroed", rustAllocZeroedCode, rustAllocZeroedLabels, 0x400590, 0x4005d8,
      "fffa51b996e64b84f50506b28cdf1249c5690f6509e5cbb4c6b501f32892f39e"⟩
  , ⟨"memset", memsetCode, memsetLabels, 0x400640, 0x40069e,
      "703be714605af6c304f59d9124ceaf62968ccffbc6432ecb0aed07ae2cb812b7"⟩ ]

private def hexByte (byte : Nat) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)
  s!"0x{digit (byte / 16)}{digit (byte % 16)}"

private def renderRow (instruction : Kraken.Sized Directive) : String :=
  let printed := Kraken.X64.ATT.directive instruction.directive
  match instruction.directive with
  | .instr (.regular _ _ (.nop length)) =>
    if length ≤ 11 then s!".nops {length}"
    else
      let bytes := List.replicate (length - 9) 0x66 ++ [0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
      ".byte " ++ ",".intercalate (bytes.map hexByte)
  | .instr (.regular _ _ (.jmp (.mem _))) => s!"jmp *{(printed.drop 4).toString}"
  | _ => printed

private def renderAssembly (slice : Slice) (rows : List (Int64 × Kraken.Sized Directive)) : String :=
  let lines := rows.zipIdx.flatMap fun ((pc, instruction), index) =>
    ((slice.labels.filter (·.2 == pc)).map fun (name, _) => s!"{name}:") ++
      [s!"{rowStart index}:", renderRow instruction, s!"{rowEnd index}:"]
  "\n".intercalate ([".text", s!".org {sectionOffset slice.start}"] ++ lines) ++ "\n"

/-- Assembles `rows` in place of the slice's rows, checks the row and label boundaries and the instruction
starts, and returns the bytes from the slice's start. -/
private def assembleRows (directory : System.FilePath) (slice : Slice)
    (rows : List (Int64 × Kraken.Sized Directive)) : IO (List UInt8) := do
  let bytes ← assemble directory "allocator" (renderAssembly slice rows)
  let symbols ← symbols directory "allocator"
  checkRows symbols rows s!"{slice.name}: "
  checkLabels symbols slice.labels s!"{slice.name}: "
  unless bytes.length == sectionOffset slice.stop do
    throw (IO.userError s!"{slice.name}: assembly bytes do not end at the end of the function")
  let start := sectionOffset slice.start
  let starts := (← decodedStarts directory "allocator" start).filter (start ≤ ·)
  unless starts == rows.map (sectionOffset ·.1) do
    throw (IO.userError s!"{slice.name}: disassembled instruction starts differ from the directive rows")
  return bytes.drop start

private def matchesSliceDigest (directory : System.FilePath) (slice : Slice) (bytes : List UInt8) : IO Bool := do
  return bytes.length == sectionOffset slice.stop - sectionOffset slice.start &&
    (← matchesDigest directory "allocator.text" bytes slice.digest)

/-- Replaces the row at `pc` of the slice named `name` with `instruction`, and checks that the bytes change in that
row only and that the digest rejects them. -/
private def checkControl (directory : System.FilePath) (name : String) (pc : Int64)
    (instruction : Kraken.Sized Directive) (description : String) : IO Unit := do
  let some slice := slices.find? (·.name == name) | throw (IO.userError s!"Missing function {name}")
  let some index := slice.rows.findIdx? (·.1 == pc) | throw (IO.userError s!"Missing row at {pc}")
  let some (_, original) := slice.rows[index]? | throw (IO.userError s!"Missing row at {pc}")
  let assembled ← assembleRows directory slice slice.rows
  let changed ← assembleRows directory slice (slice.rows.set index (pc, instruction))
  unless changedOnlyRow changed assembled (sectionOffset pc - sectionOffset slice.start) original.size do
    throw (IO.userError s!"The {description} must change only its own row")
  if ← matchesSliceDigest directory slice changed then
    throw (IO.userError s!"The {description} must not match the pinned digest")
  IO.println s!"The {description} is rejected and changes only its own row."

private def replayAllocatorEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  for slice in slices do
    let assembled ← assembleRows directory slice slice.rows
    unless ← matchesSliceDigest directory slice assembled do
      throw (IO.userError s!"Reassembled {slice.name} differs from the pinned digest")
    IO.println s!"All {slice.rows.length} printed rows of {slice.name} match the pinned {assembled.length}-byte \
      slice and boundaries."
  checkControl directory "__rust_alloc" 0x400520 ⟨⸨dir| mov 0x4ada(%rip),%rcx⸩, 7⟩
    "load of NEXT with its displacement plus one"
  checkControl directory "__rust_alloc" 0x400556 ⟨⸨dir| cmp $0x78000002,%rdi⸩, 7⟩
    "arena bound 0x78000002 in place of 0x78000001"
  checkControl directory "__rust_alloc_zeroed" 0x4005cf ⟨⸨dir| jmp 0x473c(%rip)⸩, 6⟩
    "GOT jump with its displacement plus one"
  checkControl directory "memset" 0x400690 ⟨⸨dir| mov %rcx,(%rax,%rsi,2)⸩, 4⟩
    "qword store with scale 2 in place of 1"

end StackOffsetsX64.Allocator

/-- Runs the allocator rows' encoding comparisons and their four controls, and fails on the first mismatch. -/
public def main : IO Unit := StackOffsetsX64.Allocator.replayAllocatorEncoding
