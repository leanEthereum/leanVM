module

import StackOffsetsX64.Allocator
import Kraken.X64.PrintATT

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

private def rowStart (index : Nat) : String := s!".Lrow_{index}"
private def rowEnd (index : Nat) : String := s!".Lafter_{index}"
private def sectionOffset (pc : Int64) : Nat := pc.toBitVec.toNat - 0x400000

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

private def runTool (directory : System.FilePath) (cmd : String) (args : Array String) :
    IO String := do
  let result ← IO.Process.output { cmd, args, cwd := some directory, env := #[("LC_ALL", some "C")] }
  unless result.exitCode == 0 do
    throw (IO.userError s!"{cmd} exited {result.exitCode}\n{result.stderr}")
  return result.stdout

private def symbolOffset (symbols : String) (name : String) : IO Nat := do
  for line in symbols.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") with
    | symbol :: _ :: value :: _ =>
      if symbol == name then
        let some offset := value.toNat? | throw (IO.userError s!"Invalid offset for {name}")
        return offset
    | _ => pure ()
  throw (IO.userError s!"Missing assembly symbol {name}")

private def hexValue (text : String) : Option Nat :=
  text.foldl (fun value c => value.bind fun n =>
    if '0' ≤ c && c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

private def disassembledStarts (listing : String) : IO (List Nat) := do
  let mut starts := []
  for line in listing.splitOn "\n" do
    if line.startsWith " " then
      match line.splitOn ":\t" with
      | address :: _ :: _ =>
        let some offset := hexValue address.trimAscii.toString
          | throw (IO.userError s!"Unexpected disassembly line: {line}")
        starts := starts ++ [offset]
      | _ => pure ()
  return starts

/-- Assembles `rows` in place of the slice's rows, checks the row and label boundaries and the instruction
starts, and returns the bytes from the slice's start. -/
private def assembleRows (directory : System.FilePath) (slice : Slice)
    (rows : List (Int64 × Kraken.Sized Directive)) : IO (List UInt8) := do
  IO.FS.writeFile (directory / "allocator.s") (renderAssembly slice rows)
  let _ ← runTool directory "as" #["--64", "--keep-locals", "--fatal-warnings", "-o", "allocator.o",
    "allocator.s"]
  let relocations ← runTool directory "readelf" #["-rW", "allocator.o"]
  unless relocations.trimAscii.toString == "There are no relocations in this file." do
    throw (IO.userError s!"Unexpected assembly relocations\n{relocations}")
  let _ ← runTool directory "objcopy" #["-O", "binary", "-j", ".text", "allocator.o", "allocator.bin"]
  let bytes := (← IO.FS.readBinFile (directory / "allocator.bin")).toList
  let symbols ← runTool directory "nm" #["--format=posix", "--radix=d", "allocator.o"]
  for ((pc, instruction), index) in rows.zipIdx do
    let start ← symbolOffset symbols (rowStart index)
    let stop ← symbolOffset symbols (rowEnd index)
    unless start == sectionOffset pc && stop == start + instruction.size do
      throw (IO.userError s!"{slice.name}: assembly row {index} has a different start or size")
  for (name, addr) in slice.labels do
    unless (← symbolOffset symbols name) == sectionOffset addr do
      throw (IO.userError s!"{slice.name}: assembly label {name} has a different address")
  unless bytes.length == sectionOffset slice.stop do
    throw (IO.userError s!"{slice.name}: assembly bytes do not end at the end of the function")
  let listing ← runTool directory "objdump" #["-d", "--no-show-raw-insn",
    s!"--start-address={sectionOffset slice.start}", "allocator.o"]
  let starts := (← disassembledStarts listing).filter (sectionOffset slice.start ≤ ·)
  unless starts == rows.map (sectionOffset ·.1) do
    throw (IO.userError s!"{slice.name}: disassembled instruction starts differ from the directive rows")
  return bytes.drop (sectionOffset slice.start)

private def matchesDigest (directory : System.FilePath) (slice : Slice) (bytes : List UInt8) : IO Bool := do
  IO.FS.writeBinFile (directory / "allocator.text") ⟨bytes.toArray⟩
  let digest ← runTool directory "sha256sum" #["allocator.text"]
  return bytes.length == sectionOffset slice.stop - sectionOffset slice.start &&
    digest == s!"{slice.digest}  allocator.text\n"

private def changedOnlyRow (changed assembled : List UInt8) (start : Nat) (size : Nat) : Bool :=
  changed != assembled && changed.take start == assembled.take start &&
    changed.drop (start + size) == assembled.drop (start + size)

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
  if ← matchesDigest directory slice changed then
    throw (IO.userError s!"The {description} must not match the pinned digest")
  IO.println s!"The {description} is rejected and changes only its own row."

private def replayAllocatorEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  for slice in slices do
    let assembled ← assembleRows directory slice slice.rows
    unless ← matchesDigest directory slice assembled do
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
