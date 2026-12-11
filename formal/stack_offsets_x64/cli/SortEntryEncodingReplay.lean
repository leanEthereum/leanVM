module

import StackOffsetsX64.SortEntry
import Kraken.X64.PrintATT

/-!
# The encoding replay of the sort entry rows

`lake exe sort-entry-encoding` (run by `replay/replay-sort-entry.sh`) prints every directive of `sortEntryText`
with Kraken's AT&T printer, with two exceptions: a data row is written as GNU as `.byte` with its bytes, and the
call is written relative to the label right after it (`call .Lafter_N+(d)`). GNU as assembles the directives
after `.org 0x6e0` with `--fatal-warnings`. The replay rejects any relocation, checks each directive's start and
size and the address of the label `so_400753`, and checks that the bytes end at `0x805`. `objdump` must decode
each of the two prefixes into one instruction per row. The SHA-256 of the 100 reassembled bytes at
`[0x4006e0, 0x400744)` and of the 53 at `[0x4007d0, 0x400805)` must be the pinned digests of the linked prefixes
of `driftsort_main` and `drift::sort`, which `replay/check-image.py` checks in both linked images. The zero bytes
of the text between the prefixes are not compared with the image.

Three controls each change one row: the call's displacement plus one, `jb` in place of `jae` at `0x400725`, and
the displacement `0x48` in place of `0x4c` in the store of R8D at `0x4007e6`. Each control must fail the
comparison and change only its own row's bytes, and the call control must leave the opcode byte unchanged. The
replay does not check the binutils version: a different assembler can make the comparison fail, not pass with
different bytes.
-/

namespace StackOffsetsX64.SortEntry

private def rowStart (index : Nat) : String := s!".Lrow_{index}"
private def rowEnd (index : Nat) : String := s!".Lafter_{index}"
private def sectionOffset (pc : Int64) : Nat := pc.toBitVec.toNat - 0x400000

private def textStart : Nat := 0x6e0
private def textStop : Nat := 0x805

/-- The two linked prefixes: start offset, length and SHA-256. -/
private def prefixes : List (String × Nat × Nat × String) :=
  [ ("driftsort_main", 0x6e0, 100, "5b06bdd6d443aeda0bf88336b88bb1cbf319589d81de8ab3210ff66d1e946cfa")
  , ("drift::sort", 0x7d0, 53, "1ec6375c8805ffb84a81baa579606736381096bd52002ca3a057471cebb94c48") ]

private def inPrefix (offset : Nat) : Bool :=
  prefixes.any fun (_, start, length, _) => start ≤ offset && offset < start + length

private def renderRow (instruction : Kraken.Sized Directive) (index : Nat) : String :=
  match instruction.directive with
  | .byteArray bytes => ".byte " ++ ", ".intercalate (bytes.toList.map toString)
  | directive =>
    let printed := Kraken.X64.ATT.directive directive
    if printed.startsWith "call " then s!"call {rowEnd index}+({(printed.drop 5).toString})"
    else printed

private def renderAssembly (rows : List (Int64 × Kraken.Sized Directive)) : String :=
  let lines := rows.zipIdx.flatMap fun ((_, instruction), index) =>
    [s!"{rowStart index}:", renderRow instruction index, s!"{rowEnd index}:"]
  "\n".intercalate ([".text", s!".org {textStart}"] ++ lines) ++ "\n"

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

private def isInstruction (instruction : Kraken.Sized Directive) : Bool :=
  match instruction.directive with
  | .instr _ => true
  | _ => false

/-- Assembles the rows and returns the bytes from `0x6e0` to `0x805`, after checking each row's start and size,
the label's address, the end of the bytes and the instruction starts in the two prefixes. -/
private def assembleRows (directory : System.FilePath) (rows : List (Int64 × Kraken.Sized Directive)) :
    IO (List UInt8) := do
  IO.FS.writeFile (directory / "sort-entry.s") (renderAssembly rows)
  let _ ← runTool directory "as" #["--64", "--keep-locals", "--fatal-warnings", "-o", "sort-entry.o",
    "sort-entry.s"]
  let relocations ← runTool directory "readelf" #["-rW", "sort-entry.o"]
  unless relocations.trimAscii.toString == "There are no relocations in this file." do
    throw (IO.userError s!"Unexpected assembly relocations\n{relocations}")
  let _ ← runTool directory "objcopy" #["-O", "binary", "-j", ".text", "sort-entry.o", "sort-entry.bin"]
  let bytes := (← IO.FS.readBinFile (directory / "sort-entry.bin")).toList
  let symbols ← runTool directory "nm" #["--format=posix", "--radix=d", "sort-entry.o"]
  for ((pc, instruction), index) in rows.zipIdx do
    let start ← symbolOffset symbols (rowStart index)
    let stop ← symbolOffset symbols (rowEnd index)
    unless start == sectionOffset pc && stop == start + instruction.size do
      throw (IO.userError s!"Assembly row {index} has a different start or size")
  for (name, addr) in sortEntryLabels do
    unless (← symbolOffset symbols name) == sectionOffset addr do
      throw (IO.userError s!"Assembly label {name} has a different address")
  unless bytes.length == textStop do
    throw (IO.userError "Assembly bytes do not end at the end of drift::sort's prefix")
  let listing ← runTool directory "objdump" #["-d", "--no-show-raw-insn",
    s!"--start-address={textStart}", "sort-entry.o"]
  let starts := (← disassembledStarts listing).filter inPrefix
  let expected := (rows.filter (isInstruction ·.2)).map (sectionOffset ·.1)
  unless starts == expected do
    throw (IO.userError "Disassembled instruction starts differ from the directive rows")
  return bytes.drop textStart

/-- Both prefixes of the reassembled bytes have their pinned digests. -/
private def matchesDigests (directory : System.FilePath) (bytes : List UInt8) : IO Bool := do
  let mut all := bytes.length == textStop - textStart
  for (name, start, length, digest) in prefixes do
    let file := s!"{name.replace ":" "_"}.text"
    IO.FS.writeBinFile (directory / file) ⟨((bytes.drop (start - textStart)).take length).toArray⟩
    let output ← runTool directory "sha256sum" #[file]
    all := all && output == s!"{digest}  {file}\n"
  return all

private def changedOnlyRow (changed assembled : List UInt8) (pc : Int64) (size : Nat) : Bool :=
  let start := sectionOffset pc - textStart
  changed != assembled && changed.take start == assembled.take start &&
    changed.drop (start + size) == assembled.drop (start + size)

private def replaceRow (rows : List (Int64 × Kraken.Sized Directive)) (pc : Int64)
    (instruction : Kraken.Sized Directive) : IO (List (Int64 × Kraken.Sized Directive)) := do
  let some index := rows.findIdx? (fun row => row.1 == pc && isInstruction row.2)
    | throw (IO.userError s!"Missing row at {pc}")
  return rows.set index (pc, instruction)

private def checkControl (directory : System.FilePath) (rows : List (Int64 × Kraken.Sized Directive))
    (assembled : List UInt8) (pc : Int64) (instruction : Kraken.Sized Directive) (description : String) :
    IO (List UInt8) := do
  let changed ← assembleRows directory (← replaceRow rows pc instruction)
  unless changedOnlyRow changed assembled pc instruction.size do
    throw (IO.userError s!"The {description} must change only its own row")
  if ← matchesDigests directory changed then
    throw (IO.userError s!"The {description} must not match the pinned digests")
  IO.println s!"The {description} is rejected and changes only its own row."
  return changed

private def replaySortEntryEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  let rows := sortEntryText.withAddresses.map fun row => (row.addr, row.toSized)
  let assembled ← assembleRows directory rows
  unless ← matchesDigests directory assembled do
    throw (IO.userError "Reassembled sort entry prefixes differ from the pinned digests")
  let count := (rows.filter (isInstruction ·.2)).length
  IO.println s!"All {count} printed rows match the pinned prefixes of driftsort_main and drift::sort."

  let callChanged ← checkControl directory rows assembled 0x40073f
    ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x8d)))), 5⟩ "changed call rel32"
  let callStart := sectionOffset 0x40073f - textStart
  unless callChanged.take (callStart + 1) == assembled.take (callStart + 1) do
    throw (IO.userError "The changed call displacement must leave the opcode unchanged")
  let _ ← checkControl directory rows assembled 0x400725 ⟨⸨dir| jb so_400753⸩, 2⟩ "jb in place of jae"
  let _ ← checkControl directory rows assembled 0x4007e6 ⟨⸨dir| mov %r8d,0x48(%rsp)⸩, 5⟩
    "changed R8D store displacement"

end StackOffsetsX64.SortEntry

/-- Runs the sort entry's encoding comparison and its three controls, and fails on the first mismatch. -/
public def main : IO Unit := StackOffsetsX64.SortEntry.replaySortEntryEncoding
