module

import StackOffsetsX64.DivSteps
import Kraken.X64.PrintATT

/-!
# The encoding replay of the linked divide rows

`lake exe div-encoding` (run by `replay/replay-div.sh`) prints the three rows of `divRows` with Kraken's AT&T
printer, one after another, and GNU as assembles them with `--fatal-warnings`. The replay rejects any
relocation, takes each row's bytes between the labels around it, and compares them with the linked bytes at the
row's address: `48 f7 f6` at `0x400535` and `0x400802`, `f7 f6` at `0x40053e`. Each row's size must be the
row's `Sized` size, and `objdump` must decode the reassembled bytes into one instruction per row.
`replay/check-image.py` checks the same linked bytes, by their SHA-256, in the GNU ld and LLD images.

Three controls each change one row and fail the comparison for one reason. Two change the bytes and keep the
size check passing: `div %ecx` in place of `div %esi` at `0x40053e`, and the 32-bit `div %esi`, of size two,
in place of `div %rsi` at `0x400802`. Each must change only its own row's bytes. The third gives the row
`div %esi` at `0x40053e` the size three: the bytes stay the linked ones, and only the size check fails. The
replay does not check the binutils version: a different assembler can make the comparison fail, not pass with
different bytes.
-/

namespace StackOffsetsX64.DivSteps

/-- The linked bytes at each row's address, the same in the GNU ld and LLD images. -/
private def linkedBytes : List (Int64 × List UInt8) :=
  [(0x400535, [0x48, 0xf7, 0xf6]), (0x40053e, [0xf7, 0xf6]), (0x400802, [0x48, 0xf7, 0xf6])]

private def rowStart (index : Nat) : String := s!".Lrow_{index}"
private def rowEnd (index : Nat) : String := s!".Lafter_{index}"

private def renderAssembly (rows : List (Int64 × Kraken.Sized Directive)) : String :=
  let lines := rows.zipIdx.flatMap fun ((_, instruction), index) =>
    [s!"{rowStart index}:", Kraken.X64.ATT.directive instruction.directive, s!"{rowEnd index}:"]
  "\n".intercalate (".text" :: lines) ++ "\n"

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

private def instructionCount (listing : String) : Nat :=
  (listing.splitOn "\n").filter (fun line => line.startsWith " " && (line.splitOn ":\t").length ≥ 2) |>.length

/-- Assembles the rows and returns each row's bytes, between the labels around it, and the number of
instructions that `objdump` decodes in the whole. -/
private def assembleRows (directory : System.FilePath) (rows : List (Int64 × Kraken.Sized Directive)) :
    IO (List (List UInt8) × Nat) := do
  IO.FS.writeFile (directory / "div.s") (renderAssembly rows)
  let _ ← runTool directory "as" #["--64", "--keep-locals", "--fatal-warnings", "-o", "div.o", "div.s"]
  let relocations ← runTool directory "readelf" #["-rW", "div.o"]
  unless relocations.trimAscii.toString == "There are no relocations in this file." do
    throw (IO.userError s!"Unexpected assembly relocations\n{relocations}")
  let _ ← runTool directory "objcopy" #["-O", "binary", "-j", ".text", "div.o", "div.bin"]
  let bytes := (← IO.FS.readBinFile (directory / "div.bin")).toList
  let symbols ← runTool directory "nm" #["--format=posix", "--radix=d", "div.o"]
  let mut rowBytes := []
  for index in List.range rows.length do
    let start ← symbolOffset symbols (rowStart index)
    let stop ← symbolOffset symbols (rowEnd index)
    rowBytes := rowBytes ++ [(bytes.drop start).take (stop - start)]
  let listing ← runTool directory "objdump" #["-d", "--no-show-raw-insn", "div.o"]
  return (rowBytes, instructionCount listing)

/-- Each row has its `Sized` size and the linked bytes at its address. -/
private def matchesLinked (rows : List (Int64 × Kraken.Sized Directive)) (rowBytes : List (List UInt8)) :
    Bool :=
  rows.length == linkedBytes.length && rowBytes.length == rows.length &&
    ((rows.zip rowBytes).zip linkedBytes).all fun (((pc, instruction), bytes), (linkedPc, linked)) =>
      pc == linkedPc && bytes.length == instruction.size && bytes == linked

private def changedOnlyRow (changed assembled : List (List UInt8)) (index : Nat) : Bool :=
  changed[index]? != assembled[index]? && changed.eraseIdx index == assembled.eraseIdx index

private def replaceRow (rows : List (Int64 × Kraken.Sized Directive)) (pc : Int64)
    (instruction : Kraken.Sized Directive) : IO (List (Int64 × Kraken.Sized Directive) × Nat) := do
  let some index := rows.findIdx? (·.1 == pc) | throw (IO.userError s!"Missing row at {pc}")
  return (rows.set index (pc, instruction), index)

/-- Replaces one row, and checks that the comparison rejects it and that the bytes change in that row only
(`sameBytes = false`) or not at all (`sameBytes = true`). -/
private def checkControl (directory : System.FilePath) (assembled : List (List UInt8)) (pc : Int64)
    (instruction : Kraken.Sized Directive) (sameBytes : Bool) (description : String) : IO Unit := do
  let (rows, index) ← replaceRow divRows pc instruction
  let (changed, _) ← assembleRows directory rows
  if sameBytes then
    unless changed == assembled do
      throw (IO.userError s!"The {description} must leave the bytes unchanged")
  else unless changedOnlyRow changed assembled index do
    throw (IO.userError s!"The {description} must change only its own row")
  if matchesLinked rows changed then
    throw (IO.userError s!"The {description} must not match the linked bytes")
  IO.println s!"The {description} is rejected."

private def replayDivEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  let (assembled, count) ← assembleRows directory divRows
  unless count == divRows.length do
    throw (IO.userError "Disassembled instructions differ from the divide rows")
  unless matchesLinked divRows assembled do
    throw (IO.userError "Reassembled divide rows differ from the linked bytes")
  IO.println s!"All {divRows.length} printed divide rows match the linked bytes at their addresses."
  checkControl directory assembled 0x40053e ⟨⸨dir| divl %ecx⸩, 2⟩ false
    "divisor ECX in place of ESI, which changes only its row's bytes,"
  checkControl directory assembled 0x400802 ⟨⸨dir| divl %esi⸩, 2⟩ false
    "32-bit divide in place of the 64-bit one, which changes only its row's bytes,"
  checkControl directory assembled 0x40053e ⟨⸨dir| divl %esi⸩, 3⟩ true
    "size three for `div %esi`, with the linked bytes,"

end StackOffsetsX64.DivSteps

/-- Runs the divide rows' encoding comparison and its three controls, and fails on the first mismatch. -/
public def main : IO Unit := StackOffsetsX64.DivSteps.replayDivEncoding
