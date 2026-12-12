module

import StackOffsetsX64.Body
import Kraken.X64.PrintATT

/-!
# The encoding replay of the `stack_offsets` body rows

`lake exe body-encoding` (run by `replay/replay-body.sh`) prints every row of `bodyText`, labels included,
with Kraken's AT&T printer, with two exceptions: the NOP rows are rendered as GNU as `.nops n`, and a call is
written relative to the label right after it (`call .Lafter_N+(d)`). GNU as assembles the rows after `.org
0x120` with `--fatal-warnings`. The replay rejects any relocation, checks each row's start and size and each
label's address, and checks that the bytes end at `0x2e4`. `objdump` must decode the reassembled body into one
instruction per row that is not a label. The SHA-256 of the 452 reassembled bytes must be the pinned digest of
the linked body slice at `[0x400120, 0x4002e4)`, which `replay/README.md` shows how to compute from both
linked images.

Three controls each change one row: the first call's displacement plus one, the BSR destination `%rbx`
instead of `%rcx`, and the base-less LEA's scale 4 instead of 8. Each control must fail the digest and
change only its own row's bytes, and the call control must leave the opcode byte unchanged. The replay does
not check the binutils version: a different assembler can make the comparison fail, not pass with different
bytes.
-/

namespace StackOffsetsX64.Body

private def rowStart (index : Nat) : String := s!".Lrow_{index}"
private def rowEnd (index : Nat) : String := s!".Lafter_{index}"
private def sectionOffset (pc : Int64) : Nat := pc.toBitVec.toNat - 0x400000

private def bodyStart : Nat := 0x120
private def bodyStop : Nat := 0x2e4
private def bodyDigest : String := "45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061"

private def renderRow (instruction : Kraken.Sized Directive) (index : Nat) : String :=
  let printed := Kraken.X64.ATT.directive instruction.directive
  match instruction.directive with
  | .instr (.regular _ _ (.nop length)) => s!".nops {length}"
  | _ =>
    if printed.startsWith "call " then s!"call {rowEnd index}+({(printed.drop 5).toString})"
    else printed

private def renderAssembly (rows : List (Int64 × Kraken.Sized Directive)) : String :=
  let lines := rows.zipIdx.flatMap fun ((_, instruction), index) =>
    [s!"{rowStart index}:", renderRow instruction index, s!"{rowEnd index}:"]
  "\n".intercalate ([".text", s!".org {bodyStart}"] ++ lines) ++ "\n"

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

private def assembleSource (directory : System.FilePath) (name source : String) :
    IO (List UInt8) := do
  IO.FS.writeFile (directory / s!"{name}.s") source
  let _ ← runTool directory "as" #["--64", "--keep-locals", "--fatal-warnings", "-o",
    s!"{name}.o", s!"{name}.s"]
  let relocations ← runTool directory "readelf" #["-rW", s!"{name}.o"]
  unless relocations.trimAscii.toString == "There are no relocations in this file." do
    throw (IO.userError s!"Unexpected assembly relocations\n{relocations}")
  let _ ← runTool directory "objcopy" #["-O", "binary", "-j", ".text", s!"{name}.o", s!"{name}.bin"]
  return (← IO.FS.readBinFile (directory / s!"{name}.bin")).toList

private def assembleRows (directory : System.FilePath) (rows : List (Int64 × Kraken.Sized Directive)) :
    IO (List UInt8) := do
  let bytes ← assembleSource directory "body" (renderAssembly rows)
  let symbols ← runTool directory "nm" #["--format=posix", "--radix=d", "body.o"]
  for ((pc, instruction), index) in rows.zipIdx do
    let start ← symbolOffset symbols (rowStart index)
    let stop ← symbolOffset symbols (rowEnd index)
    unless start == sectionOffset pc && stop == start + instruction.size do
      throw (IO.userError s!"Assembly row {index} has a different start or size")
  for (name, addr) in bodyLabels do
    unless (← symbolOffset symbols name) == sectionOffset addr do
      throw (IO.userError s!"Assembly label {name} has a different address")
  unless bytes.length == bodyStop do
    throw (IO.userError "Assembly bytes do not end at the end of the body")
  let listing ← runTool directory "objdump" #["-d", "--no-show-raw-insn",
    s!"--start-address={bodyStart}", "body.o"]
  let starts := (← disassembledStarts listing).filter (bodyStart ≤ ·)
  let expected := (rows.filter (·.2.size != 0)).map (sectionOffset ·.1)
  unless starts == expected do
    throw (IO.userError "Disassembled instruction starts differ from the directive rows")
  return (bytes.drop bodyStart)

private def matchesDigest (directory : System.FilePath) (bytes : List UInt8) : IO Bool := do
  IO.FS.writeBinFile (directory / "body.text") ⟨bytes.toArray⟩
  let digest ← runTool directory "sha256sum" #["body.text"]
  return bytes.length == bodyStop - bodyStart && digest == s!"{bodyDigest}  body.text\n"

private def changedOnlyRow (changed assembled : List UInt8) (pc : Int64) (size : Nat) : Bool :=
  let start := sectionOffset pc - bodyStart
  changed != assembled && changed.take start == assembled.take start &&
    changed.drop (start + size) == assembled.drop (start + size)

private def replaceRow (rows : List (Int64 × Kraken.Sized Directive)) (pc : Int64)
    (change : Kraken.Sized Directive → IO (Kraken.Sized Directive)) :
    IO (List (Int64 × Kraken.Sized Directive) × Nat) := do
  let some index := rows.findIdx? (fun row => row.1 == pc && row.2.size != 0)
    | throw (IO.userError s!"Missing row at {pc}")
  let some (_, instruction) := rows[index]? | throw (IO.userError s!"Missing row at {pc}")
  let changed ← change instruction
  return (rows.set index (pc, changed), instruction.size)

private def replayBodyEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  let rows := bodyText.withAddresses.map fun row => (row.addr, row.toSized)
  let assembled ← assembleRows directory rows
  unless ← matchesDigest directory assembled do
    throw (IO.userError "Reassembled stack_offsets body differs from the pinned digest")
  let count := (rows.filter (·.2.size != 0)).length
  IO.println s!"All {count} printed rows match the pinned 452-byte stack_offsets slice and boundaries."

  let (relRows, callSize) ← replaceRow rows 0x40014b fun instruction => do
    let .instr (.regular aw w (.call (.rel (.int64 rel)))) := instruction.directive
      | throw (IO.userError "Expected the first call row")
    return { instruction with directive := .instr (.regular aw w (.call (.rel (.int64 (rel + 1))))) }
  let relChanged ← assembleRows directory relRows
  let callStart := sectionOffset 0x40014b - bodyStart
  unless changedOnlyRow relChanged assembled 0x40014b callSize &&
      relChanged.take (callStart + 1) == assembled.take (callStart + 1) do
    throw (IO.userError "The changed call displacement must change only its rel32 field")
  if ← matchesDigest directory relChanged then
    throw (IO.userError "The changed call displacement must not match the pinned digest")
  IO.println "The changed call rel32 is rejected and changes only its own row."

  let (bsrRows, bsrSize) ← replaceRow rows 0x400269 fun instruction => do
    let .instr (.regular aw .W64 (.bsr _ source)) := instruction.directive
      | throw (IO.userError "Expected the BSR row")
    return { instruction with directive := .instr (.regular aw .W64 (.bsr (.low .rbx .W64) source)) }
  let bsrChanged ← assembleRows directory bsrRows
  unless changedOnlyRow bsrChanged assembled 0x400269 bsrSize do
    throw (IO.userError "The changed BSR destination must change only its row")
  if ← matchesDigest directory bsrChanged then
    throw (IO.userError "The changed BSR destination must not match the pinned digest")
  IO.println "The changed BSR destination is rejected and changes only its own row."

  let (leaRows, leaSize) ← replaceRow rows 0x40013b fun instruction => do
    let .instr (.regular aw w (.lea destination address)) := instruction.directive
      | throw (IO.userError "Expected the base-less LEA row")
    let some index := address.idx | throw (IO.userError "Expected an indexed LEA address")
    let address := { address with idx := some { index with scale := .W32 } }
    return { instruction with directive := .instr (.regular aw w (.lea destination address)) }
  let leaChanged ← assembleRows directory leaRows
  unless changedOnlyRow leaChanged assembled 0x40013b leaSize do
    throw (IO.userError "The changed LEA scale must change only its row")
  if ← matchesDigest directory leaChanged then
    throw (IO.userError "The changed LEA scale must not match the pinned digest")
  IO.println "The changed base-less LEA scale is rejected and changes only its own row."

end StackOffsetsX64.Body

/-- Runs the body's encoding comparison and its three controls, and fails on the first mismatch. -/
public def main : IO Unit := StackOffsetsX64.Body.replayBodyEncoding
