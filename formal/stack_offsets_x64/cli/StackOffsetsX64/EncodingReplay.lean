module

public import Kraken.X64.PrintATT

/-!
# The shared steps of the encoding replays

The encoding replays (`cli/*EncodingReplay.lean`, run by `replay/replay-*.sh`) print Kraken directive rows with
Kraken's AT&T printer, assemble them with GNU as and compare the bytes with the linked ones. This module holds the
steps they share:

- the labels around each row (`rowStart`, `rowEnd`), a row's offset from `0x400000` in the image (`sectionOffset`),
  and a call written relative to the label right after it (`renderCall`, `call .Lafter_N+(d)`), since GNU as
  would otherwise emit a relocation for a numeric call target;
- running a tool with `LC_ALL=C` (`runTool`), and the pipeline from a source to its bytes (`assemble`: GNU as with
  `--fatal-warnings`, no relocation left, `objcopy` of `.text`);
- reading the assembled object back: symbol offsets from `nm` (`symbols`, `symbolOffset`), each row's start and
  size and each label's address (`checkRows`, `checkLabels`), and the instruction starts that `objdump` decodes
  (`decodedStarts`);
- comparing bytes: a SHA-256 digest (`matchesDigest`) and a control that changes one row's bytes only
  (`changedOnlyRow`).

It belongs to the library `EncodingReplay`, not to `StackOffsetsX64`: no theorem imports it, and the axiom
footprint of `check-all.sh` does not load it.
-/

namespace StackOffsetsX64.EncodingReplay

/-- The label before row `index`. -/
public def rowStart (index : Nat) : String := s!".Lrow_{index}"

/-- The label after row `index`. -/
public def rowEnd (index : Nat) : String := s!".Lafter_{index}"

/-- The offset of `pc` from `0x400000`: its file offset in the linked image, and its offset in an assembled
object whose source starts with `.org` at the first row's offset. -/
public def sectionOffset (pc : Int64) : Nat := pc.toBitVec.toNat - 0x400000

/-- `printed` with a call written relative to the label after row `index`, `call .Lafter_N+(d)`, which GNU as
assembles to the same `e8 rel32` without a relocation; any other directive as printed. -/
public def renderCall (printed : String) (index : Nat) : String :=
  if printed.startsWith "call " then s!"call {rowEnd index}+({(printed.drop 5).toString})" else printed

/-- Runs `cmd` with `args` in `directory` with `LC_ALL=C`, and returns its standard output. Fails if it exits
nonzero. -/
public def runTool (directory : System.FilePath) (cmd : String) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd, args, cwd := some directory, env := #[("LC_ALL", some "C")] }
  unless result.exitCode == 0 do
    throw (IO.userError s!"{cmd} exited {result.exitCode}\n{result.stderr}")
  return result.stdout

/-- Writes `source` to `name.s` in `directory`, assembles it with GNU as (`--64 --keep-locals --fatal-warnings`)
into `name.o`, fails if a relocation remains, and returns the bytes of its `.text` section, which `objcopy` writes to
`name.bin`. -/
public def assemble (directory : System.FilePath) (name source : String) : IO (List UInt8) := do
  IO.FS.writeFile (directory / s!"{name}.s") source
  let _ ← runTool directory "as" #["--64", "--keep-locals", "--fatal-warnings", "-o", s!"{name}.o", s!"{name}.s"]
  let relocations ← runTool directory "readelf" #["-rW", s!"{name}.o"]
  unless relocations.trimAscii.toString == "There are no relocations in this file." do
    throw (IO.userError s!"Unexpected assembly relocations\n{relocations}")
  let _ ← runTool directory "objcopy" #["-O", "binary", "-j", ".text", s!"{name}.o", s!"{name}.bin"]
  return (← IO.FS.readBinFile (directory / s!"{name}.bin")).toList

/-- The symbol table of `name.o` in `directory`, as `nm --format=posix --radix=d` prints it. -/
public def symbols (directory : System.FilePath) (name : String) : IO String :=
  runTool directory "nm" #["--format=posix", "--radix=d", s!"{name}.o"]

/-- The offset of the symbol `name` in a symbol table that `symbols` printed. Fails if it is missing. -/
public def symbolOffset (symbols : String) (name : String) : IO Nat := do
  for line in symbols.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") with
    | symbol :: _ :: value :: _ =>
      if symbol == name then
        let some offset := value.toNat? | throw (IO.userError s!"Invalid offset for {name}")
        return offset
    | _ => pure ()
  throw (IO.userError s!"Missing assembly symbol {name}")

/-- Checks that each row of `rows`, between the labels `rowStart index` and `rowEnd index`, starts at its
`sectionOffset` and has its `Sized` size. `context` prefixes the error. -/
public def checkRows (symbols : String) (rows : List (Int64 × Kraken.Sized Directive)) (context : String := "") :
    IO Unit := do
  for ((pc, instruction), index) in rows.zipIdx do
    let start ← symbolOffset symbols (rowStart index)
    let stop ← symbolOffset symbols (rowEnd index)
    unless start == sectionOffset pc && stop == start + instruction.size do
      throw (IO.userError s!"{context}Assembly row {index} at {sectionOffset pc} has a different start or size")

/-- Checks that each label of `labels` lies at the `sectionOffset` of its address. `context` prefixes the
error. -/
public def checkLabels (symbols : String) (labels : List (Label × Int64)) (context : String := "") : IO Unit := do
  for (name, addr) in labels do
    unless (← symbolOffset symbols name) == sectionOffset addr do
      throw (IO.userError s!"{context}Assembly label {name} has a different address")

/-- The value of lowercase hexadecimal digits, or `none` if a character is not one. -/
public def hexValue (text : String) : Option Nat :=
  text.foldl (fun value c => value.bind fun n =>
    if '0' ≤ c && c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

/-- The start offset of each instruction in an `objdump -d --no-show-raw-insn` listing. -/
public def disassembledStarts (listing : String) : IO (List Nat) := do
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

/-- The start offset of each instruction that `objdump` decodes in `name.o` from the offset `start` on. -/
public def decodedStarts (directory : System.FilePath) (name : String) (start : Nat) : IO (List Nat) := do
  disassembledStarts (← runTool directory "objdump" #["-d", "--no-show-raw-insn", s!"--start-address={start}",
    s!"{name}.o"])

/-- Writes `bytes` to `file` in `directory` and whether their SHA-256 is `digest`. -/
public def matchesDigest (directory : System.FilePath) (file : String) (bytes : List UInt8) (digest : String) :
    IO Bool := do
  IO.FS.writeBinFile (directory / file) ⟨bytes.toArray⟩
  return (← runTool directory "sha256sum" #[file]) == s!"{digest}  {file}\n"

/-- Whether `changed` differs from `assembled` and only in the `size` bytes from `start`. -/
public def changedOnlyRow (changed assembled : List UInt8) (start size : Nat) : Bool :=
  changed != assembled && changed.take start == assembled.take start &&
    changed.drop (start + size) == assembled.drop (start + size)

end StackOffsetsX64.EncodingReplay
