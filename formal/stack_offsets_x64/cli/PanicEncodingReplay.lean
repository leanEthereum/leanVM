module

import StackOffsetsX64.PanicPaths
import StackOffsetsX64.EncodingReplay

/-!
# The encoding replay of the panic rows

`lake exe panic-encoding` (run by `replay/replay-panic.sh`) prints the rows of `panicCode` with Kraken's AT&T
printer, one source per linked range, and a call relative to the label right after it (`call .Lafter_N+(d)`).
The raw `ud2` row prints as `.byte 15, 11`. GNU as assembles each source after `.org` at the range's section
offset with `--fatal-warnings`. The replay rejects any relocation, checks each row's start and size, and checks
that the bytes end at the range's end. `objdump` must decode each range into one instruction per row. The
SHA-256 of each range's reassembled bytes must be the pinned digest of the linked range, which `replay/README.md`
shows how to compute from both linked images. Every row of `panicCode` lies in exactly one range.

Three controls each change one row: the displacement of the call in `panic_nounwind_fmt` plus one, the `ud2`
bytes `0f 0b` replaced by `0f 05`, and `push %rbx` in place of `push %rbp` at `0x4006b9`. Each control must
fail its range's digest and change only its own row's bytes, and the call control must leave the opcode byte
unchanged. The replay does not check the binutils version: a different assembler can make the comparison fail,
not pass with different bytes.
-/

namespace StackOffsetsX64.PanicPaths

open EncodingReplay

/-- A linked range: its first address, its end, and the SHA-256 of its bytes. -/
private structure PanicRange where
  start : Nat
  stop : Nat
  digest : String

private def panicRanges : List PanicRange :=
  [ ⟨0x400580, 0x400582, "54468dbf4fa476a33fda462613e3906e78c91c71147953fd83a2a92b2fcc2e32"⟩
  , ⟨0x4006a0, 0x4006a9, "7a0d1cdf254f021b81a6392ccfdeac111314abdcacc010589398b642f5955d22"⟩
  , ⟨0x4006b0, 0x4006c2, "24cc60f22e9d1ac85b13d6e6ab1c9db535fbf6cb894bf214664c6e8cbb667e82"⟩
  , ⟨0x4006d0, 0x4006d9, "18cd367778b8636fc83bf0471b48089a140d23f8e8cf1fc734f1666e15dfa880"⟩ ]

private def address (pc : Int64) : Nat := pc.toBitVec.toNat

private def inRange (range : PanicRange) (pc : Int64) : Bool :=
  range.start ≤ address pc && address pc < range.stop

private def renderAssembly (range : PanicRange) (rows : List (Int64 × Kraken.Sized Directive)) : String :=
  let lines := rows.zipIdx.flatMap fun ((_, instruction), index) =>
    [s!"{rowStart index}:", renderCall (Kraken.X64.ATT.directive instruction.directive) index, s!"{rowEnd index}:"]
  "\n".intercalate ([".text", s!".org {range.start - 0x400000}"] ++ lines) ++ "\n"

/-- Assembles the rows of one range and returns the range's bytes, after checking each row's start and size,
the end of the bytes and the decoded instruction starts. -/
private def assembleRange (directory : System.FilePath) (range : PanicRange)
    (rows : List (Int64 × Kraken.Sized Directive)) : IO (List UInt8) := do
  let bytes ← assemble directory "panic" (renderAssembly range rows)
  checkRows (← symbols directory "panic") rows
  unless bytes.length == range.stop - 0x400000 do
    throw (IO.userError s!"Assembly bytes do not end at {range.stop}")
  let start := range.start - 0x400000
  let starts := (← decodedStarts directory "panic" start).filter (start ≤ ·)
  unless starts == rows.map (sectionOffset ·.1) do
    throw (IO.userError "Disassembled instruction starts differ from the directive rows")
  return bytes.drop start

private def matchesRangeDigest (directory : System.FilePath) (range : PanicRange) (bytes : List UInt8) :
    IO Bool := do
  return bytes.length == range.stop - range.start && (← matchesDigest directory "panic.text" bytes range.digest)

private def rangeOf (pc : Int64) : IO PanicRange := do
  let some range := panicRanges.find? (inRange · pc)
    | throw (IO.userError s!"No range holds {address pc}")
  return range

private def rangeRows (range : PanicRange) : List (Int64 × Kraken.Sized Directive) :=
  panicCode.filter (inRange range ·.1)

/-- Replaces the row at `pc` by `change` of it, reassembles its range, and checks that the change alters only
that row's bytes, keeps its first `kept` bytes, and fails the range's digest. -/
private def checkControl (directory : System.FilePath) (pc : Int64) (kept : Nat) (description : String)
    (change : Kraken.Sized Directive → IO (Kraken.Sized Directive)) : IO Unit := do
  let range ← rangeOf pc
  let rows := rangeRows range
  let some index := rows.findIdx? (·.1 == pc) | throw (IO.userError s!"Missing row at {address pc}")
  let some (_, instruction) := rows[index]? | throw (IO.userError s!"Missing row at {address pc}")
  let assembled ← assembleRange directory range rows
  let changed ← assembleRange directory range (rows.set index (pc, ← change instruction))
  let start := address pc - range.start
  unless changedOnlyRow changed assembled start instruction.size &&
      changed.take (start + kept) == assembled.take (start + kept) do
    throw (IO.userError s!"The changed {description} must change only its own row")
  if ← matchesRangeDigest directory range changed then
    throw (IO.userError s!"The changed {description} must not match the pinned digest")
  IO.println s!"The changed {description} is rejected and changes only its own row."

private def replayPanicEncoding : IO Unit := IO.FS.withTempDir fun directory => do
  unless panicCode.all (fun row => (panicRanges.filter (inRange · row.1)).length == 1) do
    throw (IO.userError "Every panic row must lie in exactly one range")
  for range in panicRanges do
    let assembled ← assembleRange directory range (rangeRows range)
    unless ← matchesRangeDigest directory range assembled do
      throw (IO.userError s!"Reassembled range at {range.start} differs from the pinned digest")
  IO.println s!"All {panicCode.length} printed rows match the pinned digests of the four panic ranges."

  checkControl directory 0x4006d4 1 "call rel32" fun instruction => do
    let .instr (.regular aw w (.call (.rel (.int64 rel)))) := instruction.directive
      | throw (IO.userError "Expected the call row of panic_nounwind_fmt")
    return { instruction with directive := .instr (.regular aw w (.call (.rel (.int64 (rel + 1))))) }
  checkControl directory 0x400580 0 "ud2 row" fun instruction => do
    let .byteArray _ := instruction.directive | throw (IO.userError "Expected the ud2 row")
    return { instruction with directive := .byteArray ⟨#[0x0f, 0x05]⟩ }
  checkControl directory 0x4006b9 0 "push register" fun instruction => do
    let .instr (.regular aw .W64 (.push _)) := instruction.directive
      | throw (IO.userError "Expected the push row of panic_bounds_check")
    return { instruction with directive := .instr (.regular aw .W64 (.push (.reg (.low .rbx .W64)))) }

end StackOffsetsX64.PanicPaths

/-- Runs the panic rows' encoding comparison and its three controls, and fails on the first mismatch. -/
public def main : IO Unit := StackOffsetsX64.PanicPaths.replayPanicEncoding
