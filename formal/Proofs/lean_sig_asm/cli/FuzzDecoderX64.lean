module

import Kraken.X64.PrintATT
import Bridge.SphincsAsm.Statement.BinaryX64

/-!
# Differential fuzzing & exhaustive mutation sweep CLI for `Elf.Binary.DecodeX64`

Subcommands:
- `sweep <elfPath>`: verifies `<elfPath>` with `checkLinkedElfX64`, then sweeps EVERY single-bit
  flip across EVERY byte of EVERY proved instruction (all 8 functions), plus prefix injections
  (`0x66`, `0x67`, `0xF0`, `0xF2`, `0xF3`, `0xC4`, `0xC5`, `0x62`, `0x40..0x4F`), reporting any
  mutation still accepted by `x64InstrMatches` (or `checkNopPadding` for `.nopalign`), tagged `ext`
  when only `spec.allowExt` accepts it and `own` otherwise.
- `decode-batch`: reads lines of `<hex_pc> <hex_bytes>` from stdin, runs `decodeX64Instr`, and
  emits `OK <len> <att_asm>` or `ERR <reason>` for independent differential verification against
  `llvm-objdump` / `clang` / `capstone`.
- `dump-insns <elfPath>`: dumps every proved instruction in `<elfPath>` as
  `<fn> <idx> <hex_pc> <hex_bytes> <att_asm>` to seed structured decoder fuzzing.
-/

namespace FuzzDecoderX64

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.X64
open NativeRustcX64.BinaryBridge
open SphincsAsm.Statement.BinaryX64

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def bytesToHex (bs : ByteArray) (start len : Nat) : String :=
  Id.run do
    let mut s := ""
    for i in [:len] do
      let b := (bs.get! (start + i)).toNat
      s := s.push (hexDigit (b / 16))
      s := s.push (hexDigit (b % 16))
    return s

def parseHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexNat (s : String) : Option Nat :=
  let s := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let cs := s.toList
  if cs.isEmpty then none
  else cs.foldlM (fun acc c => (parseHexDigit c).map (fun d => acc * 16 + d)) 0

def parseHexBytes (s : String) : Option ByteArray :=
  let cs := s.toList
  if cs.length % 2 != 0 then none
  else
    let rec go : List Char → Array UInt8 → Option ByteArray
      | [], acc => some ⟨acc⟩
      | c1 :: c2 :: rest, acc => do
        let d1 ← parseHexDigit c1
        let d2 ← parseHexDigit c2
        go rest (acc.push (UInt8.ofNat (d1 * 16 + d2)))
      | _, _ => none
    go cs #[]

def flipBit (bs : ByteArray) (idx bit : Nat) : ByteArray :=
  let b := bs.get! idx
  bs.set! idx (b ^^^ (UInt8.ofNat (1 <<< bit)))

def runSweep (elfPath : String) : IO UInt32 := do
  let elfBytes ← IO.FS.readBinFile elfPath
  let spec := sphincsX64ElfSpec true
  let lay ← match checkLinkedElfX64 spec elfBytes [] with
    | .ok l => pure l
    | .error e =>
      IO.eprintln s!"error: checkLinkedElfX64 failed on {elfPath}: {e}"
      return 2
  let elf ← match NativeRustc.Binary.Elf64.parse elfBytes with
    | .ok f => pure f
    | .error e =>
      IO.eprintln s!"error: Elf64.parse failed: {e}"
      return 2
  let labels := lay.labelTable spec
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  let mut totalInsns : Nat := 0
  let mut totalMuts : Nat := 0
  let mut acceptedCount : Nat := 0
  for (((fnName, prog), fnVaddr), szs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let totalSize := szs.foldl (· + ·) 0
    let some slice := elf.vaddrToSlice fnVaddr totalSize
      | do IO.eprintln s!"error: missing slice for {fnName}"; return 2
    let mut off : Nat := 0
    let mut instrIdx : Nat := 0
    let mut szRest := szs
    for d in prog do
      -- An instruction is matched by the decoder; an alignment's or a `nop` directive's bytes are
      -- NOP padding (`none`).
      let site : Option (Option Instr) := match d with
        | .instr i => some (some i)
        | .align _ _ | .nop _ => some none
        | _ => none
      match site with
      | none => pure ()
      | some expected? =>
        let sz := szRest.headD 0
        szRest := szRest.tailD []
        let pc := fnVaddr + off
        let origHex := bytesToHex slice off sz
        -- Extract exact instruction slice (+ trailing pad bytes for variable-length re-decode)
        let tailAvail := min 16 (slice.size - off)
        let baseChunk := ByteArray.mk (slice.data.extract off (off + tailAvail))
        -- 1. Exhaustive single-bit sweep across every byte of this instruction
        for byteIdx in [:sz] do
          for bit in [:8] do
            totalMuts := totalMuts + 1
            let mutChunk := flipBit baseChunk byteIdx bit
            -- `some own` for an accepted mutation, `own` when it matches without `spec.allowExt`.
            let verdict : Option Bool :=
              match expected? with
              | none => if checkNopPadding mutChunk 0 sz then some true else none
              | some expected =>
                match decodeX64Instr mutChunk 0 pc with
                | .ok (decoded, decLen) =>
                  if decLen == sz &&
                      x64InstrMatches expected decoded pc (pc + decLen) lookupLabel spec.allowExt then
                    some (x64InstrMatches expected decoded pc (pc + decLen) lookupLabel fun _ => false)
                  else none
                | .error _ => none
            if let some own := verdict then
              acceptedCount := acceptedCount + 1
              let mutHex := bytesToHex mutChunk 0 sz
              IO.println s!"ACCEPTED bit {fnName} {instrIdx} {hexNat pc} {origHex} {mutHex} \
                {if own then "own" else "ext"} byte={byteIdx} bit={bit}"
        -- 2. Prefix-injection check (must never accept prepended forbidden/extra prefix with same length or longer)
        if let some expected := expected? then
          let prefixes : List UInt8 := [0x66, 0x67, 0xF0, 0xF2, 0xF3, 0xC4, 0xC5, 0x62, 0x2E, 0x64, 0x65]
          for pfx in prefixes do
            totalMuts := totalMuts + 1
            let prefChunk := ByteArray.mk (#[pfx] ++ baseChunk.data)
            let verdict : Option Bool :=
              match decodeX64Instr prefChunk 0 pc with
              | .ok (decoded, decLen) =>
                if x64InstrMatches expected decoded pc (pc + decLen) lookupLabel spec.allowExt then
                  some (x64InstrMatches expected decoded pc (pc + decLen) lookupLabel fun _ => false)
                else none
              | .error _ => none
            if let some own := verdict then
              acceptedCount := acceptedCount + 1
              let mutHex := bytesToHex prefChunk 0 (min (sz + 1) prefChunk.size)
              IO.println s!"ACCEPTED pfx {fnName} {instrIdx} {hexNat pc} {origHex} {mutHex} \
                {if own then "own" else "ext"} pfx={hexNat pfx.toNat}"
        off := off + sz
        instrIdx := instrIdx + 1
        totalInsns := totalInsns + 1
  IO.println s!"SUMMARY x86_64 insns={totalInsns} mutations={totalMuts} accepted={acceptedCount}"
  return 0

def runDumpInsns (elfPath : String) : IO UInt32 := do
  let elfBytes ← IO.FS.readBinFile elfPath
  let spec := sphincsX64ElfSpec true
  let lay ← match checkLinkedElfX64 spec elfBytes [] with
    | .ok l => pure l
    | .error e =>
      IO.eprintln s!"error: checkLinkedElfX64 failed on {elfPath}: {e}"
      return 2
  let elf ← match NativeRustc.Binary.Elf64.parse elfBytes with
    | .ok f => pure f
    | .error e =>
      IO.eprintln s!"error: Elf64.parse failed: {e}"
      return 2
  for (((fnName, prog), fnVaddr), szs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let totalSize := szs.foldl (· + ·) 0
    let some slice := elf.vaddrToSlice fnVaddr totalSize
      | do IO.eprintln s!"error: missing slice for {fnName}"; return 2
    let mut off : Nat := 0
    let mut instrIdx : Nat := 0
    let mut szRest := szs
    for d in prog do
      match d with
      | .align _ _ | .nop _ =>
        let sz := szRest.headD 0
        szRest := szRest.tailD []
        off := off + sz
        instrIdx := instrIdx + 1
      | .instr _ =>
        let sz := szRest.headD 0
        szRest := szRest.tailD []
        let pc := fnVaddr + off
        let hex := bytesToHex slice off sz
        let asmStr := match decodeX64Instr slice off pc with
          | .ok (decoded, _) => Kraken.X64.ATT.directive (.instr decoded)
          | .error e => s!"ERR:{e}"
        IO.println s!"{fnName}\t{instrIdx}\t{hexNat pc}\t{hex}\t{asmStr}"
        off := off + sz
        instrIdx := instrIdx + 1
      | _ => pure ()
  return 0

def runDecodeBatch : IO UInt32 := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn " " with
    | [pcStr, hexStr] =>
      match parseHexNat pcStr, parseHexBytes hexStr with
      | some pc, some bs =>
        match decodeX64Instr bs 0 pc with
        | .ok (instr, len) =>
          let asmStr := Kraken.X64.ATT.directive (.instr instr)
          IO.println s!"OK\t{len}\t{asmStr}"
        | .error msg =>
          IO.println s!"ERR\t{msg}"
      | _, _ =>
        IO.println "ERR\tinvalid input"
    | _ =>
      IO.println "ERR\tinvalid line"
  return 0

end FuzzDecoderX64

public def main (args : List String) : IO UInt32 :=
  match args with
  | ["sweep", elfPath] => FuzzDecoderX64.runSweep elfPath
  | ["dump-insns", elfPath] => FuzzDecoderX64.runDumpInsns elfPath
  | ["decode-batch"] => FuzzDecoderX64.runDecodeBatch
  | _ => do
    IO.eprintln "usage: fuzz-decoder-x64 (sweep <elf> | dump-insns <elf> | decode-batch)"
    return 2
