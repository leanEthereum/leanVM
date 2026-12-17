module

import Kraken.AArch64.Print
import Bridge.SphincsAsm.Statement.BinaryArm

/-!
# Differential fuzzing & exhaustive mutation sweep CLI for `Elf.Binary.DecodeArm`

Subcommands:
- `sweep <elfPath>`: verifies `<elfPath>` with `checkLinkedElfArm`, then sweeps EVERY single-bit
  flip (`0..31`) across EVERY 32-bit instruction word of EVERY function of the linked-ELF
  specification, reporting any mutated word still accepted by `armInstrMatches`, tagged `ext` when
  only `spec.allowExt` accepts it and `own` otherwise.
- `decode-batch`: reads lines of `<hex_pc> <hex_u32>` from stdin, runs `decodeArmWord`, and emits
  `OK <arm_asm>` or `ERR <reason>` for independent differential verification against
  `llvm-objdump` / `clang` / `capstone`.
- `dump-insns <elfPath>`: dumps every proved instruction word in `<elfPath>` as
  `<fn> <idx> <hex_pc> <hex_u32> <arm_asm>` to seed structured decoder fuzzing.
-/

namespace FuzzDecoderArm

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustcArm.BinaryBridge
open SphincsAsm.Statement.BinaryArm

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def u32ToHex8 (w : UInt32) : String :=
  Id.run do
    let mut s := ""
    let n := w.toNat
    for i in [:8] do
      let shift := (7 - i) * 4
      s := s.push (hexDigit ((n >>> shift) &&& 0xF))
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

def runSweep (elfPath : String) : IO UInt32 := do
  let elfBytes ← IO.FS.readBinFile elfPath
  let spec := sphincsArmElfSpec true
  let lay ← match checkLinkedElfArm spec elfBytes [] with
    | .ok l => pure l
    | .error e =>
      IO.eprintln s!"error: checkLinkedElfArm failed on {elfPath}: {e}"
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
  for ((fnName, prog), fnVaddr) in spec.codeFns.zip lay.codeAddrs do
    let totalSize := countArmInstrs prog * 4
    let some slice := elf.vaddrToSlice fnVaddr totalSize
      | do IO.eprintln s!"error: missing slice for {fnName}"; return 2
    let mut off : Nat := 0
    let mut instrIdx : Nat := 0
    for d in prog do
      match d with
      | .label _ => pure ()
      | .instr expected =>
        let pc := fnVaddr + off
        let some origW := readU32LE slice off
          | do IO.eprintln s!"error: truncated word in {fnName}"; return 2
        for bit in [:32] do
          totalMuts := totalMuts + 1
          let mutW : UInt32 := origW ^^^ (UInt32.ofNat (1 <<< bit))
          -- `some own` for an accepted word, `own` when it matches without `spec.allowExt`.
          let verdict : Option Bool :=
            match decodeArmWord pc mutW with
            | .ok decoded =>
              if armInstrMatches expected decoded pc lookupLabel spec.allowExt then
                some (armInstrMatches expected decoded pc lookupLabel fun _ => false)
              else none
            | .error _ => none
          if let some own := verdict then
            acceptedCount := acceptedCount + 1
            IO.println s!"ACCEPTED bit {fnName} {instrIdx} {hexNat pc} {u32ToHex8 origW} {u32ToHex8 mutW} \
              {if own then "own" else "ext"} bit={bit}"
        off := off + 4
        instrIdx := instrIdx + 1
        totalInsns := totalInsns + 1
      | _ => pure ()
  IO.println s!"SUMMARY aarch64 insns={totalInsns} mutations={totalMuts} accepted={acceptedCount}"
  return 0

def runDumpInsns (elfPath : String) : IO UInt32 := do
  let elfBytes ← IO.FS.readBinFile elfPath
  let spec := sphincsArmElfSpec true
  let lay ← match checkLinkedElfArm spec elfBytes [] with
    | .ok l => pure l
    | .error e =>
      IO.eprintln s!"error: checkLinkedElfArm failed on {elfPath}: {e}"
      return 2
  let elf ← match NativeRustc.Binary.Elf64.parse elfBytes with
    | .ok f => pure f
    | .error e =>
      IO.eprintln s!"error: Elf64.parse failed: {e}"
      return 2
  for ((fnName, prog), fnVaddr) in spec.codeFns.zip lay.codeAddrs do
    let totalSize := countArmInstrs prog * 4
    let some slice := elf.vaddrToSlice fnVaddr totalSize
      | do IO.eprintln s!"error: missing slice for {fnName}"; return 2
    let mut off : Nat := 0
    let mut instrIdx : Nat := 0
    for d in prog do
      match d with
      | .instr _ =>
        let pc := fnVaddr + off
        let some origW := readU32LE slice off
          | do IO.eprintln s!"error: truncated word in {fnName}"; return 2
        let asmStr := match decodeArmWord pc origW with
          | .ok decoded => Kraken.AArch64.Print.directive (.instr decoded)
          | .error e => s!"ERR:{e}"
        IO.println s!"{fnName}\t{instrIdx}\t{hexNat pc}\t{u32ToHex8 origW}\t{asmStr}"
        off := off + 4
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
    | [pcStr, wStr] =>
      match parseHexNat pcStr, parseHexNat wStr with
      | some pc, some wn =>
        match decodeArmWord pc (UInt32.ofNat wn) with
        | .ok instr =>
          let asmStr := Kraken.AArch64.Print.directive (.instr instr)
          IO.println s!"OK\t{asmStr}"
        | .error msg =>
          IO.println s!"ERR\t{msg}"
      | _, _ =>
        IO.println "ERR\tinvalid input"
    | _ =>
      IO.println "ERR\tinvalid line"
  return 0

end FuzzDecoderArm

public def main (args : List String) : IO UInt32 :=
  match args with
  | ["sweep", elfPath] => FuzzDecoderArm.runSweep elfPath
  | ["dump-insns", elfPath] => FuzzDecoderArm.runDumpInsns elfPath
  | ["decode-batch"] => FuzzDecoderArm.runDecodeBatch
  | _ => do
    IO.eprintln "usage: fuzz-decoder-arm (sweep <elf> | dump-insns <elf> | decode-batch)"
    return 2
