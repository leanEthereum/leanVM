module

import SphincsAsm.Statement.BytesArm

/-!
# The byte machine on a linked AArch64 ELF (`run-bytes-arm`)

Runs `NativeRustcArm.ByteMachine.step` (`Elf.Arm.ByteMachine`): each step fetches the four bytes at
the program counter from the executable segments of the ELF, decodes them with `decodeArmWord` and
runs Kraken's `Instr.interp`. No Kraken `Program` is run.

Before it runs, the executor checks, on this file, the hypotheses of
`SphincsAsm.Statement.BytesArm.LoadedVerifyConfined`: it finds a layout with `checkLinkedElfArm`,
gives each label of `NativeRustcArm.deadLabels` the address the code refers to (`scanArmRefs`), and
checks `ArmElfLayout.structuralOk` and, for each of the nine functions, that the code memory holds
the bytes at its address (`ByteMachine.Holds`) and that `matchArmProgram` accepts them with no label
left unresolved (`ByteMachine.Loaded`).

It then runs `sphincs_verify` from its entry on the leanSPHINCS known answer, which must return 1,
on the known answer with one bit of the signature flipped, which must return 0, and with `--rejects`
on each case of `known_answer_rejects.hex`, which must return 0.
-/

namespace RunBytesArm

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm

/-- The code memory of an ELF: the bytes of its executable `PT_LOAD` segments, at their addresses. -/
def codeOfElf (elf : File) : CodeMem := fun a =>
  match elf.execSegments.find? (fun p => p.pVaddr ≤ a && a < p.pVaddr + p.pFilesz) with
  | some p =>
    let off := p.pOffset + (a - p.pVaddr)
    if h : off < elf.bytes.size then some (elf.bytes.get off h) else none
  | none => none

/-- The layout `lay` of `sphincsArmElfSpecFor .none` with an address for each dead label: the one
the code of the nine functions refers to. -/
def closeLayout (elf : File) (lay : ArmElfLayout) : Except String ArmElfLayout := do
  let spec := sphincsArmElfSpecFor .none
  let mut refs : List (Label × Nat) := []
  for ((name, prog), va) in spec.codeFns.zip lay.codeAddrs do
    let some slice := elf.vaddrToSlice va (countArmInstrs prog * 4)
      | throw s!"`{name}` is not in a PT_LOAD segment"
    let (calls, rodatas) ← scanArmRefs slice va prog
    refs := refs ++ calls ++ rodatas
  let mut dead : List Nat := []
  for l in NativeRustcArm.deadLabels do
    let some (_, a) := refs.find? (·.1 == l)
      | throw s!"the code does not refer to the dead label `{l}`"
    dead := dead ++ [a]
  pure { lay with rodataAddrs := lay.rodataAddrs ++ dead }

/-- The executable form of the hypotheses of `LoadedVerifyConfined` on `lay` and the code memory
of `elf`. -/
def checkLoaded (elf : File) (lay : ArmElfLayout) : Except String Unit := do
  if !lay.structuralOk closedSpec then
    throw "the closed layout fails the structural checks"
  let code := codeOfElf elf
  let lookup := tableLookup (lay.labelTable closedSpec)
  for (va, prog) in lay.placedFns closedSpec do
    if !symbolicTargets prog then
      throw s!"the function at {hexNat va} has a literal PC-relative operand"
    let some slice := elf.vaddrToSlice va (countArmInstrs prog * 4)
      | throw s!"the function at {hexNat va} is not in a PT_LOAD segment"
    for i in [0 : slice.size] do
      if code (va + i) != slice.data[i]? then
        throw s!"the code memory does not hold the byte at {hexNat (va + i)}"
    matchArmProgram slice va prog lookup (fun _ => false) false

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexBytes (s : String) : Option (Array UInt8) := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then none
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  for i in [0 : cs.size / 2] do
    let hi ← hexDigit cs[2 * i]!
    let lo ← hexDigit cs[2 * i + 1]!
    out := out.push (UInt8.ofNat (16 * hi + lo))
  return out

def storeArr (d : DataMem) (base : BitVec 64) (bs : Array UInt8) : DataMem := Id.run do
  let mut m := d
  for i in [0 : bs.size] do
    m := m.insert (base + BitVec.ofNat 64 i) bs[i]!
  return m

def accessInsideAny (addr : BitVec 64) (w : MemWidth) (regions : List (UInt64 × Nat)) : Bool :=
  regions.any fun (base, len) => base.toNat ≤ addr.toNat && addr.toNat + w.bytes ≤ base.toNat + len

def fmtHex (x : UInt64) : String := hexNat x.toNat

/-- The outcome of a step: the next state, or why there is none. An access outside the regions that
`VerifyConfined` allows is an error, and an undefined value is a fixed one. -/
def handleEffects (readRegions writeRegions : List (UInt64 × Nat)) : Effects → Except String MachineState
  | .done st => .ok st
  | .unimplemented msg => .error s!"unimplemented: {msg}"
  | .unaligned_sp sp => .error s!"unaligned SP: {sp}"
  | .nonmem_load _ addr _ _ => .error s!"load outside the data memory at {fmtHex (UInt64.ofBitVec addr)}"
  | .nonmem_store _ addr _ _ => .error s!"store outside the data memory at {fmtHex (UInt64.ofBitVec addr)}"
  | .require_read_access addr w ok =>
    if accessInsideAny addr w readRegions then handleEffects readRegions writeRegions (ok ())
    else .error s!"read of {fmtHex (UInt64.ofBitVec addr)} ({w.bytes} B) outside the allowed regions"
  | .require_write_access addr w ok =>
    if accessInsideAny addr w writeRegions then handleEffects readRegions writeRegions (ok ())
    else .error s!"write of {fmtHex (UInt64.ofBitVec addr)} ({w.bytes} B) outside the stack frame"
  | .require_exec_access _ ok => handleEffects readRegions writeRegions (ok ())
  | @Effects.undefined _ t cont => handleEffects readRegions writeRegions (cont (t.from_hash 0))

/-- Run `sphincs_verify` on the byte machine over `code` from its entry at `entry`, with the three
tables at `tables`: the value of `X0` at the return address and the number of steps. -/
def runOne (code : CodeMem) (entry : Nat) (tables : List (UInt64 × Array UInt8))
    (pkBytes msgBytes sigBytes : Array UInt8) : Except String (UInt64 × Nat) := do
  let spAddr : UInt64 := 0x7fff00000000
  let pkAddr : UInt64 := 0x10000000
  let msgAddr : UInt64 := 0x10001000
  let sigAddr : UInt64 := 0x10002000
  let retAddrU64 : UInt64 := 0x12345678
  let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
  let stkLow : UInt64 := spAddr - UInt64.ofNat sphincsStackSize
  let mut dmem : DataMem := ∅
  dmem := storeArr dmem stkLow.toBitVec (Array.replicate sphincsStackSize 0)
  for (v, bytes) in tables do
    dmem := storeArr dmem v.toBitVec bytes
  dmem := storeArr dmem pkAddr.toBitVec pkBytes
  dmem := storeArr dmem msgAddr.toBitVec msgBytes
  dmem := storeArr dmem sigAddr.toBitVec sigBytes
  let allowedRead : List (UInt64 × Nat) := [
    (stkLow, sphincsStackSize), (pkAddr, pkSize), (msgAddr, msgSize), (sigAddr, sigSize)
  ] ++ tables.map fun (v, bytes) => (v, bytes.size)
  let allowedWrite : List (UInt64 × Nat) := [(stkLow, sphincsStackSize)]
  let entryRegs : Reg64s := {
    SP := spAddr, X0 := pkAddr, X1 := msgAddr, X2 := sigAddr, X30 := retAddrU64,
    X19 := 0x1919191919191919, X20 := 0x2020202020202020, X21 := 0x2121212121212121,
    X22 := 0x2222222222222222, X23 := 0x2323232323232323, X24 := 0x2424242424242424,
    X25 := 0x2525252525252525, X26 := 0x2626262626262626, X27 := 0x2727272727272727,
    X28 := 0x2828282828282828, X29 := 0x2929292929292929
  }
  let mut state : MachineState := ⟨{ regs := entryRegs, dmem := dmem }, Int64.ofNat entry⟩
  let mut steps : Nat := 0
  let maxSteps : Nat := 5000000
  while state.pc != retAddr do
    if steps ≥ maxSteps then
      throw s!"more than {maxSteps} steps"
    match handleEffects allowedRead allowedWrite (ByteMachine.step ⟨code, state⟩ .done) with
    | .error e => throw s!"step {steps} at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}: {e}"
    | .ok next =>
      state := next
      steps := steps + 1
  if state.data.regs.SP != spAddr then
    throw s!"SP changed: {fmtHex state.data.regs.SP}"
  for r in [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] do
    if state.data.regs.getXReg r != entryRegs.getXReg r then
      throw "a callee-saved register changed"
  return (state.data.regs.X0, steps)

def run (elfPath cratesDir : String) (rejects : Bool) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile elfPath
  let prep : Except String (File × ArmElfLayout) := do
    let elf ← parse bytes
    let lay0 ← checkLinkedElfArm (sphincsArmElfSpecFor .none) bytes
    let lay ← closeLayout elf lay0
    checkLoaded elf lay
    pure (elf, lay)
  let (elf, lay) ← match prep with
    | .ok r => pure r
    | .error e => IO.eprintln s!"FAIL: {e}"; return 1
  IO.println s!"layout: code {lay.codeAddrs.map hexNat}, tables and dead labels {lay.rodataAddrs.map hexNat}"
  IO.println "OK the closed layout passes structuralOk; the code memory holds the bytes of the nine functions, and matchArmProgram accepts them with no label left unresolved"
  let code := codeOfElf elf
  let some entry := lay.codeAddrs[0]? | do IO.eprintln "FAIL: no entry"; return 1
  let mut tables : List (UInt64 × Array UInt8) := []
  for ((lbl, expected), va) in (sphincsArmElfSpecFor .none).rodataSecs.zip lay.rodataAddrs do
    let some slice := elf.vaddrToSlice va expected.length
      | do IO.eprintln s!"FAIL: table `{lbl}` is not in a PT_LOAD segment"; return 1
    tables := tables ++ [(UInt64.ofNat va, slice.data)]
  let vectorDir : System.FilePath := cratesDir / "lean_sphincs" / "tests" / "lean_sphincs"
  let kaLines := (← IO.FS.readFile (vectorDir / "known_answer.hex")).splitOn "\n" |>.filter (· ≠ "")
  let (some pk, some sig) := (kaLines[0]?.bind hexBytes, kaLines[1]?.bind hexBytes)
    | do IO.eprintln "FAIL: malformed known_answer.hex"; return 1
  let msg : Array UInt8 := (List.range msgSize).toArray.map fun i => UInt8.ofNat (7 * i + 3)
  let mut vectors : Array (String × Array UInt8 × Array UInt8 × Array UInt8 × UInt64) := #[
    ("known answer", pk, msg, sig, 1),
    ("known answer, bit 0 of signature byte 0 flipped", pk, msg, sig.modify 0 (· ^^^ 1), 0)]
  if rejects then
    for line in (← IO.FS.readFile (vectorDir / "known_answer_rejects.hex")).splitOn "\n" |>.filter (· ≠ "") do
      let [name, pkHex, msgHex, sigHex] := line.splitOn " "
        | do IO.eprintln "FAIL: malformed known_answer_rejects.hex"; return 1
      let (some pk, some msg, some sig) := (hexBytes pkHex, hexBytes msgHex, hexBytes sigHex)
        | do IO.eprintln s!"FAIL: malformed hex in {name}"; return 1
      vectors := vectors.push (name, pk, msg, sig, 0)
  let mut failed := false
  for (name, pk, msg, sig, want) in vectors do
    if pk.size != pkSize || msg.size != msgSize || sig.size != sigSize then
      IO.eprintln s!"FAIL: {name}: input sizes {pk.size}, {msg.size}, {sig.size}"
      failed := true
      continue
    match runOne code entry tables pk msg sig with
    | .ok (x0, steps) =>
      if x0 == want then
        IO.println s!"{name}: returns {x0} after {steps} steps of the byte machine (ok)"
      else
        IO.eprintln s!"FAIL: {name}: returns {x0}, expected {want}"
        failed := true
    | .error e =>
      IO.eprintln s!"FAIL: {name}: {e}"
      failed := true
  if failed then return 1
  IO.println s!"OK aarch64 byte machine: {vectors.size} runs of sphincs_verify from the bytes of {elfPath}"
  return 0

end RunBytesArm

open RunBytesArm in
public def main (args : List String) : IO UInt32 := do
  let mut elfPath : Option String := none
  let mut cratesDir : String := "../../crates"
  let mut rejects := false
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    match arr[i]! with
    | "--crates" => cratesDir := (arr[i + 1]?).getD cratesDir; i := i + 2
    | "--rejects" => rejects := true; i := i + 1
    | other => elfPath := some other; i := i + 1
  let some path := elfPath
    | do IO.eprintln "usage: run-bytes-arm [--crates DIR] [--rejects] ELF"; return 2
  run path cratesDir rejects
