module

import Lean.Data.Json
import Kraken.AArch64.Print
import Bridge.Elf.ElfWitness
import Bridge.Elf.Arm.Host
import Bridge.Elf.Arm.Basic
import Bridge.NativeRustcArm.Rodata.Names
import Bridge.NativeRustcArm.Code.Lib.Memcpy
import Bridge.NativeRustcArm.Code.Lib.Memset
import Bridge.NativeRustcArm.Code.Lib.KeccakF
import Bridge.NativeRustcArm.Code.Lib.Update
import Bridge.NativeRustcArm.Code.Lib.Finalize
import Bridge.NativeRustcArm.Code.Lib.Hash
import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
import Bridge.NativeRustcArm.Code.Sphincs.TreeFold
import Bridge.SphincsAsm.Statement.Arm

/-!
# Concrete AArch64 Kraken `Host` Executor

Executes the nine proved functions of `SphincsAsm.Statement.Arm.verifyCodes` using Kraken's exact
AArch64 `Directives.interp` on the address-sorted `Host` layout exported from a real linked Linux
AArch64 ELF binary, across leanSPHINCS's `known_answer.hex` and `known_answer_rejects.hex`,
dynamically checking memory confinement, stack alignment, callee-saved register preservation, and
return value in `X0`.
`--shard K/N` runs only the vectors whose index is `K` modulo `N`, so that `N` processes share them.
-/

namespace RunElfArm

open Lean NativeRustc.ElfWitness NativeRustcArm

/-- The proved programs, in the order of the layout's sections. -/
def provedFns : List (String × Program) := [
  (Lib.Memcpy.entryLabel, Lib.Memcpy.code),
  (Lib.Memset.entryLabel, Lib.Memset.code),
  (Sphincs.SphincsVerify.entryLabel, Sphincs.SphincsVerify.code),
  (Lib.KeccakF.entryLabel, Lib.KeccakF.code),
  (Lib.Update.entryLabel, Lib.Update.code),
  (Lib.Finalize.entryLabel, Lib.Finalize.code),
  (Lib.Hash.entryLabel, Lib.Hash.code),
  (Sphincs.WotsLeaf.entryLabel, Sphincs.WotsLeaf.code),
  (Sphincs.TreeFold.entryLabel, Sphincs.TreeFold.code)]

/-- The `.rodata` tables: their key in the layout JSON, their label and their bytes. -/
def rodataTables : List (String × String × List UInt8) := [
  ("rc", roundConstantsLabel, SphincsAsm.Statement.Arm.roundConstsBytes),
  ("frame", frameLabel, SphincsAsm.Statement.Arm.frameBytes)]

/-- The lines of `lean_sphincs`'s `known_answer_rejects.hex`. -/
def fileRejects : Nat := 21

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def hexBytes (s : String) : Option (Array UInt8) := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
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

def storeZeroRange (d : DataMem) (base : BitVec 64) (n : Nat) : DataMem := Id.run do
  let mut m := d
  for i in [0 : n] do
    m := m.insert (base + BitVec.ofNat 64 i) 0
  return m

@[instance_reducible]
def arm4Layout (startAddr : Int64) : Layout :=
  { start := startAddr
    instrSize := fun _ => 4
    instrSize_pos := fun _ => by decide }

def countArmInstrs : Program → Nat
  | [] => 0
  | .instr _ :: ds => 1 + countArmInstrs ds
  | _ :: ds => countArmInstrs ds

def mnemonicOf (d : Directive) : Option String :=
  match d with
  | .instr _ =>
    let txt := (Kraken.AArch64.Print.directive d).trimAsciiStart.toString
    let tok := (txt.splitOn " ").headD ""
    let tok := (tok.splitOn "\t").headD ""
    some tok
  | _ => none

def accessInsideAny (addr : BitVec 64) (w : MemWidth) (regions : List (UInt64 × Nat)) : Bool :=
  let start := addr.toNat
  let stop := start + w.bytes
  regions.any fun (base, len) =>
    base.toNat ≤ start && stop ≤ base.toNat + len

def fmtHex (x : UInt64) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

def parseU64Field (j : Json) (k : String) : Except String UInt64 := do
  let n ← j.getObjValAs? Nat k
  return UInt64.ofNat n

def sizedListEq (a b : List (Kraken.Sized Directive)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => decide (x.directive = y.directive) && x.size == y.size

def buildPcTable (exe : Executable) :
    Std.HashMap Int64 (List (Kraken.Sized Directive)) × Std.HashMap Kraken.Label Int64 × Std.HashSet String := Id.run do
  let mut pcMap : Std.HashMap Int64 (List (Kraken.Sized Directive)) := {}
  let mut labelMap : Std.HashMap Kraken.Label Int64 := {}
  let mut staticOps : Std.HashSet String := {}
  let mut curAddr : Int64 := exe.startAddr
  let mut pending : Array (Kraken.Sized Directive) := #[]
  for sd in exe.program do
    if let .label l := sd.directive then
      if !labelMap.contains l then
        labelMap := labelMap.insert l curAddr
    if let some m := mnemonicOf sd.directive then
      staticOps := staticOps.insert m
    pending := pending.push sd
    if sd.size > 0 then
      pcMap := pcMap.insert curAddr pending.toList
      curAddr := curAddr + Int64.ofNat sd.size
      pending := #[]
  return (pcMap, labelMap, staticOps)

def handleStepEffects (es : Effects) (undefSeed : UInt64)
    (readRegions : List (UInt64 × Nat)) (writeRegions : List (UInt64 × Nat)) :
    Except String MachineState :=
  go es
where
  go : Effects → Except String MachineState
    | .done st => .ok st
    | .unimplemented msg => .error s!"unimplemented: {msg}"
    | .unaligned_sp sp => .error s!"unaligned SP: {sp}"
    | .nonmem_load _ addr _ _ => .error s!"nonmem_load at {fmtHex (UInt64.ofBitVec addr)}"
    | .nonmem_store _ addr _ _ => .error s!"nonmem_store at {fmtHex (UInt64.ofBitVec addr)}"
    | .require_read_access addr w ok =>
      if accessInsideAny addr w readRegions then go (ok ())
      else .error s!"read access {fmtHex (UInt64.ofBitVec addr)} ({w.bytes} B) outside allowedRegions"
    | .require_write_access addr w ok =>
      if accessInsideAny addr w writeRegions then go (ok ())
      else .error s!"write access {fmtHex (UInt64.ofBitVec addr)} ({w.bytes} B) outside stack frame"
    | .require_exec_access _ ok => go (ok ())
    | @Effects.undefined _ t cont => go (cont (t.from_hash undefSeed))

def runOne (exe : Executable)
    (pcMap : Std.HashMap Int64 (List (Kraken.Sized Directive)))
    (labels : Labels) (tables : List (UInt64 × List UInt8))
    (pkBytes msgBytes sigBytes : Array UInt8) (expected : Bool)
    (verifiedPcs : Std.HashSet Int64) (seenOps : Std.HashSet String) :
    IO (Except String (Nat × Std.HashSet Int64 × Std.HashSet String)) := do
  let spAddr : UInt64 := 0x7fff00000000
  let pkAddr : UInt64 := 0x10000000
  let msgAddr : UInt64 := 0x10001000
  let sigAddr : UInt64 := 0x10002000
  let retAddrU64 : UInt64 := 0x12345678
  let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
  let stkLowU64 : UInt64 := spAddr - UInt64.ofNat SphincsAsm.Statement.Arm.sphincsStackSize

  let mut dmem : DataMem := ∅
  dmem := storeZeroRange dmem stkLowU64.toBitVec SphincsAsm.Statement.Arm.sphincsStackSize
  for (v, bytes) in tables do
    dmem := storeArr dmem v.toBitVec bytes.toArray
  dmem := storeArr dmem pkAddr.toBitVec pkBytes
  dmem := storeArr dmem msgAddr.toBitVec msgBytes
  dmem := storeArr dmem sigAddr.toBitVec sigBytes

  let initDmem := dmem
  let allowedRead : List (UInt64 × Nat) := [
    (stkLowU64, SphincsAsm.Statement.Arm.sphincsStackSize),
    (pkAddr, SphincsAsm.Statement.pkSize), (msgAddr, SphincsAsm.Statement.msgSize), (sigAddr, SphincsAsm.Statement.sigSize)
  ] ++ tables.map fun (v, bytes) => (v, bytes.length)
  let allowedWrite : List (UInt64 × Nat) := [(stkLowU64, SphincsAsm.Statement.Arm.sphincsStackSize)]

  let entryRegs : Reg64s := {
    SP := spAddr, X0 := pkAddr, X1 := msgAddr, X2 := sigAddr, X30 := retAddrU64,
    X19 := 0x1919191919191919, X20 := 0x2020202020202020, X21 := 0x2121212121212121,
    X22 := 0x2222222222222222, X23 := 0x2323232323232323, X24 := 0x2424242424242424,
    X25 := 0x2525252525252525, X26 := 0x2626262626262626, X27 := 0x2727272727272727,
    X28 := 0x2828282828282828, X29 := 0x2929292929292929
  }
  let entryPc := labels.label Sphincs.SphincsVerify.entryLabel
  let mut state : MachineState := ⟨{ regs := entryRegs, dmem := dmem }, entryPc⟩
  let mut vPcs := verifiedPcs
  let mut sOps := seenOps
  let mut steps : Nat := 0
  let maxSteps : Nat := 20000000

  while state.pc != retAddr do
    if steps ≥ maxSteps then
      return .error s!"exceeded maxSteps={maxSteps}"
    let some ds := pcMap[state.pc]?
      | return .error s!"no directives at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
    if !vPcs.contains state.pc then
      if !sizedListEq (exe.directivesAtAddress state.pc) ds then
        return .error s!"pcMap disagreed with Executable.directivesAtAddress at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
      vPcs := vPcs.insert state.pc
    for sd in ds do
      if let some m := mnemonicOf sd.directive then
        sOps := sOps.insert m
    let eff := @Directives.interp labels ds state.data state.pc (fun pc' s' => .done ⟨s', pc'⟩)
    match handleStepEffects eff 0 allowedRead allowedWrite with
    | .error e => return .error s!"step {steps} pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}: {e}"
    | .ok next =>
      state := next
      steps := steps + 1

  let wantX0 : UInt64 := if expected then 1 else 0
  if state.data.regs.X0 != wantX0 then
    return .error s!"X0={state.data.regs.X0}, expected {wantX0}"
  if state.data.regs.SP != spAddr then
    return .error s!"SP changed: {fmtHex state.data.regs.SP} != {fmtHex spAddr}"
  for r in [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] do
    if state.data.regs.getXReg r != entryRegs.getXReg r then
      return .error s!"callee-saved register changed"
  for (base, len) in allowedRead.tail! do
    for i in [0 : len] do
      let addr := base.toBitVec + BitVec.ofNat 64 i
      if state.data.dmem.get? addr != initDmem.get? addr then
        return .error s!"read-only byte modified at {fmtHex (UInt64.ofBitVec addr)}"
  return .ok (steps, vPcs, sOps)

/-- The vectors: the known answer and the cases of `known_answer_rejects.hex` (`fileRejects`).
A change to either file changes these counts. -/
def expectedValid : Nat := 1

def runAll (layoutPath cratesDir : String) (maxCases : Option Nat) (shard : Nat × Nat) :
    IO UInt32 := do
  let layoutJson ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutPath))
  let funcsJson ← IO.ofExcept (layoutJson.getObjVal? "funcs")
  let rodataJson ← IO.ofExcept (layoutJson.getObjVal? "rodata")

  let mut rawSecs : List (FlatSec Instr ConstExpr) := []
  for (sym, prog) in provedFns do
    let fobj ← IO.ofExcept (funcsJson.getObjVal? sym)
    let vaddr ← IO.ofExcept (parseU64Field fobj "vaddr")
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := prog, dirSizes := [], byteLen := countArmInstrs prog * 4 }]
  let mut tables : List (UInt64 × List UInt8) := []
  for (key, lbl, bytes) in rodataTables do
    let vaddr ← IO.ofExcept (parseU64Field rodataJson key)
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := [.label lbl, .byteArray ⟨bytes.toArray⟩], dirSizes := [], byteLen := bytes.length }]
    tables := tables ++ [(vaddr, bytes)]
  let sorted := sortByVaddr rawSecs
  let flatProg := flattenProg (.int64 0) sorted
  let exe : Executable := Kraken.Layout.apply (arm4Layout (flatStartAddr sorted)) flatProg
  let (pcMap, labelMap, staticOps) := buildPcTable exe
  let labels : Labels := { label := fun l => labelMap.getD l (-1) }
  let slowLabels := Executable.labels exe
  for l in provedFns.map (·.1) ++ rodataTables.map (·.2.1) do
    if labels.label l != slowLabels.label l then
      IO.eprintln s!"label mismatch for {l}"
      return 1

  let vectorDir : System.FilePath := cratesDir / "lean_sphincs" / "tests" / "lean_sphincs"
  let knownAnswerFile := vectorDir / "known_answer.hex"
  let rejectsFile := vectorDir / "known_answer_rejects.hex"

  let fail {α} (msg : String) : IO α := throw (IO.userError msg)
  let mut vectors : Array (String × Array UInt8 × Array UInt8 × Array UInt8 × Bool) := #[]
  for f in [knownAnswerFile, rejectsFile] do
    unless ← f.pathExists do fail s!"missing vector file: {f}"
  let kaLines := (← IO.FS.readFile knownAnswerFile).splitOn "\n" |>.filter (· ≠ "")
  let (some pk, some sig) := (kaLines[0]?.bind hexBytes, kaLines[1]?.bind hexBytes)
    | fail s!"malformed known_answer.hex: {knownAnswerFile}"
  let msg : Array UInt8 := (List.range SphincsAsm.Statement.msgSize).toArray.map fun i => UInt8.ofNat (7 * i + 3)
  vectors := vectors.push ("known_answer.hex", pk, msg, sig, true)
  for line in (← IO.FS.readFile rejectsFile).splitOn "\n" |>.filter (· ≠ "") do
    let [name, pkHex, msgHex, sigHex] := line.splitOn " "
      | fail s!"malformed line in {rejectsFile}"
    let (some pk, some msg, some sig) := (hexBytes pkHex, hexBytes msgHex, hexBytes sigHex)
      | fail s!"malformed hex in {name}"
    vectors := vectors.push (name, pk, msg, sig, false)
  for (name, pk, msg, sig, _) in vectors do
    if pk.size != SphincsAsm.Statement.pkSize || msg.size != SphincsAsm.Statement.msgSize || sig.size != SphincsAsm.Statement.sigSize then
      fail s!"{name}: input sizes {pk.size}, {msg.size}, {sig.size}: expected {SphincsAsm.Statement.pkSize}, {SphincsAsm.Statement.msgSize}, {SphincsAsm.Statement.sigSize}"
  let expectedVectors := expectedValid + fileRejects
  if maxCases.isNone && (vectors.size != expectedVectors) then
    fail s!"expected {expectedVectors} vectors, found {vectors.size}"

  let limit := maxCases.getD vectors.size
  let (shardIndex, shards) := shard
  let picked := (List.range (min limit vectors.size)).filter (· % shards == shardIndex)
  let mut verifiedPcs : Std.HashSet Int64 := {}
  let mut seenOps : Std.HashSet String := {}
  let mut passed : Nat := 0
  let mut failed : UInt32 := 0
  let mut totalSteps : Nat := 0

  for idx in picked do
    let (name, pk, msg, sig, exp) := vectors[idx]!
    match ← runOne exe pcMap labels tables pk msg sig exp verifiedPcs seenOps with
    | .ok (st, vp, so) =>
      verifiedPcs := vp
      seenOps := so
      totalSteps := totalSteps + st
      passed := passed + 1
      IO.println s!"{name}: X0={if exp then 1 else 0} steps={st} (ok)"
    | .error e =>
      IO.eprintln s!"{name}: FAIL ({e})"
      failed := failed + 1

  let missing := (staticOps.toList.filter (!seenOps.contains ·)).mergeSort (· < ·)
  IO.println s!"OK aarch64 Kraken step1: shard={shardIndex}/{shards} passed={passed}/{picked.length} total_steps={totalSteps} unique_pcs={verifiedPcs.size} opcodes={seenOps.size}/{staticOps.size} unexecuted={missing}"
  if passed == 0 || failed != 0 then return 1
  return 0

end RunElfArm

open RunElfArm in
public def main (args : List String) : IO UInt32 := do
  let mut layoutPath : Option String := none
  let mut cratesDir : String := "../../../crates"
  let mut maxCases : Option Nat := none
  let mut shard : Nat × Nat := (0, 1)
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    match arr[i]! with
    | "--layout" => layoutPath := arr[i + 1]?; i := i + 2
    | "--crates" => cratesDir := (arr[i + 1]?).getD "../../../crates"; i := i + 2
    | "--max-cases" =>
      if let some s := arr[i + 1]? then maxCases := s.toNat?
      i := i + 2
    | "--shard" =>
      match (arr[i + 1]?).map (·.splitOn "/") with
      | some [k, n] =>
        match k.toNat?, n.toNat? with
        | some k, some n =>
          if k < n then
            shard := (k, n)
          else
            IO.eprintln s!"--shard {k}/{n}: K must be below N"
            return 2
        | _, _ => IO.eprintln "--shard takes K/N"; return 2
      | _ => IO.eprintln "--shard takes K/N"; return 2
      i := i + 2
    | other =>
      IO.eprintln s!"unknown arg: {other}"
      return 2
  let some lp := layoutPath | do
    IO.eprintln "usage: run-elf-arm --layout FILE [--crates DIR] [--max-cases N] [--shard K/N]"
    return 2
  runAll lp cratesDir maxCases shard
