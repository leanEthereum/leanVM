module

import Lean.Data.Json
import Elf.ElfWitness
import Elf.Arm.Host
import Elf.Arm.Basic
import NativeRustcArm.Rodata.Names
import NativeRustcArm.Code.Common.Memcpy
import NativeRustcArm.Code.Common.Memset
import NativeRustcArm.Code.Common.KeccakF
import NativeRustcArm.Code.Common.Update
import NativeRustcArm.Code.Common.Finalize
import NativeRustcArm.Code.Common.Hash
import NativeRustcArm.Code.Sphincs.SphincsVerify
import NativeRustcArm.Code.Sphincs.WotsLeaf
import NativeRustcArm.Code.Sphincs.TreeFold
import SphincsAsm.Statement.Arm

/-!
# AArch64 Kraken `step1` trace for the emulator lockstep (`lockstep-arm`)

Runs the nine proved functions (`SphincsAsm.Statement.Arm.verifyCodes`) from `sphincs_verify`'s
entry with Kraken's `Directives.interp` (the step of `step1`) on the proved programs placed at the addresses of a layout JSON, and writes
the state after each step to standard output, for `run/lockstep_arm.py` to compare with an
emulator that runs the linked ELF's bytes.

Each record is 34 little-endian `u64`: the PC, `X0` to `X30`, `SP`, and `NZCV` (N = 8, Z = 4,
C = 2, V = 1). The first record is the entry state, the last the state at the return address. Then
come the bytes of the stack region, `[stackTop - stackRegion, stackTop)`, at return. The entry
state is fixed (`stackTop`, `inputBase`, `retAddr`, the callee-saved values), and the emulator
starts from the same one.
-/

namespace LockstepArm

open Lean NativeRustc.ElfWitness NativeRustcArm SphincsAsm.Statement SphincsAsm.Statement.Arm

def stackTop : UInt64 := 0x70000000
/-- Bytes below `stackTop` that hold `0xa5` at entry: more than the proved frame
(`sphincsStackSize`), so that a write below the frame would show in the final comparison. -/
def stackRegion : Nat := 0x10000
def pkAddr : UInt64 := 0x10000000
def msgAddr : UInt64 := 0x10001000
def sigAddr : UInt64 := 0x10002000
def retAddr : UInt64 := 0x12345000
/-- The entry value of `X19 + k`, for the callee-saved `X19` to `X29`. -/
def calleeSaved (k : Nat) : UInt64 := 0x1919191919191919 + UInt64.ofNat k

def storeArr (d : DataMem) (base : UInt64) (bs : ByteArray) : DataMem := Id.run do
  let mut m := d
  for i in [0 : bs.size] do
    m := m.insert (base.toBitVec + BitVec.ofNat 64 i) bs[i]!
  return m

@[instance_reducible]
def arm4Layout (startAddr : Int64) : Layout :=
  { start := startAddr, instrSize := fun _ => 4, instrSize_pos := fun _ => by decide }

def countArmInstrs : Program → Nat
  | [] => 0
  | .instr _ :: ds => 1 + countArmInstrs ds
  | _ :: ds => countArmInstrs ds

def accessInsideAny (addr : BitVec 64) (w : MemWidth) (regions : List (UInt64 × Nat)) : Bool :=
  regions.any fun (base, len) => base.toNat ≤ addr.toNat && addr.toNat + w.bytes ≤ base.toNat + len

def handleStepEffects (es : Effects) (readRegions writeRegions : List (UInt64 × Nat)) :
    Except String MachineState :=
  go es
where
  go : Effects → Except String MachineState
    | .done st => .ok st
    | .unimplemented msg => .error s!"unimplemented: {msg}"
    | .unaligned_sp sp => .error s!"unaligned SP: {sp}"
    | .nonmem_load _ addr _ _ => .error s!"nonmem_load at {addr}"
    | .nonmem_store _ addr _ _ => .error s!"nonmem_store at {addr}"
    | .require_read_access addr w ok =>
      if accessInsideAny addr w readRegions then go (ok ())
      else .error s!"read access {addr} ({w.bytes} B) outside the inputs, tables and frame"
    | .require_write_access addr w ok =>
      if accessInsideAny addr w writeRegions then go (ok ())
      else .error s!"write access {addr} ({w.bytes} B) outside the frame"
    | .require_exec_access _ ok => go (ok ())
    | @Effects.undefined _ t cont => go (cont (t.from_hash 0))

def pushU64 (out : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut o := out
  for i in [0 : 8] do
    o := o.push (v >>> (8 * i).toUInt64).toUInt8
  return o

def record (st : MachineState) : ByteArray := Id.run do
  let r := st.data.regs
  let f := st.data.status
  let nzcv : UInt64 := (if f.n then 8 else 0) + (if f.z then 4 else 0) + (if f.c then 2 else 0) +
    (if f.v then 1 else 0)
  let vals := [UInt64.ofBitVec st.pc.toBitVec, r.X0, r.X1, r.X2, r.X3, r.X4, r.X5, r.X6, r.X7, r.X8,
    r.X9, r.X10, r.X11, r.X12, r.X13, r.X14, r.X15, r.X16, r.X17, r.X18, r.X19, r.X20, r.X21, r.X22,
    r.X23, r.X24, r.X25, r.X26, r.X27, r.X28, r.X29, r.X30, r.SP, nzcv]
  return vals.foldl pushU64 (ByteArray.emptyWithCapacity 272)

def run (layoutPath pkPath msgPath sigPath : String) (expected : UInt64) : IO UInt32 := do
  let layoutJson ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutPath))
  let funcsJson ← IO.ofExcept (layoutJson.getObjVal? "funcs")
  let rodataJson ← IO.ofExcept (layoutJson.getObjVal? "rodata")
  let fnSpecs : List (String × Program) := [
    (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code),
    (Sphincs.SphincsVerify.entryLabel, Sphincs.SphincsVerify.code),
    (Common.KeccakF.entryLabel, Common.KeccakF.code),
    (Common.Update.entryLabel, Common.Update.code),
    (Common.Finalize.entryLabel, Common.Finalize.code),
    (Common.Hash.entryLabel, Common.Hash.code),
    (Sphincs.WotsLeaf.entryLabel, Sphincs.WotsLeaf.code),
    (Sphincs.TreeFold.entryLabel, Sphincs.TreeFold.code)
  ]
  let mut secs : List (FlatSec Instr ConstExpr) := []
  for (sym, prog) in fnSpecs do
    let v ← IO.ofExcept ((← IO.ofExcept (funcsJson.getObjVal? sym)).getObjValAs? Nat "vaddr")
    secs := secs ++ [{ vaddr := v, prog := prog, dirSizes := [], byteLen := countArmInstrs prog * 4 }]
  let rc ← IO.ofExcept (rodataJson.getObjValAs? Nat "rc")
  let one ← IO.ofExcept (rodataJson.getObjValAs? Nat "one")
  let frame ← IO.ofExcept (rodataJson.getObjValAs? Nat "frame")
  secs := secs ++ [
    { vaddr := rc, prog := [.label roundConstantsLabel, .byteArray ⟨roundConstsBytes.toArray⟩], dirSizes := [], byteLen := roundConstsBytes.length },
    { vaddr := one, prog := [.label oneByteLabel, .byteArray ⟨oneByteBytes.toArray⟩], dirSizes := [], byteLen := oneByteBytes.length },
    { vaddr := frame, prog := [.label frameLabel, .byteArray ⟨frameBytes.toArray⟩], dirSizes := [], byteLen := frameBytes.length }]
  let sorted := sortByVaddr secs
  let exe : Executable := Kraken.Layout.apply (arm4Layout (flatStartAddr sorted)) (flattenProg (.int64 0) sorted)
  let mut pcMap : Std.HashMap Int64 (List (Kraken.Sized Directive)) := {}
  let mut labelMap : Std.HashMap Kraken.Label Int64 := {}
  let mut cur := exe.startAddr
  let mut pend : Array (Kraken.Sized Directive) := #[]
  for sd in exe.program do
    if let .label l := sd.directive then
      if !labelMap.contains l then labelMap := labelMap.insert l cur
    pend := pend.push sd
    if sd.size > 0 then
      pcMap := pcMap.insert cur pend.toList
      cur := cur + Int64.ofNat sd.size
      pend := #[]
  let labels : Labels := { label := fun l => labelMap.getD l (-1) }
  let slowLabels := Executable.labels exe
  for l in [Sphincs.SphincsVerify.entryLabel, Common.Memcpy.entryLabel, Common.Memset.entryLabel,
      Common.Hash.entryLabel, Sphincs.WotsLeaf.entryLabel, Sphincs.TreeFold.entryLabel,
      roundConstantsLabel, oneByteLabel, frameLabel] do
    if labels.label l != slowLabels.label l then
      IO.eprintln s!"label mismatch for {l}"
      return 1

  let pk ← IO.FS.readBinFile pkPath
  let msg ← IO.FS.readBinFile msgPath
  let sig ← IO.FS.readBinFile sigPath
  if pk.size != pkSize || msg.size != msgSize || sig.size != sigSize then
    IO.eprintln s!"input sizes {pk.size}, {msg.size}, {sig.size}: expected {pkSize}, {msgSize}, {sigSize}"
    return 2
  let stackLow := stackTop - UInt64.ofNat stackRegion
  let mut d : DataMem := ∅
  d := storeArr d stackLow ⟨Array.replicate stackRegion 0xa5⟩
  d := storeArr d (UInt64.ofNat rc) ⟨roundConstsBytes.toArray⟩
  d := storeArr d (UInt64.ofNat one) ⟨oneByteBytes.toArray⟩
  d := storeArr d (UInt64.ofNat frame) ⟨frameBytes.toArray⟩
  d := storeArr d pkAddr pk
  d := storeArr d msgAddr msg
  d := storeArr d sigAddr sig
  let frameLow := stackTop - UInt64.ofNat sphincsStackSize
  let readRegions : List (UInt64 × Nat) := [(frameLow, sphincsStackSize), (pkAddr, pkSize), (msgAddr, msgSize),
    (sigAddr, sigSize), (UInt64.ofNat rc, roundConstsBytes.length), (UInt64.ofNat one, oneByteBytes.length),
    (UInt64.ofNat frame, frameBytes.length)]
  let writeRegions : List (UInt64 × Nat) := [(frameLow, sphincsStackSize)]
  let regs : Reg64s := {
    SP := stackTop, X0 := pkAddr, X1 := msgAddr, X2 := sigAddr, X30 := retAddr
    X19 := calleeSaved 0, X20 := calleeSaved 1, X21 := calleeSaved 2, X22 := calleeSaved 3
    X23 := calleeSaved 4, X24 := calleeSaved 5, X25 := calleeSaved 6, X26 := calleeSaved 7
    X27 := calleeSaved 8, X28 := calleeSaved 9, X29 := calleeSaved 10 }
  let entry : MachineState := ⟨{ regs := regs, dmem := d }, labels.label Sphincs.SphincsVerify.entryLabel⟩
  let out ← IO.getStdout
  let mut st := entry
  out.write (record st)
  let ret : Int64 := Int64.ofBitVec retAddr.toBitVec
  let maxSteps : Nat := 5000000
  let mut steps : Nat := 0
  while st.pc != ret do
    if steps ≥ maxSteps then
      IO.eprintln s!"exceeded {maxSteps} steps"
      return 1
    let some ds := pcMap[st.pc]?
      | do IO.eprintln s!"no instruction at pc={st.pc} (step {steps})"; return 1
    let eff := @Directives.interp labels ds st.data st.pc (fun pc' s' => .done ⟨s', pc'⟩)
    match handleStepEffects eff readRegions writeRegions with
    | .error e => IO.eprintln s!"step {steps} pc={st.pc}: {e}"; return 1
    | .ok next => st := next
    out.write (record st)
    steps := steps + 1
  let mut tail := ByteArray.emptyWithCapacity stackRegion
  for i in [0 : stackRegion] do
    tail := tail.push ((st.data.dmem.get? (stackLow.toBitVec + BitVec.ofNat 64 i)).getD 0)
  out.write tail
  out.flush
  let r := st.data.regs
  if r.X0 != expected then
    IO.eprintln s!"X0={r.X0}, expected {expected}"
    return 1
  if r.SP != stackTop then
    IO.eprintln s!"SP={r.SP} at return, expected {stackTop}"
    return 1
  for (reg, k) in [r.X19, r.X20, r.X21, r.X22, r.X23, r.X24, r.X25, r.X26, r.X27, r.X28, r.X29].zipIdx do
    if reg != calleeSaved k then
      IO.eprintln s!"callee-saved X{19 + k} changed"
      return 1
  IO.eprintln s!"kraken: steps={steps} X0={r.X0}"
  return 0

end LockstepArm

open LockstepArm in
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--layout", l, "--pk", pk, "--msg", msg, "--sig", sig, "--expect", e] =>
    match e with
    | "0" => run l pk msg sig 0
    | "1" => run l pk msg sig 1
    | _ => IO.eprintln "--expect takes 0 or 1"; return 2
  | _ =>
    IO.eprintln "usage: lockstep-arm --layout FILE --pk FILE --msg FILE --sig FILE --expect 0|1"
    return 2
