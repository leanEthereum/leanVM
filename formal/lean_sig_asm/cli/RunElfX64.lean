module

import Lean.Data.Json
import Kraken.X64.PrintATT
import Elf.ElfWitness
import Elf.X64.Basic
import NativeRustcX64.Rodata.Names
import NativeRustcX64.Code.Common.Memcpy
import NativeRustcX64.Code.Common.Memset
import NativeRustcX64.Code.Common.KeccakF
import NativeRustcX64.Code.Common.Update
import NativeRustcX64.Code.Common.Finalize
import NativeRustcX64.Code.Sphincs.SphincsVerify
import NativeRustcX64.Sphincs

/-!
# Concrete x86-64 Kraken `Host` Executor & Hardware Trace Verifier

Executes `NativeRustcX64.Sphincs` using Kraken's exact `Directives.interp` on the address-sorted
`Host` layout exported from a real linked Linux x86-64 ELF binary, checks dynamic memory
confinement on every read/write access, and optionally verifies 100% bit-for-bit `rip` + all 16
GPR agreement at every executed instruction against a raw `ptrace(PTRACE_SINGLESTEP)` hardware
trace (`--trace-bin`).
-/

namespace RunElfX64

open Lean NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.SphincsVerifier

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def hexBytes (s : String) : Except String (Array UInt8) := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then throw "odd hex length"
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  for i in [0 : cs.size / 2] do
    let some hi := hexDigit cs[2 * i]! | throw s!"bad hex char {cs[2 * i]!}"
    let some lo := hexDigit cs[2 * i + 1]! | throw s!"bad hex char {cs[2 * i + 1]!}"
    out := out.push (UInt8.ofNat (16 * hi + lo))
  return out

def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  let b (k : Nat) : UInt64 := (ba.get! (off + k)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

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

def storeU64LE (d : DataMem) (base : BitVec 64) (v : UInt64) : DataMem := Id.run do
  let mut m := d
  for i in [0 : 8] do
    m := m.insert (base + BitVec.ofNat 64 i) (v >>> (8 * i).toUInt64).toUInt8
  return m

def instrSizeArray (prog : Program) (sizes : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty prog.length
  let mut si := 0
  for d in prog do
    match d with
    | .instr _ =>
      let sz := if h : si < sizes.size then max 1 sizes[si] else 1
      si := si + 1
      out := out.push sz
    | _ =>
      out := out.push 1
  return out

@[instance_reducible]
def mkFlatLayout (startAddr : Int64) (dirSizes : Array Nat) : Layout :=
  { start := startAddr
    instrSize := fun i => if h : i < dirSizes.size then max 1 dirSizes[i] else 1
    instrSize_pos := fun i => by
      split
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _)
      · decide }

@[instance_reducible]
def mkSectionLayout (startAddr : UInt64) (prog : Program) (sizes : Array Nat) : Layout :=
  mkFlatLayout (Int64.ofBitVec startAddr.toBitVec) (instrSizeArray prog sizes)

def mnemonicOf (d : Directive) : Option String :=
  match d with
  | .instr _ =>
    let txt := (Kraken.X64.ATT.directive d).trimAsciiStart.toString
    let tok := (txt.splitOn " ").headD ""
    let tok := (tok.splitOn "\t").headD ""
    some tok
  | _ => none

def isNopSlice (ds : List (Kraken.Sized Directive)) : Bool :=
  ds.any fun sd =>
    match sd.directive with
    | .instr (.regular _ _ (.nop _)) => true
    | .instr (.regular _ _ (.nopalign _ _)) => true
    | _ => false

def inRangeU64 (a : UInt64) (base : UInt64) (len : Nat) : Bool :=
  let lo := base.toNat
  let hi := lo + len
  lo ≤ a.toNat && a.toNat < hi

def spanInsideAny (start stop : Nat) (regions : List (UInt64 × Nat)) : Bool :=
  regions.any fun (base, len) =>
    base.toNat ≤ start && stop ≤ base.toNat + len

def regsArray (r : Reg64s) : Array UInt64 :=
  #[r.rax, r.rbx, r.rcx, r.rdx, r.rsi, r.rdi, r.rbp, r.rsp,
    r.r8, r.r9, r.r10, r.r11, r.r12, r.r13, r.r14, r.r15]

def regNames : Array String :=
  #["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

def fmtHex (x : UInt64) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

def allFlagsMask : UInt64 :=
  0x001 ||| 0x004 ||| 0x010 ||| 0x040 ||| 0x080 ||| 0x400 ||| 0x800

def flagsToU64 (s : StatusFlags) (df : Bool) : UInt64 :=
  (if s.cf then 0x001 else 0) |||
  (if s.pf then 0x004 else 0) |||
  (if s.af then 0x010 else 0) |||
  (if s.zf then 0x040 else 0) |||
  (if s.sf then 0x080 else 0) |||
  (if df   then 0x400 else 0) |||
  (if s.of then 0x800 else 0)

def statusOfU64 (f : UInt64) : StatusFlags :=
  { cf := (f &&& 0x001) != 0
    pf := (f &&& 0x004) != 0
    af := (f &&& 0x010) != 0
    zf := (f &&& 0x040) != 0
    sf := (f &&& 0x080) != 0
    of := (f &&& 0x800) != 0 }

def dfOfU64 (f : UInt64) : Bool := (f &&& 0x400) != 0

def maskFlagBits (d : MachineData) (mask : UInt64) (setHigh : Bool) : MachineData :=
  let cur := flagsToU64 d.status d.df
  let next := if setHigh then cur ||| mask else cur &&& ~~~mask
  { d with status := statusOfU64 next, df := dfOfU64 next }

def popcountFlags (m : UInt64) : Nat :=
  (if (m &&& 0x001) != 0 then 1 else 0) +
  (if (m &&& 0x004) != 0 then 1 else 0) +
  (if (m &&& 0x010) != 0 then 1 else 0) +
  (if (m &&& 0x040) != 0 then 1 else 0) +
  (if (m &&& 0x080) != 0 then 1 else 0) +
  (if (m &&& 0x400) != 0 then 1 else 0) +
  (if (m &&& 0x800) != 0 then 1 else 0)

inductive FlagKind
  | keep
  | overwriteAll6
  | probe

def opFlagKind {w : Width} : Operation w → FlagKind
  | .mov _ _ | .movzx _ _ | .movsx _ _ | .lea _ _ | .push _ | .pop _
  | .not _ | .bswap _ | .mulx _ _ _
  | .jmp _ | .call _ | .ret | .jcc _ _ | .cmovcc _ _ _ | .setcc _ _
  | .nop _ | .nopalign _ _ => .keep
  | .add _ _ | .sub _ _ | .neg _ | .cmp _ _
  | .test _ _ | .and _ _ | .or _ _ | .xor _ _
  | .mul _ | .imul1 _ | .imul _ _ _ => .overwriteAll6
  | _ => .probe

def sliceFlagKind (ds : List (Kraken.Sized Directive)) : FlagKind :=
  ds.foldl (fun acc sd =>
    match sd.directive with
    | .instr (.regular _ _ op) =>
      match acc, opFlagKind op with
      | .keep, k => k
      | _, .keep => acc
      | _, _ => .probe
    | .instr _ => .probe
    | _ => acc) .keep

def compareHwRecord (ba : ByteArray) (hwIdx : Nat) (pc : UInt64) (r : Reg64s) (stepLabel : String) :
    Except String Unit := do
  let off := hwIdx * 136
  if off + 136 > ba.size then
    throw s!"{stepLabel}: hardware trace ended early at hwIdx={hwIdx} (expected pc={fmtHex pc})"
  let hwRip := readU64LE ba off
  if hwRip != pc then
    throw s!"{stepLabel}: rip mismatch at hwIdx={hwIdx}: kraken={fmtHex pc} hw={fmtHex hwRip}"
  let kr := regsArray r
  for i in [0 : 16] do
    let hwVal := readU64LE ba (off + 8 + 8 * i)
    if kr[i]! != hwVal then
      throw s!"{stepLabel}: {regNames[i]!} mismatch at pc={fmtHex pc} (hwIdx={hwIdx}): kraken={fmtHex kr[i]!} hw={fmtHex hwVal}"

def compareHwRecordWithFlags (ba : ByteArray) (hwIdx : Nat) (pc : UInt64) (d : MachineData)
    (definedMask : UInt64) (stepLabel : String) : Except String Unit := do
  let off := hwIdx * 144
  if off + 144 > ba.size then
    throw s!"{stepLabel}: hardware trace ended early at hwIdx={hwIdx} (expected pc={fmtHex pc})"
  let hwRip := readU64LE ba off
  if hwRip != pc then
    throw s!"{stepLabel}: rip mismatch at hwIdx={hwIdx}: kraken={fmtHex pc} hw={fmtHex hwRip}"
  let kr := regsArray d.regs
  for i in [0 : 16] do
    let hwVal := readU64LE ba (off + 8 + 8 * i)
    if kr[i]! != hwVal then
      throw s!"{stepLabel}: {regNames[i]!} mismatch at pc={fmtHex pc} (hwIdx={hwIdx}): kraken={fmtHex kr[i]!} hw={fmtHex hwVal}"
  let hwFlags := readU64LE ba (off + 136)
  let krFlags := flagsToU64 d.status d.df
  if (krFlags &&& definedMask) != (hwFlags &&& definedMask) then
    throw s!"{stepLabel}: rflags mismatch at pc={fmtHex pc} (hwIdx={hwIdx}): mask={fmtHex definedMask} kraken={fmtHex (krFlags &&& definedMask)} hw={fmtHex (hwFlags &&& definedMask)}"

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
    | .gp_unaligned addr w => .error s!"#GP unaligned {addr} width {w}"
    | .nonmem_load _ addr _ _ => .error s!"nonmem_load at {fmtHex (UInt64.ofBitVec addr)}"
    | .nonmem_store _ addr _ _ => .error s!"nonmem_store at {fmtHex (UInt64.ofBitVec addr)}"
    | .require_read_access span ok =>
      if spanInsideAny span.lower.val span.upper.val readRegions then
        go (ok ())
      else
        .error s!"read access [{span.lower.val}, {span.upper.val}) outside allowedRegions"
    | .require_write_access span ok =>
      if spanInsideAny span.lower.val span.upper.val writeRegions then
        go (ok ())
      else
        .error s!"write access [{span.lower.val}, {span.upper.val}) outside stack frame"
    | .require_exec_access _ ok => go (ok ())
    | @Effects.undefined _ t cont => go (cont (t.from_hash undefSeed))

def handleStepEffectsTrack (es : Effects) (undefSeed : UInt64)
    (readRegions : List (UInt64 × Nat)) (writeRegions : List (UInt64 × Nat)) :
    Except String (MachineState × Bool) :=
  go es false
where
  go : Effects → Bool → Except String (MachineState × Bool)
    | .done st, u => .ok (st, u)
    | .unimplemented msg, _ => .error s!"unimplemented: {msg}"
    | .gp_unaligned addr w, _ => .error s!"#GP unaligned {addr} width {w}"
    | .nonmem_load _ addr _ _, _ => .error s!"nonmem_load at {fmtHex (UInt64.ofBitVec addr)}"
    | .nonmem_store _ addr _ _, _ => .error s!"nonmem_store at {fmtHex (UInt64.ofBitVec addr)}"
    | .require_read_access span ok, u =>
      if spanInsideAny span.lower.val span.upper.val readRegions then
        go (ok ()) u
      else
        .error s!"read access [{span.lower.val}, {span.upper.val}) outside allowedRegions"
    | .require_write_access span ok, u =>
      if spanInsideAny span.lower.val span.upper.val writeRegions then
        go (ok ()) u
      else
        .error s!"write access [{span.lower.val}, {span.upper.val}) outside stack frame"
    | .require_exec_access _ ok, u => go (ok ()) u
    | @Effects.undefined _ t cont, _ => go (cont (t.from_hash undefSeed)) true

def effUndefFlags (eff : Effects) (readRegions : List (UInt64 × Nat))
    (writeRegions : List (UInt64 × Nat)) : Except String UInt64 := do
  let st0 ← handleStepEffects eff 0 readRegions writeRegions
  let st1 ← handleStepEffects eff 0xFFFFFFFFFFFFFFFF readRegions writeRegions
  return (flagsToU64 st0.data.status st0.data.df ^^^ flagsToU64 st1.data.status st1.data.df) &&& allFlagsMask

def run (layoutPath snapPath : String) (tracePath? : Option String) (traceWithFlags : Bool)
    (stackInitPath? stackExitPath? : Option String) (undefSeed : UInt64)
    (minUniquePcs : Nat := 0) : IO UInt32 := do
  let layoutJson ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutPath))
  let snapJson ← IO.ofExcept (Json.parse (← IO.FS.readFile snapPath))
  let funcsJson ← IO.ofExcept (layoutJson.getObjVal? "funcs")
  let rodataJson ← IO.ofExcept (layoutJson.getObjVal? "rodata")
  let gotJson ← IO.ofExcept (layoutJson.getObjVal? "got_slots")

  let fnSpecs : List (String × Program) := [
    ("memcpy", Common.Memcpy.code),
    ("memset", Common.Memset.code),
    ("sphincs_verify", Sphincs.SphincsVerify.code),
    ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", Common.KeccakF.code),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", Common.Update.code),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", Common.Finalize.code)
  ]

  let mut rawSecs : List (FlatSec Instr ConstExpr) := []
  let mut fnAddrs : Std.HashMap String UInt64 := {}
  for (sym, prog) in fnSpecs do
    let fobj ← IO.ofExcept (funcsJson.getObjVal? sym)
    let vaddr ← IO.ofExcept (parseU64Field fobj "vaddr")
    let sizes ← IO.ofExcept (fobj.getObjValAs? (Array Nat) "instr_sizes")
    fnAddrs := fnAddrs.insert sym vaddr
    let dirSzs := (instrSizeArray prog sizes).toList
    let byteLen := sizes.foldl (· + ·) 0
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := prog, dirSizes := dirSzs, byteLen := byteLen }]

  let rcVaddr ← IO.ofExcept (parseU64Field rodataJson "rc")
  let lhVaddr ← IO.ofExcept (parseU64Field rodataJson "lh")
  let gotMemcpy ← IO.ofExcept (parseU64Field gotJson "memcpy")
  let gotMemset ← IO.ofExcept (parseU64Field gotJson "memset")

  rawSecs := rawSecs ++ [
    { vaddr := rcVaddr.toNat, prog := [.label roundConstantsLabel, .byteArray ⟨rcBytes.toArray⟩], dirSizes := [1, 1], byteLen := rcBytes.length },
    { vaddr := lhVaddr.toNat, prog := [.label layerHeightsLabel, .byteArray ⟨SphincsVerifier.layerHeightsBytes.toArray⟩], dirSizes := [1, 1], byteLen := SphincsVerifier.layerHeightsBytes.length }
  ]

  let sorted := sortByVaddr rawSecs
  let flatProg := flattenProg (.int64 0) sorted
  let flatSizes := (flattenDirSizes sorted).toArray
  let exe : Executable := Kraken.Layout.apply (mkFlatLayout (flatStartAddr sorted) flatSizes) flatProg
  let (pcMap, labelMap, staticOps) := buildPcTable exe
  let mut flagKindMap : Std.HashMap Int64 FlagKind := {}
  for (pc, ds) in pcMap.toList do
    flagKindMap := flagKindMap.insert pc (sliceFlagKind ds)
  let gotSlotFn (l : Kraken.Label) : Int64 :=
    if l == "memcpy" then Int64.ofBitVec gotMemcpy.toBitVec
    else if l == "memset" then Int64.ofBitVec gotMemset.toBitVec
    else 0
  let labels : Labels := {
    label := fun l => labelMap.getD l (-1)
    gotSlot := gotSlotFn
  }

  -- Verify fast labelMap matches Executable.labels on all 6 entries + rodata.
  let slowLabels := Executable.labels exe gotSlotFn
  for l in [NativeRustcX64.Sphincs.SphincsVerify.entryLabel, "memcpy", "memset",
      roundConstantsLabel, layerHeightsLabel] do
    if labels.label l != slowLabels.label l then
      IO.eprintln s!"label mismatch for {l}"
      return 1

  let regsJson ← IO.ofExcept (snapJson.getObjVal? "regs_entry")
  let entryRegs : Reg64s := {
    rax := ← IO.ofExcept (parseU64Field regsJson "rax")
    rbx := ← IO.ofExcept (parseU64Field regsJson "rbx")
    rcx := ← IO.ofExcept (parseU64Field regsJson "rcx")
    rdx := ← IO.ofExcept (parseU64Field regsJson "rdx")
    rsi := ← IO.ofExcept (parseU64Field regsJson "rsi")
    rdi := ← IO.ofExcept (parseU64Field regsJson "rdi")
    rbp := ← IO.ofExcept (parseU64Field regsJson "rbp")
    rsp := ← IO.ofExcept (parseU64Field regsJson "rsp")
    r8  := ← IO.ofExcept (parseU64Field regsJson "r8")
    r9  := ← IO.ofExcept (parseU64Field regsJson "r9")
    r10 := ← IO.ofExcept (parseU64Field regsJson "r10")
    r11 := ← IO.ofExcept (parseU64Field regsJson "r11")
    r12 := ← IO.ofExcept (parseU64Field regsJson "r12")
    r13 := ← IO.ofExcept (parseU64Field regsJson "r13")
    r14 := ← IO.ofExcept (parseU64Field regsJson "r14")
    r15 := ← IO.ofExcept (parseU64Field regsJson "r15")
  }
  let entryFlagsU64 : UInt64 := match parseU64Field regsJson "eflags" with
    | .ok f => f
    | .error _ => 0
  let retAddrU64 ← IO.ofExcept (parseU64Field snapJson "ret_addr")
  let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
  let pkBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "pk_hex")))
  let msgBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "msg_hex")))
  let sigBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "sig_hex")))

  let stkLowU64 : UInt64 := entryRegs.rsp - UInt64.ofNat sphincsStackSize
  let mut dmem : DataMem := ∅
  match stackInitPath? with
  | some p =>
    let stkInit ← IO.FS.readBinFile p
    if stkInit.size != sphincsStackSize then
      IO.eprintln s!"stack-init-bin size {stkInit.size} != {sphincsStackSize}"
      return 1
    dmem := storeArr dmem stkLowU64.toBitVec stkInit.data
  | none =>
    dmem := storeZeroRange dmem stkLowU64.toBitVec sphincsStackSize
  dmem := storeU64LE dmem entryRegs.rsp.toBitVec retAddrU64
  dmem := storeArr dmem rcVaddr.toBitVec rcBytes.toArray
  dmem := storeArr dmem lhVaddr.toBitVec SphincsVerifier.layerHeightsBytes.toArray
  dmem := storeArr dmem entryRegs.rdi.toBitVec pkBytes
  dmem := storeArr dmem entryRegs.rsi.toBitVec msgBytes
  dmem := storeArr dmem entryRegs.rdx.toBitVec sigBytes
  dmem := storeU64LE dmem gotMemcpy.toBitVec fnAddrs["memcpy"]!
  dmem := storeU64LE dmem gotMemset.toBitVec fnAddrs["memset"]!

  let allowedRead : List (UInt64 × Nat) := [
    (stkLowU64, sphincsStackSize + 8),
    (entryRegs.rdi, 32),
    (entryRegs.rsi, 32),
    (entryRegs.rdx, 7740),
    (rcVaddr, 192),
    (lhVaddr, 24),
    (gotMemcpy, 8),
    (gotMemset, 8)
  ]
  let allowedWrite : List (UInt64 × Nat) := [(stkLowU64, sphincsStackSize)]

  let initDmem := dmem
  let entryPc := labels.label NativeRustcX64.Sphincs.SphincsVerify.entryLabel
  let mut state : MachineState := ⟨{
    regs := entryRegs
    status := statusOfU64 entryFlagsU64
    df := dfOfU64 entryFlagsU64
    dmem := dmem
  }, entryPc⟩
  let mut undefMask : UInt64 := 0
  let mut flagChecks : Nat := 0

  let recSize : Nat := if traceWithFlags then 144 else 136
  let traceBa? ← match tracePath? with
    | some p => pure (some (← IO.FS.readBinFile p))
    | none => pure none
  let numHwSteps : Nat := match traceBa? with
    | some ba => ba.size / recSize
    | none => 0
  let mut hwIdx : Nat := 0
  if let some ba := traceBa? then
    if ba.size % recSize != 0 then
      IO.eprintln s!"trace binary size {ba.size} is not a multiple of {recSize}"
      return 1
    if traceWithFlags then
      let defMask := allFlagsMask &&& ~~~undefMask
      IO.ofExcept (compareHwRecordWithFlags ba 0 (UInt64.ofBitVec state.pc.toBitVec) state.data defMask "entry")
      flagChecks := flagChecks + popcountFlags defMask
    else
      IO.ofExcept (compareHwRecord ba 0 (UInt64.ofBitVec state.pc.toBitVec) state.data.regs "entry")

  let mut verifiedPcs : Std.HashSet Int64 := {}
  let mut seenOps : Std.HashSet String := {}
  let mut steps : Nat := 0
  let mut nopMerged : Nat := 0
  let maxSteps : Nat := 5000000

  while state.pc != retAddr do
    if steps ≥ maxSteps then
      IO.eprintln s!"exceeded maxSteps={maxSteps} at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
      return 1
    let some ds := pcMap[state.pc]?
      | do IO.eprintln s!"no directives at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)} (step {steps})"; return 1
    if !verifiedPcs.contains state.pc then
      let slowDs := exe.directivesAtAddress state.pc
      if !sizedListEq slowDs ds then
        IO.eprintln s!"pcMap disagreed with Executable.directivesAtAddress at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
        return 1
      verifiedPcs := verifiedPcs.insert state.pc
    for sd in ds do
      if let some m := mnemonicOf sd.directive then
        seenOps := seenOps.insert m
    let curPcU64 := UInt64.ofBitVec state.pc.toBitVec
    let isNop := isNopSlice ds
    let eff := @Directives.interp labels ds state.data state.pc (fun pc' s' => .done ⟨s', pc'⟩)
    let (nextState, hadUndef) ← IO.ofExcept (handleStepEffectsTrack eff undefSeed allowedRead allowedWrite)
    let nextUndefMask : UInt64 ← if !traceWithFlags then pure 0 else
      match flagKindMap.getD state.pc .probe with
      | .keep =>
        if !hadUndef then pure undefMask
        else
          let stepU ← IO.ofExcept (effUndefFlags eff allowedRead allowedWrite)
          pure (undefMask ||| stepU)
      | .overwriteAll6 =>
        if !hadUndef then pure (undefMask &&& 0x400)
        else
          let stepU ← IO.ofExcept (effUndefFlags eff allowedRead allowedWrite)
          pure ((undefMask &&& 0x400) ||| stepU)
      | .probe =>
        if undefMask == 0 then
          if !hadUndef then pure 0
          else IO.ofExcept (effUndefFlags eff allowedRead allowedWrite)
        else
          let d0 := maskFlagBits state.data undefMask false
          let d1 := maskFlagBits state.data undefMask true
          let eff0 := @Directives.interp labels ds d0 state.pc (fun pc' s' => .done ⟨s', pc'⟩)
          let eff1 := @Directives.interp labels ds d1 state.pc (fun pc' s' => .done ⟨s', pc'⟩)
          let st0 ← IO.ofExcept (handleStepEffects eff0 0 allowedRead allowedWrite)
          let st1 ← IO.ofExcept (handleStepEffects eff1 0xFFFFFFFFFFFFFFFF allowedRead allowedWrite)
          pure ((flagsToU64 st0.data.status st0.data.df ^^^ flagsToU64 st1.data.status st1.data.df) &&& allFlagsMask)
    let nextPcU64 := UInt64.ofBitVec nextState.pc.toBitVec
    if let some ba := traceBa? then
      let defMask := allFlagsMask &&& ~~~nextUndefMask
      if isNop then
        hwIdx := hwIdx + 1
        let mut inner := 0
        while hwIdx < numHwSteps && readU64LE ba (hwIdx * recSize) != nextPcU64 do
          let midRip := readU64LE ba (hwIdx * recSize)
          if !(curPcU64 < midRip && midRip < nextPcU64) then
            IO.eprintln s!"nop step {steps}: hw rip {fmtHex midRip} outside ({fmtHex curPcU64}, {fmtHex nextPcU64})"
            return 1
          if traceWithFlags then
            IO.ofExcept (compareHwRecordWithFlags ba hwIdx midRip state.data defMask s!"nop-mid step {steps}")
            flagChecks := flagChecks + popcountFlags defMask
          else
            IO.ofExcept (compareHwRecord ba hwIdx midRip state.data.regs s!"nop-mid step {steps}")
          hwIdx := hwIdx + 1
          inner := inner + 1
        if inner > 0 then nopMerged := nopMerged + 1
        if traceWithFlags then
          IO.ofExcept (compareHwRecordWithFlags ba hwIdx nextPcU64 nextState.data defMask s!"nop-end step {steps}")
          flagChecks := flagChecks + popcountFlags defMask
        else
          IO.ofExcept (compareHwRecord ba hwIdx nextPcU64 nextState.data.regs s!"nop-end step {steps}")
      else
        hwIdx := hwIdx + 1
        if traceWithFlags then
          IO.ofExcept (compareHwRecordWithFlags ba hwIdx nextPcU64 nextState.data defMask s!"step {steps}")
          flagChecks := flagChecks + popcountFlags defMask
        else
          IO.ofExcept (compareHwRecord ba hwIdx nextPcU64 nextState.data.regs s!"step {steps}")
    state := nextState
    undefMask := nextUndefMask
    steps := steps + 1

  if let some _ := traceBa? then
    if hwIdx + 1 != numHwSteps then
      IO.eprintln s!"hardware trace has trailing steps: consumed {hwIdx + 1} of {numHwSteps}"
      return 1

  -- Check postconditions (ABI stack, callee-saved regs, non-stack memory framing).
  if state.data.regs.rsp != entryRegs.rsp + 8 then
    IO.eprintln s!"final rsp mismatch: got {fmtHex state.data.regs.rsp}, expected {fmtHex (entryRegs.rsp + 8)}"
    return 1
  if state.data.regs.rbx != entryRegs.rbx || state.data.regs.rbp != entryRegs.rbp ||
     state.data.regs.r12 != entryRegs.r12 || state.data.regs.r13 != entryRegs.r13 ||
     state.data.regs.r14 != entryRegs.r14 || state.data.regs.r15 != entryRegs.r15 then
    IO.eprintln "callee-saved register modified"
    return 1
  for (base, len) in allowedRead.tail! do
    for i in [0 : len] do
      let addr := base.toBitVec + BitVec.ofNat 64 i
      if state.data.dmem.get? addr != initDmem.get? addr then
        IO.eprintln s!"read-only byte modified at {fmtHex (UInt64.ofBitVec addr)}"
        return 1
  for i in [0 : 8] do
    let addr := entryRegs.rsp.toBitVec + BitVec.ofNat 64 i
    if state.data.dmem.get? addr != initDmem.get? addr then
      IO.eprintln s!"return address byte modified at {fmtHex (UInt64.ofBitVec addr)}"
      return 1

  let mut stackBytesDiffed : Nat := 0
  if let some p := stackExitPath? then
    let hwStk ← IO.FS.readBinFile p
    if hwStk.size != sphincsStackSize then
      IO.eprintln s!"stack-exit-bin size {hwStk.size} != {sphincsStackSize}"
      return 1
    for i in [0 : sphincsStackSize] do
      let addr := stkLowU64.toBitVec + BitVec.ofNat 64 i
      let krByte := (state.data.dmem.get? addr).getD 0
      let hwByte := hwStk.get! i
      if krByte != hwByte then
        IO.eprintln s!"final stack byte mismatch at offset +{i} ({fmtHex (UInt64.ofBitVec addr)}): kraken={krByte} hw={hwByte}"
        return 1
    stackBytesDiffed := sphincsStackSize

  let missing := (staticOps.toList.filter (!seenOps.contains ·)).mergeSort (· < ·)
  if verifiedPcs.size < minUniquePcs then
    IO.eprintln s!"unique_pcs={verifiedPcs.size} below required --min-unique-pcs={minUniquePcs}"
    return 1
  IO.println s!"OK x86_64 Kraken step1: steps={steps} hw_steps={if traceBa?.isSome then hwIdx + 1 else 0} merged_nops={nopMerged} unique_pcs={verifiedPcs.size} rax={state.data.regs.rax} opcodes={seenOps.size}/{staticOps.size} flag_checks={flagChecks} stack_bytes_diffed={stackBytesDiffed} unexecuted={missing}"
  return 0

def runCalleeBatch (layoutPath batchPath : String) (undefSeed : UInt64) : IO UInt32 := do
  let layoutJson ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutPath))
  let batchJson ← IO.ofExcept (Json.parse (← IO.FS.readFile batchPath))
  let funcsJson ← IO.ofExcept (layoutJson.getObjVal? "funcs")
  let rodataJson ← IO.ofExcept (layoutJson.getObjVal? "rodata")
  let gotJson ← IO.ofExcept (layoutJson.getObjVal? "got_slots")

  let fnSpecs : List (String × Program) := [
    ("memcpy", Common.Memcpy.code),
    ("memset", Common.Memset.code),
    ("sphincs_verify", Sphincs.SphincsVerify.code),
    ("_RNvCsndc0WgnAaH_9keccak2568keccak_f", Common.KeccakF.code),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update", Common.Update.code),
    ("_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize", Common.Finalize.code)
  ]

  let mut rawSecs : List (FlatSec Instr ConstExpr) := []
  let mut fnAddrs : Std.HashMap String UInt64 := {}
  let mut fnStaticPcs : Std.HashMap String (Std.HashSet Int64) := {}
  for (sym, prog) in fnSpecs do
    let fobj ← IO.ofExcept (funcsJson.getObjVal? sym)
    let vaddr ← IO.ofExcept (parseU64Field fobj "vaddr")
    let sizes ← IO.ofExcept (fobj.getObjValAs? (Array Nat) "instr_sizes")
    fnAddrs := fnAddrs.insert sym vaddr
    let dirSzs := (instrSizeArray prog sizes).toList
    let byteLen := sizes.foldl (· + ·) 0
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := prog, dirSizes := dirSzs, byteLen := byteLen }]
    let sec : Executable := Kraken.Layout.apply (mkSectionLayout vaddr prog sizes) prog
    let mut cur : Int64 := sec.startAddr
    let mut pcs : Std.HashSet Int64 := {}
    for sd in sec.program do
      if sd.size > 0 then
        pcs := pcs.insert cur
        cur := cur + Int64.ofNat sd.size
    fnStaticPcs := fnStaticPcs.insert sym pcs

  let rcVaddr ← IO.ofExcept (parseU64Field rodataJson "rc")
  let lhVaddr ← IO.ofExcept (parseU64Field rodataJson "lh")
  let gotMemcpy ← IO.ofExcept (parseU64Field gotJson "memcpy")
  let gotMemset ← IO.ofExcept (parseU64Field gotJson "memset")

  rawSecs := rawSecs ++ [
    { vaddr := rcVaddr.toNat, prog := [.label roundConstantsLabel, .byteArray ⟨rcBytes.toArray⟩], dirSizes := [1, 1], byteLen := rcBytes.length },
    { vaddr := lhVaddr.toNat, prog := [.label layerHeightsLabel, .byteArray ⟨SphincsVerifier.layerHeightsBytes.toArray⟩], dirSizes := [1, 1], byteLen := SphincsVerifier.layerHeightsBytes.length }
  ]

  let sorted := sortByVaddr rawSecs
  let flatProg := flattenProg (.int64 0) sorted
  let flatSizes := (flattenDirSizes sorted).toArray
  let exe : Executable := Kraken.Layout.apply (mkFlatLayout (flatStartAddr sorted) flatSizes) flatProg
  let (pcMap, labelMap, _) := buildPcTable exe
  let gotSlotFn (l : Kraken.Label) : Int64 :=
    if l == "memcpy" then Int64.ofBitVec gotMemcpy.toBitVec
    else if l == "memset" then Int64.ofBitVec gotMemset.toBitVec
    else 0
  let labels : Labels := {
    label := fun l => labelMap.getD l (-1)
    gotSlot := gotSlotFn
  }

  let casesArr ← IO.ofExcept (batchJson.getArr?)
  let mut totalSteps : Nat := 0
  let mut totalHwSteps : Nat := 0
  let mut visitedPcs : Std.HashSet Int64 := {}

  for idx in [0 : casesArr.size] do
    let c := casesArr[idx]!
    let caseName ← IO.ofExcept (c.getObjValAs? String "name")
    let callee ← IO.ofExcept (c.getObjValAs? String "callee")
    let tracePath ← IO.ofExcept (c.getObjValAs? String "trace_bin")
    let stackSize : Nat := match callee with
      | "memcpy" => 0
      | "memset" => 0
      | "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update" => updateStack
      | "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize" => finalizeStack
      | "_RNvCsndc0WgnAaH_9keccak2568keccak_f" => keccakFStack
      | _ => 0

    let regsJson ← IO.ofExcept (c.getObjVal? "regs_entry")
    let entryRegs : Reg64s := {
      rax := ← IO.ofExcept (parseU64Field regsJson "rax")
      rbx := ← IO.ofExcept (parseU64Field regsJson "rbx")
      rcx := ← IO.ofExcept (parseU64Field regsJson "rcx")
      rdx := ← IO.ofExcept (parseU64Field regsJson "rdx")
      rsi := ← IO.ofExcept (parseU64Field regsJson "rsi")
      rdi := ← IO.ofExcept (parseU64Field regsJson "rdi")
      rbp := ← IO.ofExcept (parseU64Field regsJson "rbp")
      rsp := ← IO.ofExcept (parseU64Field regsJson "rsp")
      r8  := ← IO.ofExcept (parseU64Field regsJson "r8")
      r9  := ← IO.ofExcept (parseU64Field regsJson "r9")
      r10 := ← IO.ofExcept (parseU64Field regsJson "r10")
      r11 := ← IO.ofExcept (parseU64Field regsJson "r11")
      r12 := ← IO.ofExcept (parseU64Field regsJson "r12")
      r13 := ← IO.ofExcept (parseU64Field regsJson "r13")
      r14 := ← IO.ofExcept (parseU64Field regsJson "r14")
      r15 := ← IO.ofExcept (parseU64Field regsJson "r15")
    }
    let retAddrU64 ← IO.ofExcept (parseU64Field c "ret_addr")
    let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
    let stkLowU64 : UInt64 := entryRegs.rsp - UInt64.ofNat stackSize

    let mut dmem : DataMem := ∅
    if stackSize > 0 then
      dmem := storeZeroRange dmem stkLowU64.toBitVec stackSize
    dmem := storeU64LE dmem entryRegs.rsp.toBitVec retAddrU64
    dmem := storeArr dmem rcVaddr.toBitVec rcBytes.toArray
    dmem := storeArr dmem lhVaddr.toBitVec SphincsVerifier.layerHeightsBytes.toArray
    dmem := storeU64LE dmem gotMemcpy.toBitVec fnAddrs["memcpy"]!
    dmem := storeU64LE dmem gotMemset.toBitVec fnAddrs["memset"]!

    let mut allowedRead : List (UInt64 × Nat) := [
      (stkLowU64, stackSize + 8),
      (rcVaddr, 192),
      (lhVaddr, 24),
      (gotMemcpy, 8),
      (gotMemset, 8)
    ]
    let mut allowedWrite : List (UInt64 × Nat) := if stackSize > 0 then [(stkLowU64, stackSize)] else []
    let mut roCheck : List (UInt64 × Nat) := [(rcVaddr, 192), (lhVaddr, 24), (gotMemcpy, 8), (gotMemset, 8)]

    let memInit ← IO.ofExcept ((← IO.ofExcept (c.getObjVal? "mem_init")).getArr?)
    for mobj in memInit do
      let addr ← IO.ofExcept (parseU64Field mobj "addr")
      let bs ← IO.ofExcept (hexBytes (← IO.ofExcept (mobj.getObjValAs? String "hex")))
      let writable ← IO.ofExcept (mobj.getObjValAs? Bool "writable")
      dmem := storeArr dmem addr.toBitVec bs
      allowedRead := allowedRead ++ [(addr, bs.size)]
      if writable then
        allowedWrite := allowedWrite ++ [(addr, bs.size)]
      else
        roCheck := roCheck ++ [(addr, bs.size)]

    let initDmem := dmem
    let some entryU64 := fnAddrs[callee]?
      | do IO.eprintln s!"unknown callee {callee}"; return 1
    let entryPc : Int64 := Int64.ofBitVec entryU64.toBitVec
    let mut state : MachineState := ⟨{ regs := entryRegs, dmem := dmem }, entryPc⟩

    let ba ← IO.FS.readBinFile tracePath
    if ba.size % 136 != 0 then
      IO.eprintln s!"{caseName}: trace binary size {ba.size} not multiple of 136"
      return 1
    let numHwSteps := ba.size / 136
    IO.ofExcept (compareHwRecord ba 0 (UInt64.ofBitVec state.pc.toBitVec) state.data.regs s!"{caseName}:entry")

    let mut hwIdx : Nat := 0
    let mut steps : Nat := 0
    let maxSteps : Nat := 200000
    while state.pc != retAddr do
      if steps ≥ maxSteps then
        IO.eprintln s!"{caseName}: exceeded maxSteps"
        return 1
      let some ds := pcMap[state.pc]?
        | do IO.eprintln s!"{caseName}: no directives at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"; return 1
      visitedPcs := visitedPcs.insert state.pc
      let curPcU64 := UInt64.ofBitVec state.pc.toBitVec
      let isNop := isNopSlice ds
      let eff := @Directives.interp labels ds state.data state.pc (fun pc' s' => .done ⟨s', pc'⟩)
      let nextState ← IO.ofExcept (handleStepEffects eff undefSeed allowedRead allowedWrite)
      let nextPcU64 := UInt64.ofBitVec nextState.pc.toBitVec
      if isNop then
        hwIdx := hwIdx + 1
        while hwIdx < numHwSteps && readU64LE ba (hwIdx * 136) != nextPcU64 do
          let midRip := readU64LE ba (hwIdx * 136)
          if !(curPcU64 < midRip && midRip < nextPcU64) then
            IO.eprintln s!"{caseName}: nop hw rip {fmtHex midRip} outside ({fmtHex curPcU64}, {fmtHex nextPcU64})"
            return 1
          IO.ofExcept (compareHwRecord ba hwIdx midRip state.data.regs s!"{caseName}:nop-mid {steps}")
          hwIdx := hwIdx + 1
        IO.ofExcept (compareHwRecord ba hwIdx nextPcU64 nextState.data.regs s!"{caseName}:nop-end {steps}")
      else
        hwIdx := hwIdx + 1
        IO.ofExcept (compareHwRecord ba hwIdx nextPcU64 nextState.data.regs s!"{caseName}:step {steps}")
      state := nextState
      steps := steps + 1

    if hwIdx + 1 != numHwSteps then
      IO.eprintln s!"{caseName}: trailing hw steps ({hwIdx + 1} of {numHwSteps})"
      return 1
    if state.data.regs.rsp != entryRegs.rsp + 8 then
      IO.eprintln s!"{caseName}: final rsp mismatch"
      return 1
    if state.data.regs.rbx != entryRegs.rbx || state.data.regs.rbp != entryRegs.rbp ||
       state.data.regs.r12 != entryRegs.r12 || state.data.regs.r13 != entryRegs.r13 ||
       state.data.regs.r14 != entryRegs.r14 || state.data.regs.r15 != entryRegs.r15 then
      IO.eprintln s!"{caseName}: callee-saved register modified"
      return 1
    for (base, len) in roCheck do
      for k in [0 : len] do
        let addr := base.toBitVec + BitVec.ofNat 64 k
        if state.data.dmem.get? addr != initDmem.get? addr then
          IO.eprintln s!"{caseName}: read-only byte modified at {fmtHex (UInt64.ofBitVec addr)}"
          return 1
    let memExpect ← IO.ofExcept ((← IO.ofExcept (c.getObjVal? "mem_expect")).getArr?)
    for eobj in memExpect do
      let addr ← IO.ofExcept (parseU64Field eobj "addr")
      let bs ← IO.ofExcept (hexBytes (← IO.ofExcept (eobj.getObjValAs? String "hex")))
      for k in [0 : bs.size] do
        let a := addr.toBitVec + BitVec.ofNat 64 k
        let got := (state.data.dmem.get? a).getD 0
        if got != bs[k]! then
          IO.eprintln s!"{caseName}: output byte mismatch at +{k}: kraken={got} hw={bs[k]!}"
          return 1
    totalSteps := totalSteps + steps
    totalHwSteps := totalHwSteps + hwIdx + 1

  let mut covParts : List String := []
  for (sym, _) in fnSpecs do
    if sym != "sphincs_verify" then
      let allPcs := fnStaticPcs.getD sym {}
      let mut hit := 0
      for pc in allPcs do
        if visitedPcs.contains pc then hit := hit + 1
      let shortName := match sym with
        | "_RNvCsndc0WgnAaH_9keccak2568keccak_f" => "keccak_f"
        | "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update" => "update"
        | "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher8finalize" => "finalize"
        | s => s
      covParts := covParts ++ [s!"{shortName}={hit}/{allPcs.size}"]
  IO.println s!"OK x86_64 callee cold-path diff: cases={casesArr.size} steps={totalSteps} hw_steps={totalHwSteps} pc_coverage=[{", ".intercalate covParts}]"
  return 0

end RunElfX64

open RunElfX64 in
public def main (args : List String) : IO UInt32 := do
  let mut layoutPath : Option String := none
  let mut snapPath : Option String := none
  let mut batchPath : Option String := none
  let mut tracePath : Option String := none
  let mut traceWithFlags : Bool := false
  let mut stackInitPath : Option String := none
  let mut stackExitPath : Option String := none
  let mut undefSeed : UInt64 := 0
  let mut minUniquePcs : Nat := 0
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    match arr[i]! with
    | "--layout" => layoutPath := arr[i + 1]?; i := i + 2
    | "--snapshot" => snapPath := arr[i + 1]?; i := i + 2
    | "--callee-batch" => batchPath := arr[i + 1]?; i := i + 2
    | "--trace-bin" => tracePath := arr[i + 1]?; i := i + 2
    | "--trace-with-flags" => traceWithFlags := true; i := i + 1
    | "--stack-init-bin" => stackInitPath := arr[i + 1]?; i := i + 2
    | "--stack-exit-bin" => stackExitPath := arr[i + 1]?; i := i + 2
    | "--undef-seed" =>
      if let some s := arr[i + 1]? then
        undefSeed := UInt64.ofNat (s.toNat?.getD 0)
      i := i + 2
    | "--min-unique-pcs" =>
      if let some s := arr[i + 1]? then
        minUniquePcs := s.toNat?.getD 0
      i := i + 2
    | other =>
      IO.eprintln s!"unknown arg: {other}"
      return 2
  let some lp := layoutPath | do IO.eprintln "usage: run-elf-x64 --layout FILE (--snapshot FILE [--trace-bin FILE] [--trace-with-flags] [--stack-init-bin FILE] [--stack-exit-bin FILE] [--min-unique-pcs N] | --callee-batch FILE) [--undef-seed N]"; return 2
  if let some bp := batchPath then
    return ← runCalleeBatch lp bp undefSeed
  let some sp := snapPath | do IO.eprintln "usage: run-elf-x64 --layout FILE (--snapshot FILE [--trace-bin FILE] [--trace-with-flags] [--stack-init-bin FILE] [--stack-exit-bin FILE] [--min-unique-pcs N] | --callee-batch FILE) [--undef-seed N]"; return 2
  run lp sp tracePath traceWithFlags stackInitPath stackExitPath undefSeed minUniquePcs
