module

import Lean.Data.Json
import Kraken.X64.PrintATT
import Bridge.Elf.ElfWitness
import Bridge.Elf.X64.Basic
import Bridge.NativeRustcX64.Rodata.Names
import Bridge.NativeRustcX64.Code.Common.Memcpy
import Bridge.NativeRustcX64.Code.Common.Memset
import Bridge.NativeRustcX64.Code.Common.KeccakF
import Bridge.NativeRustcX64.Code.Common.Update
import Bridge.NativeRustcX64.Code.Common.Finalize
import Bridge.NativeRustcX64.Code.Common.Hash
import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
import Bridge.NativeRustcX64.Code.Sphincs.TreeFold
import NativeRustcX64.Spec.WotsLeaf
import NativeRustcX64.Spec.TreeFold
import Bridge.SphincsAsm.Statement.X64
import Bridge.NativeRustcX64.Code.Xmss.XmssVerify
import Bridge.XmssAsm.Statement.X64

open Kraken.X64 (Operation)

/-!
# Concrete x86-64 Kraken `Host` Executor & Hardware Trace Verifier

Executes the proved functions of one scheme (`--scheme sphincs`, the default: the nine of
`SphincsAsm.Statement.X64.verifyCodes`; `--scheme xmss`: the seven of `xmss_verify`) using Kraken's exact `Directives.interp` on the address-sorted
`Host` layout exported from a real linked Linux x86-64 ELF binary, checks dynamic memory
confinement on every read/write access, and optionally checks `rip`, all 16 GPRs and every status
flag that Kraken defines at every executed instruction against a raw `ptrace(PTRACE_SINGLESTEP)`
hardware trace (`--trace-bin`). `--callee-batch` runs the same check from the entry of each proved
callee, case by case.

The layout JSON gives each function's instruction sizes in address order, one for each
instruction, alignment and `nop` directive of the proved program (`sizedByLayout`). The ingested
programs leave out the alignment directives that pad zero bytes
(`rustc/asm/signatures-x86_64.aligns`), which have no site in the linked file, so the two lists
pair one to one; `loadLayout` fails if they do not (`instrSizesFit`).
-/

namespace RunElfX64

open Lean NativeRustc.ElfWitness NativeRustcX64

/-- What the executor runs for one scheme: the proved programs in the order of the layout's
sections, the `.rodata` tables as (key in the layout JSON, label, bytes), the entry, the proved
frame and the input sizes. -/
structure Scheme where
  fns : List (String × Program)
  tables : List (String × String × List UInt8)
  entry : String
  stackSize : Nat
  pkSize : Nat
  msgSize : Nat
  sigSize : Nat

def sphincs : Scheme where
  fns := [
    (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code),
    (Sphincs.SphincsVerify.entryLabel, Sphincs.SphincsVerify.code),
    (Common.KeccakF.entryLabel, Common.KeccakF.code),
    (Common.Update.entryLabel, Common.Update.code),
    (Common.Finalize.entryLabel, Common.Finalize.code),
    (Common.Hash.entryLabel, Common.Hash.code),
    (Sphincs.WotsLeaf.entryLabel, Sphincs.WotsLeaf.code),
    (Sphincs.TreeFold.entryLabel, Sphincs.TreeFold.code)]
  tables := [("rc", roundConstantsLabel, SphincsAsm.Statement.X64.roundConstsBytes)]
  entry := Sphincs.SphincsVerify.entryLabel
  stackSize := SphincsAsm.Statement.X64.sphincsStackSize
  pkSize := SphincsAsm.Statement.pkSize
  msgSize := SphincsAsm.Statement.msgSize
  sigSize := SphincsAsm.Statement.sigSize

def xmss : Scheme where
  fns := [
    (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code),
    (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
    (Common.KeccakF.entryLabel, Common.KeccakF.code),
    (Common.Update.entryLabel, Common.Update.code),
    (Common.Finalize.entryLabel, Common.Finalize.code),
    (Common.Hash.entryLabel, Common.Hash.code)]
  tables := [("rc", roundConstantsLabel, XmssAsm.Statement.X64.roundConstsBytes)]
  entry := Xmss.XmssVerify.entryLabel
  stackSize := XmssAsm.Statement.X64.xmssStackSize
  pkSize := XmssAsm.Statement.pkSize
  msgSize := XmssAsm.Statement.msgSize
  sigSize := XmssAsm.Statement.sigSize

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

/-- The sizes of the flat program's directives, by index: an instruction's, an alignment's and a
`nop`'s size are the directive's entry of `dirSizes`. -/
def mkFlatLayout (startAddr : Int64) (dirSizes : Array Nat) : Sizes :=
  let size := fun i => if h : i < dirSizes.size then max 1 dirSizes[i] else 1
  { start := startAddr
    instrSize := size
    instrSize_pos := fun i => by
      simp only [size]
      split
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _)
      · decide
    alignSize := size }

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
    | .instr (.regular _ _ .nop) | .align _ _ | .nop _ | .nops _ => true
    | _ => false

/-- The element width in bytes of the `rep movs` the slice `ds` holds, if it holds one. -/
def repMovsWidth (ds : List (Kraken.Sized Directive)) : Option Nat :=
  ds.findSome? fun sd =>
    match sd.directive with
    | .instr (.regular _ w (.movs true)) => some w.bytes
    | _ => none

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
  | .nop => .keep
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

/-- Size of one hardware trace record: `rip`, the 16 GPRs and `rflags`, each a little-endian
`u64` (the tracers in `run/diff_kraken_cpu.py` and `run/diff_callees_cpu.py`). -/
def recSize : Nat := 144

def compareHwRecord (ba : ByteArray) (hwIdx : Nat) (pc : UInt64) (d : MachineData)
    (definedMask : UInt64) (stepLabel : String) : Except String Unit := do
  let off := hwIdx * recSize
  if off + recSize > ba.size then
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
    | .nonmem_rmw _ addr _ _ _ => .error s!"nonmem_rmw at {fmtHex (UInt64.ofBitVec addr)}"
    | .divide_error => .error "#DE divide error"
    | .invalid_opcode => .error "#UD invalid opcode"
    | .unaligned_sp sp => .error s!"unaligned rsp {fmtHex (UInt64.ofBitVec sp)}"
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
    | @Kraken.Effects.undefined _ _ t cont => go (cont (t.from_hash undefSeed))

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
    | .nonmem_rmw _ addr _ _ _, _ => .error s!"nonmem_rmw at {fmtHex (UInt64.ofBitVec addr)}"
    | .divide_error, _ => .error "#DE divide error"
    | .invalid_opcode, _ => .error "#UD invalid opcode"
    | .unaligned_sp sp, _ => .error s!"unaligned rsp {fmtHex (UInt64.ofBitVec sp)}"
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
    | @Kraken.Effects.undefined _ _ t cont, _ => go (cont (t.from_hash undefSeed)) true

def effUndefFlags (eff : Effects) (readRegions : List (UInt64 × Nat))
    (writeRegions : List (UInt64 × Nat)) : Except String UInt64 := do
  let st0 ← handleStepEffects eff 0 readRegions writeRegions
  let st1 ← handleStepEffects eff 0xFFFFFFFFFFFFFFFF readRegions writeRegions
  return (flagsToU64 st0.data.status st0.data.df ^^^ flagsToU64 st1.data.status st1.data.df) &&& allFlagsMask

/-- The status-flag bits left undefined by the step `eff` of the slice `ds` at `pc` from `data`,
given the bits `undefMask` undefined before it. A bit is undefined when Kraken's two extreme
`Kraken.Effects.undefined` seeds disagree on it. -/
def stepUndefMask (labels : Kraken.Labels) (ds : List (Kraken.Sized Directive)) (data : MachineData)
    (pc : Int64) (kind : FlagKind) (eff : Effects) (hadUndef : Bool) (undefMask : UInt64)
    (readRegions writeRegions : List (UInt64 × Nat)) : Except String UInt64 := do
  match kind with
  | .keep =>
    if !hadUndef then return undefMask
    return undefMask ||| (← effUndefFlags eff readRegions writeRegions)
  | .overwriteAll6 =>
    if !hadUndef then return undefMask &&& 0x400
    return (undefMask &&& 0x400) ||| (← effUndefFlags eff readRegions writeRegions)
  | .probe =>
    if undefMask == 0 then
      if !hadUndef then return 0
      effUndefFlags eff readRegions writeRegions
    else
      -- Run the step from both extreme values of the bits undefined before it.
      let interp (d : MachineData) := @Directives.interp labels ds d pc (fun pc' s' => .done ⟨s', pc'⟩)
      let st0 ← handleStepEffects (interp (maskFlagBits data undefMask false)) 0 readRegions writeRegions
      let st1 ← handleStepEffects (interp (maskFlagBits data undefMask true)) 0xFFFFFFFFFFFFFFFF
        readRegions writeRegions
      return (flagsToU64 st0.data.status st0.data.df ^^^ flagsToU64 st1.data.status st1.data.df) &&& allFlagsMask

/-- Checks the hardware records of the Kraken step from `cur` to `next`, which follow record
`hwIdx`. One Kraken step over an alignment pad (`nopalign`) spans one hardware record for each
`nop` it holds: each must lie strictly between the two PCs and hold `cur`'s state. One Kraken step
over a `rep movs` of element width `repWidth` and count RCX spans the hardware's record of each
iteration: all but the last stay at the instruction, with RSI and RDI that many elements up and RCX
that many down. Returns the index of `next`'s record and the number of flag bits compared. -/
def checkHwStep (ba : ByteArray) (hwIdx : Nat) (isNop : Bool) (repWidth : Option Nat) (cur next : MachineState)
    (defMask : UInt64) (label : String) : Except String (Nat × Nat) := do
  let numHw := ba.size / recSize
  let curPc := UInt64.ofBitVec cur.pc.toBitVec
  let nextPc := UInt64.ofBitVec next.pc.toBitVec
  let mut idx := hwIdx + 1
  let mut checks := 0
  if isNop then
    while idx < numHw && readU64LE ba (idx * recSize) != nextPc do
      let midRip := readU64LE ba (idx * recSize)
      if !(curPc < midRip && midRip < nextPc) then
        throw s!"{label}: nop hw rip {fmtHex midRip} outside ({fmtHex curPc}, {fmtHex nextPc})"
      compareHwRecord ba idx midRip cur.data defMask s!"{label} (nop)"
      checks := checks + popcountFlags defMask
      idx := idx + 1
  if let some w := repWidth then
    let r := cur.data.regs
    for k in [1 : r.rcx.toNat] do
      let up := UInt64.ofNat (w * k)
      let mid := { cur.data with regs := { r with rsi := r.rsi + up, rdi := r.rdi + up, rcx := r.rcx - UInt64.ofNat k } }
      compareHwRecord ba idx curPc mid defMask s!"{label} (rep movs {k})"
      checks := checks + popcountFlags defMask
      idx := idx + 1
  compareHwRecord ba idx nextPc next.data defMask label
  return (idx, checks + popcountFlags defMask)

/-- A scheme's proved programs placed at the addresses of a layout JSON, with their labels and
its `.rodata` tables as (address, bytes). -/
structure Loaded where
  exe : Executable
  pcMap : Std.HashMap Int64 (List (Kraken.Sized Directive))
  flagKind : Std.HashMap Int64 FlagKind
  staticOps : Std.HashSet String
  labels : Kraken.Labels
  fnAddrs : Std.HashMap String UInt64
  tables : List (UInt64 × List UInt8)
  gotMemcpy : UInt64
  gotMemset : UInt64

def loadLayout (scheme : Scheme) (layoutPath : String) : IO Loaded := do
  let layoutJson ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutPath))
  let funcsJson ← IO.ofExcept (layoutJson.getObjVal? "funcs")
  let rodataJson ← IO.ofExcept (layoutJson.getObjVal? "rodata")
  let gotJson ← IO.ofExcept (layoutJson.getObjVal? "got_slots")

  let mut rawSecs : List (FlatSec Instr ConstExpr) := []
  let mut fnAddrs : Std.HashMap String UInt64 := {}
  for (sym, prog) in scheme.fns do
    let fobj ← IO.ofExcept (funcsJson.getObjVal? sym)
    let vaddr ← IO.ofExcept (parseU64Field fobj "vaddr")
    let sizes ← IO.ofExcept (fobj.getObjValAs? (Array Nat) "instr_sizes")
    if !instrSizesFit prog sizes.toList then
      throw (IO.userError s!"{sym}: the layout's {sizes.size} instruction sizes do not fit the proved program's {(prog.filter sizedByLayout).length} sized directives")
    fnAddrs := fnAddrs.insert sym vaddr
    let dirSzs := instrSizeList prog sizes.toList
    let byteLen := sizes.foldl (· + ·) 0
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := prog, dirSizes := dirSzs, byteLen := byteLen }]

  let mut tables : List (UInt64 × List UInt8) := []
  for (key, lbl, bytes) in scheme.tables do
    let vaddr ← IO.ofExcept (parseU64Field rodataJson key)
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := [.label lbl, .byteArray ⟨bytes.toArray⟩], dirSizes := [1, 1], byteLen := bytes.length }]
    tables := tables ++ [(vaddr, bytes)]
  let gotMemcpy ← IO.ofExcept (parseU64Field gotJson "memcpy")
  let gotMemset ← IO.ofExcept (parseU64Field gotJson "memset")
  -- Each GOT slot is its label `sym@GOTPCREL`, where Kraken resolves a `sym@GOTPCREL(%rip)`
  -- operand, and its 8-byte word, as `mkX64Host` places it.
  for (sym, vaddr) in [("memcpy", gotMemcpy), ("memset", gotMemset)] do
    rawSecs := rawSecs ++ [{ vaddr := vaddr.toNat, prog := [.label (gotLabel sym), .word 8 (.label sym)], dirSizes := [1, 1], byteLen := 8 }]

  let sorted := sortByVaddr rawSecs
  let flatProg := flattenProg (.int64 0) sorted
  let flatSizes := (flattenDirSizes sorted).toArray
  let exe : Executable := (mkFlatLayout (flatStartAddr sorted) flatSizes).apply flatProg
  let (pcMap, labelMap, staticOps) := buildPcTable exe
  let mut flagKind : Std.HashMap Int64 FlagKind := {}
  for (pc, ds) in pcMap.toList do
    flagKind := flagKind.insert pc (sliceFlagKind ds)
  let labels : Kraken.Labels := { label? := labelMap.get? }

  -- The fast label map must agree with `Executable.labels` on the entries, the rodata and the GOT slots.
  let slowLabels := Kraken.Executable.labels exe
  for l in [scheme.entry, Common.Memcpy.entryLabel, Common.Memset.entryLabel, gotLabel "memcpy", gotLabel "memset"] ++
      scheme.tables.map (·.2.1) do
    if labels.label? l != slowLabels.label? l then
      throw (IO.userError s!"label mismatch for {l}")
  return { exe, pcMap, flagKind, staticOps, labels, fnAddrs, tables, gotMemcpy, gotMemset }

/-- The rodata tables and the GOT slots of `memcpy` and `memset`, in memory. -/
def baseMem (h : Loaded) : DataMem := Id.run do
  let mut dmem : DataMem := ∅
  for (v, bytes) in h.tables do
    dmem := storeArr dmem v.toBitVec bytes.toArray
  dmem := storeU64LE dmem h.gotMemcpy.toBitVec h.fnAddrs[Common.Memcpy.entryLabel]!
  dmem := storeU64LE dmem h.gotMemset.toBitVec h.fnAddrs[Common.Memset.entryLabel]!
  return dmem

def parseRegs (regsJson : Json) : Except String Reg64s := do
  return {
    rax := ← parseU64Field regsJson "rax"
    rbx := ← parseU64Field regsJson "rbx"
    rcx := ← parseU64Field regsJson "rcx"
    rdx := ← parseU64Field regsJson "rdx"
    rsi := ← parseU64Field regsJson "rsi"
    rdi := ← parseU64Field regsJson "rdi"
    rbp := ← parseU64Field regsJson "rbp"
    rsp := ← parseU64Field regsJson "rsp"
    r8  := ← parseU64Field regsJson "r8"
    r9  := ← parseU64Field regsJson "r9"
    r10 := ← parseU64Field regsJson "r10"
    r11 := ← parseU64Field regsJson "r11"
    r12 := ← parseU64Field regsJson "r12"
    r13 := ← parseU64Field regsJson "r13"
    r14 := ← parseU64Field regsJson "r14"
    r15 := ← parseU64Field regsJson "r15"
  }

def calleeSavedEq (a b : Reg64s) : Bool :=
  a.rbx == b.rbx && a.rbp == b.rbp && a.r12 == b.r12 && a.r13 == b.r13 && a.r14 == b.r14 && a.r15 == b.r15

def run (scheme : Scheme) (layoutPath snapPath : String) (tracePath? : Option String)
    (stackInitPath? stackExitPath? : Option String) (undefSeed : UInt64) : IO UInt32 := do
  let h ← loadLayout scheme layoutPath
  let labels := h.labels
  let snapJson ← IO.ofExcept (Json.parse (← IO.FS.readFile snapPath))
  let regsJson ← IO.ofExcept (snapJson.getObjVal? "regs_entry")
  let entryRegs ← IO.ofExcept (parseRegs regsJson)
  let entryFlagsU64 ← IO.ofExcept (parseU64Field regsJson "eflags")
  let retAddrU64 ← IO.ofExcept (parseU64Field snapJson "ret_addr")
  let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
  let pkBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "pk_hex")))
  let msgBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "msg_hex")))
  let sigBytes ← IO.ofExcept (hexBytes (← IO.ofExcept (snapJson.getObjValAs? String "sig_hex")))

  let stkLowU64 : UInt64 := entryRegs.rsp - UInt64.ofNat scheme.stackSize
  let mut dmem : DataMem := baseMem h
  match stackInitPath? with
  | some p =>
    let stkInit ← IO.FS.readBinFile p
    if stkInit.size != scheme.stackSize then
      IO.eprintln s!"stack-init-bin size {stkInit.size} != {scheme.stackSize}"
      return 1
    dmem := storeArr dmem stkLowU64.toBitVec stkInit.data
  | none =>
    dmem := storeZeroRange dmem stkLowU64.toBitVec scheme.stackSize
  dmem := storeU64LE dmem entryRegs.rsp.toBitVec retAddrU64
  dmem := storeArr dmem entryRegs.rdi.toBitVec pkBytes
  dmem := storeArr dmem entryRegs.rsi.toBitVec msgBytes
  dmem := storeArr dmem entryRegs.rdx.toBitVec sigBytes

  let allowedRead : List (UInt64 × Nat) := [
    (stkLowU64, scheme.stackSize + 8),
    (entryRegs.rdi, scheme.pkSize),
    (entryRegs.rsi, scheme.msgSize),
    (entryRegs.rdx, scheme.sigSize)
  ] ++ h.tables.map (fun (v, bytes) => (v, bytes.length)) ++ [
    (h.gotMemcpy, 8),
    (h.gotMemset, 8)
  ]
  let allowedWrite : List (UInt64 × Nat) := [(stkLowU64, scheme.stackSize)]

  let initDmem := dmem
  let entryPc := @Kraken.label! labels scheme.entry
  let mut state : MachineState := ⟨{
    regs := entryRegs
    status := statusOfU64 entryFlagsU64
    df := dfOfU64 entryFlagsU64
    dmem := dmem
  }, entryPc⟩
  let mut undefMask : UInt64 := 0
  let mut flagChecks : Nat := 0

  let traceBa? ← match tracePath? with
    | some p => pure (some (← IO.FS.readBinFile p))
    | none => pure none
  let mut hwIdx : Nat := 0
  if let some ba := traceBa? then
    if ba.size % recSize != 0 then
      IO.eprintln s!"trace binary size {ba.size} is not a multiple of {recSize}"
      return 1
    IO.ofExcept (compareHwRecord ba 0 (UInt64.ofBitVec state.pc.toBitVec) state.data allFlagsMask "entry")
    flagChecks := flagChecks + popcountFlags allFlagsMask

  let mut verifiedPcs : Std.HashSet Int64 := {}
  let mut seenOps : Std.HashSet String := {}
  let mut steps : Nat := 0
  let mut nopMerged : Nat := 0
  let maxSteps : Nat := 20000000

  while state.pc != retAddr do
    if steps ≥ maxSteps then
      IO.eprintln s!"exceeded maxSteps={maxSteps} at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
      return 1
    let some ds := h.pcMap[state.pc]?
      | do IO.eprintln s!"no directives at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)} (step {steps})"; return 1
    if !verifiedPcs.contains state.pc then
      let slowDs := h.exe.directivesAtAddress state.pc
      if !sizedListEq slowDs ds then
        IO.eprintln s!"pcMap disagreed with Executable.directivesAtAddress at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"
        return 1
      verifiedPcs := verifiedPcs.insert state.pc
    for sd in ds do
      if let some m := mnemonicOf sd.directive then
        seenOps := seenOps.insert m
    let eff := @Directives.interp labels ds state.data state.pc (fun pc' s' => .done ⟨s', pc'⟩)
    let (nextState, hadUndef) ← IO.ofExcept (handleStepEffectsTrack eff undefSeed allowedRead allowedWrite)
    let nextUndefMask ← IO.ofExcept (stepUndefMask labels ds state.data state.pc
      (h.flagKind.getD state.pc .probe) eff hadUndef undefMask allowedRead allowedWrite)
    if let some ba := traceBa? then
      let (idx, checks) ← IO.ofExcept (checkHwStep ba hwIdx (isNopSlice ds) (repMovsWidth ds) state nextState
        (allFlagsMask &&& ~~~nextUndefMask) s!"step {steps}")
      if idx > hwIdx + 1 then nopMerged := nopMerged + 1
      hwIdx := idx
      flagChecks := flagChecks + checks
    state := nextState
    undefMask := nextUndefMask
    steps := steps + 1

  if let some ba := traceBa? then
    if hwIdx + 1 != ba.size / recSize then
      IO.eprintln s!"hardware trace has trailing steps: consumed {hwIdx + 1} of {ba.size / recSize}"
      return 1

  -- Check postconditions (ABI stack, callee-saved regs, non-stack memory framing).
  if state.data.regs.rsp != entryRegs.rsp + 8 then
    IO.eprintln s!"final rsp mismatch: got {fmtHex state.data.regs.rsp}, expected {fmtHex (entryRegs.rsp + 8)}"
    return 1
  if !calleeSavedEq state.data.regs entryRegs then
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
    if hwStk.size != scheme.stackSize then
      IO.eprintln s!"stack-exit-bin size {hwStk.size} != {scheme.stackSize}"
      return 1
    for i in [0 : scheme.stackSize] do
      let addr := stkLowU64.toBitVec + BitVec.ofNat 64 i
      let krByte := (state.data.dmem.get? addr).getD 0
      let hwByte := hwStk.get! i
      if krByte != hwByte then
        IO.eprintln s!"final stack byte mismatch at offset +{i} ({fmtHex (UInt64.ofBitVec addr)}): kraken={krByte} hw={hwByte}"
        return 1
    stackBytesDiffed := scheme.stackSize

  let missing := (h.staticOps.toList.filter (!seenOps.contains ·)).mergeSort (· < ·)
  IO.println s!"OK x86_64 Kraken step1: steps={steps} hw_steps={if traceBa?.isSome then hwIdx + 1 else 0} merged_nops={nopMerged} unique_pcs={verifiedPcs.size} rax={state.data.regs.rax} opcodes={seenOps.size}/{h.staticOps.size} flag_checks={flagChecks} stack_bytes_diffed={stackBytesDiffed} unexecuted={missing}"
  return 0

def runCalleeBatch (scheme : Scheme) (layoutPath batchPath : String) (undefSeed : UInt64) : IO UInt32 := do
  let h ← loadLayout scheme layoutPath
  let labels := h.labels
  let batchJson ← IO.ofExcept (Json.parse (← IO.FS.readFile batchPath))
  let casesArr ← IO.ofExcept (batchJson.getArr?)
  let mut totalSteps : Nat := 0
  let mut totalHwSteps : Nat := 0
  let mut flagChecks : Nat := 0

  for c in casesArr do
    let caseName ← IO.ofExcept (c.getObjValAs? String "name")
    let callee ← IO.ofExcept (c.getObjValAs? String "callee")
    let tracePath ← IO.ofExcept (c.getObjValAs? String "trace_bin")
    let stackSize : Nat :=
      if callee == Common.Update.entryLabel then updateStack
      else if callee == Common.Finalize.entryLabel then finalizeStack
      else if callee == Common.KeccakF.entryLabel then keccakFStack
      else if callee == Common.Hash.entryLabel then hashStack
      else if callee == Sphincs.WotsLeaf.entryLabel then wotsLeafStack
      else if callee == Sphincs.TreeFold.entryLabel then treeFoldStack
      else 0

    let regsJson ← IO.ofExcept (c.getObjVal? "regs_entry")
    let entryRegs ← IO.ofExcept (parseRegs regsJson)
    let entryFlagsU64 ← IO.ofExcept (parseU64Field regsJson "eflags")
    let retAddrU64 ← IO.ofExcept (parseU64Field c "ret_addr")
    let retAddr : Int64 := Int64.ofBitVec retAddrU64.toBitVec
    let stkLowU64 : UInt64 := entryRegs.rsp - UInt64.ofNat stackSize

    let mut dmem : DataMem := baseMem h
    if stackSize > 0 then
      dmem := storeZeroRange dmem stkLowU64.toBitVec stackSize
    dmem := storeU64LE dmem entryRegs.rsp.toBitVec retAddrU64

    let tableRegions : List (UInt64 × Nat) := h.tables.map fun (v, bytes) => (v, bytes.length)
    let mut allowedRead : List (UInt64 × Nat) :=
      [(stkLowU64, stackSize + 8)] ++ tableRegions ++ [(h.gotMemcpy, 8), (h.gotMemset, 8)]
    let mut allowedWrite : List (UInt64 × Nat) := if stackSize > 0 then [(stkLowU64, stackSize)] else []
    let mut roCheck : List (UInt64 × Nat) := tableRegions ++ [(h.gotMemcpy, 8), (h.gotMemset, 8)]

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
    let some entryU64 := h.fnAddrs[callee]?
      | do IO.eprintln s!"unknown callee {callee}"; return 1
    let entryPc : Int64 := Int64.ofBitVec entryU64.toBitVec
    let mut state : MachineState := ⟨{
      regs := entryRegs
      status := statusOfU64 entryFlagsU64
      df := dfOfU64 entryFlagsU64
      dmem := dmem
    }, entryPc⟩

    let ba ← IO.FS.readBinFile tracePath
    if ba.size % recSize != 0 then
      IO.eprintln s!"{caseName}: trace binary size {ba.size} not multiple of {recSize}"
      return 1
    IO.ofExcept (compareHwRecord ba 0 (UInt64.ofBitVec state.pc.toBitVec) state.data allFlagsMask s!"{caseName}:entry")
    flagChecks := flagChecks + popcountFlags allFlagsMask

    let mut undefMask : UInt64 := 0
    let mut hwIdx : Nat := 0
    let mut steps : Nat := 0
    let maxSteps : Nat := 200000
    while state.pc != retAddr do
      if steps ≥ maxSteps then
        IO.eprintln s!"{caseName}: exceeded maxSteps"
        return 1
      let some ds := h.pcMap[state.pc]?
        | do IO.eprintln s!"{caseName}: no directives at pc={fmtHex (UInt64.ofBitVec state.pc.toBitVec)}"; return 1
      let eff := @Directives.interp labels ds state.data state.pc (fun pc' s' => .done ⟨s', pc'⟩)
      let (nextState, hadUndef) ← IO.ofExcept (handleStepEffectsTrack eff undefSeed allowedRead allowedWrite)
      let nextUndefMask ← IO.ofExcept (stepUndefMask labels ds state.data state.pc
        (h.flagKind.getD state.pc .probe) eff hadUndef undefMask allowedRead allowedWrite)
      let (idx, checks) ← IO.ofExcept (checkHwStep ba hwIdx (isNopSlice ds) (repMovsWidth ds) state nextState
        (allFlagsMask &&& ~~~nextUndefMask) s!"{caseName}:step {steps}")
      hwIdx := idx
      flagChecks := flagChecks + checks
      state := nextState
      undefMask := nextUndefMask
      steps := steps + 1

    if hwIdx + 1 != ba.size / recSize then
      IO.eprintln s!"{caseName}: trailing hw steps ({hwIdx + 1} of {ba.size / recSize})"
      return 1
    if state.data.regs.rsp != entryRegs.rsp + 8 then
      IO.eprintln s!"{caseName}: final rsp mismatch"
      return 1
    if !calleeSavedEq state.data.regs entryRegs then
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

  IO.println s!"OK x86_64 callee cold-path diff: cases={casesArr.size} steps={totalSteps} hw_steps={totalHwSteps} flag_checks={flagChecks}"
  return 0

end RunElfX64

open RunElfX64 in
public def main (args : List String) : IO UInt32 := do
  let usage := "usage: run-elf-x64 [--scheme sphincs|xmss] --layout FILE (--snapshot FILE [--trace-bin FILE] [--stack-init-bin FILE] [--stack-exit-bin FILE] | --callee-batch FILE) [--undef-seed N]"
  let mut layoutPath : Option String := none
  let mut snapPath : Option String := none
  let mut batchPath : Option String := none
  let mut tracePath : Option String := none
  let mut stackInitPath : Option String := none
  let mut stackExitPath : Option String := none
  let mut undefSeed : UInt64 := 0
  let mut scheme : Scheme := sphincs
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    match arr[i]! with
    | "--scheme" =>
      match arr[i + 1]? with
      | some "sphincs" => scheme := sphincs
      | some "xmss" => scheme := xmss
      | _ => IO.eprintln s!"--scheme takes sphincs or xmss\n{usage}"; return 2
      i := i + 2
    | "--layout" => layoutPath := arr[i + 1]?; i := i + 2
    | "--snapshot" => snapPath := arr[i + 1]?; i := i + 2
    | "--callee-batch" => batchPath := arr[i + 1]?; i := i + 2
    | "--trace-bin" => tracePath := arr[i + 1]?; i := i + 2
    | "--stack-init-bin" => stackInitPath := arr[i + 1]?; i := i + 2
    | "--stack-exit-bin" => stackExitPath := arr[i + 1]?; i := i + 2
    | "--undef-seed" =>
      let some n := (arr[i + 1]?).bind String.toNat?
        | do IO.eprintln s!"--undef-seed needs a decimal number\n{usage}"; return 2
      undefSeed := UInt64.ofNat n
      i := i + 2
    | other =>
      IO.eprintln s!"unknown arg: {other}\n{usage}"
      return 2
  let some lp := layoutPath | do IO.eprintln usage; return 2
  if let some bp := batchPath then
    return ← runCalleeBatch scheme lp bp undefSeed
  let some sp := snapPath | do IO.eprintln usage; return 2
  run scheme lp sp tracePath stackInitPath stackExitPath undefSeed
