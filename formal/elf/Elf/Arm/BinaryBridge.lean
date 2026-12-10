module

public import Elf.Arm.Host
public import Elf.Arm.Basic
public import Elf.ElfWitness
public import Elf.Binary.Elf64
public import Elf.Binary.DecodeArm

/-!
# Linked-ELF layout bridge for AArch64

Connects raw linked AArch64 ELF bytes (`ByteArray`) to a concrete `NativeRustcArm.Host` instance
via the pure Lean ELF64 parser (`Elf.Binary.Elf64`), 32-bit scalar AArch64 decoder
(`Elf.Binary.DecodeArm`), and `Elf.ElfWitness` (address-sorted sections with `.word` gap fillers):

- `verifyArmElf`: pure, total validator checking ELF64 headers, disjoint `PT_LOAD` segments,
  non-executable `PT_GNU_STACK`, non-export of hidden symbols in `.dynsym`, `PF_X && !PF_W` code
  segments, 1-to-1 decoded instruction match for every function in `spec.codeFns`, `PF_R && !PF_W`
  read-only `.rodata` segments with exact byte-for-byte contents, section non-overlap and non-wrap
  (`flatSecsOk`), and global label uniqueness (`allDistinct`).
- `verifyArmElf_layout`: a layout theorem. From the structural part of an accepted layout
  (`ArmElfLayout.structuralOk`) it proves that the `Host` built by `mkArmHost` holds every code
  function at its address in the layout (`Placed`) and resolves every `.rodata` label to its
  address in the layout. It does not use the ELF bytes: the byte checks of `verifyArmElfBytes` are
  executable checks that no theorem uses.
- `checkLinkedElfArm`: self-discovering entry point that locates callees and `.rodata` addresses
  directly from `.symtab` and decoded `BL` / `ADRP`+`ADD`/`LDR` instructions, then checks the
  discovered layout with `verifyArmElf`.
-/

namespace NativeRustcArm.BinaryBridge

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustc.ElfWitness
open NativeRustcArm

@[expose] public section

/-- Specification of the AArch64 functions and `.rodata` tables to verify in a linked ELF. -/
structure ArmElfSpec where
  /-- Code functions `(symbolName, provedProgram)`. -/
  codeFns    : List (String × Program)
  /-- Read-only data tables `(label, expectedBytes)`. -/
  rodataSecs : List (Label × List UInt8)
  /-- Symbol names that must not be exported as defined entries in `.dynsym`. -/
  hiddenSyms : List String
  /-- Predicate for dead unreachable panic/message labels allowed to remain external. -/
  allowExt   : Label → Bool := fun _ => false

/-- Concrete virtual-address layout of an AArch64 ELF binary matching an `ArmElfSpec`. -/
structure ArmElfLayout where
  /-- Virtual address of each function in `spec.codeFns` (same order). -/
  codeAddrs   : List Nat
  /-- Virtual address of each table in `spec.rodataSecs` (same order). -/
  rodataAddrs : List Nat
  deriving Repr, BEq, DecidableEq

/-- Build a `FlatSec` for one AArch64 code function. -/
def armCodeFlatSec (vaddr : Nat) (prog : Program) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := prog
  dirSizes := []
  byteLen  := countArmInstrs prog * 4

/-- Build a `FlatSec` for one read-only data table `[.label lbl, .byteArray bs]`. -/
def armRodataFlatSec (lbl : Label) (bs : List UInt8) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl, .byteArray ⟨bs.toArray⟩]
  dirSizes := []
  byteLen  := bs.length

/-- Unsorted code and `.rodata` sections from `spec` and `lay`. -/
def ArmElfLayout.rawSections (spec : ArmElfSpec) (lay : ArmElfLayout) : List (FlatSec Instr ConstExpr) :=
  (spec.codeFns.zip lay.codeAddrs).map (fun (fn, va) => armCodeFlatSec va fn.2) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => armRodataFlatSec rd.1 rd.2 va)

/-- Address-sorted code and `.rodata` sections from `spec` and `lay`. -/
def ArmElfLayout.sortedSections (spec : ArmElfSpec) (lay : ArmElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSections spec)

/-- Single flattened Kraken `Program` with `.word` gap fillers between sorted sections. -/
def ArmElfLayout.flatProg (spec : ArmElfSpec) (lay : ArmElfLayout) : Program :=
  flattenProg (.int64 0) (lay.sortedSections spec)

/-- Single Kraken `Layout` over `lay.flatProg spec` (fixed 4-byte AArch64 instructions). -/
@[instance_reducible]
def ArmElfLayout.flatLayout (spec : ArmElfSpec) (lay : ArmElfLayout) : Layout where
  start := flatStartAddr (lay.sortedSections spec)
  instrSize := fun _ => 4
  instrSize_pos := fun _ => by decide

/-- Build the complete label-to-vaddr lookup table for `spec` and `lay`. -/
def ArmElfLayout.labelTable (spec : ArmElfSpec) (lay : ArmElfLayout) : List (Label × Nat) :=
  (spec.codeFns.zip lay.codeAddrs).flatMap (fun (fn, va) => armProgramLabels va fn.2) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => (rd.1, va))

/-- The functions of `spec` with their addresses in `lay`, as `ByteMachine.Loaded` takes them. -/
def ArmElfLayout.placedFns (spec : ArmElfSpec) (lay : ArmElfLayout) : List (Nat × Program) :=
  (spec.codeFns.zip lay.codeAddrs).map fun p => (p.2, p.1.2)

/-- Structural `Host` checks (section lengths, non-overlap/no-wrap, and global label uniqueness). -/
def ArmElfLayout.structuralOk (spec : ArmElfSpec) (lay : ArmElfLayout) : Bool :=
  let secs := lay.sortedSections spec
  let l := lay.flatLayout spec
  let prog := lay.flatProg spec
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- Check ELF bytes, segment permissions, decoded AArch64 instructions, and `.rodata` bytes. -/
def verifyArmElfBytes (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (allowAdrpRelax : Bool := false) : Except String Unit := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  if elf.ehdr.eMachine != EM_AARCH64 then
    throw s!"expected EM_AARCH64 (0xB7), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint AARCH64_PAGE_SIZE then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"
  let labels := lay.labelTable spec
  let lookup (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  for ((name, prog), vaddr) in spec.codeFns.zip lay.codeAddrs do
    let sz := countArmInstrs prog * 4
    if !elf.isExecNonWritable vaddr sz then
      throw s!"code section `{name}` at {hexNat vaddr} ({sz} B) is not PF_X && !PF_W"
    if !elf.noRelasInRange vaddr sz then
      throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr sz
      | throw s!"code section `{name}` at {hexNat vaddr} ({sz} B) not in any PT_LOAD segment"
    matchArmProgram slice vaddr prog lookup spec.allowExt allowAdrpRelax
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  pure ()

/-- Complete pure validator for a linked AArch64 ELF binary against `spec` and `lay`. -/
def verifyArmElf (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (allowAdrpRelax : Bool := false) : Except String Unit :=
  if !lay.structuralOk spec then
    .error "AArch64 ELF section bounds or label uniqueness check failed"
  else
    verifyArmElfBytes spec elfBytes lay allowAdrpRelax

/-- Helper: extract a single `(label, addend)` from an AArch64 `ConstExpr` if present. -/
def extractArmLabelAddend : ConstExpr → Option (Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 c) => some (l, c.toInt)
  | .sub (.label l) (.int64 c) => some (l, -c.toInt)
  | .pg_hi21 e => extractArmLabelAddend e
  | .lo12 e => extractArmLabelAddend e
  | _ => none

/-- Discover callee and `.rodata` addresses referenced from a decoded AArch64 function slice. -/
def scanArmRefs (slice : ByteArray) (vaddr : Nat) (prog : Program)
    (allowAdrpRelax : Bool := false) :
    Except String (List (String × Nat) × List (Label × Nat)) := do
  let rec go (off : Nat) (adrpPages : List (XReg × Nat))
      (calls : List (String × Nat)) (rodatas : List (Label × Nat)) :
      Program → Except String (List (String × Nat) × List (Label × Nat))
    | [] => pure (calls, rodatas)
    | .label _ :: ds => go off adrpPages calls rodatas ds
    | .instr expected1 :: .instr expected2 :: ds => do
      let some w1 := readU32LE slice off
        | throw s!"truncated AArch64 word during ref scan at {hexNat (vaddr + off)}"
      let dec1 ← decodeArmWord (vaddr + off) w1
      if allowAdrpRelax then
        match expected1, expected2, dec1 with
        | ⟨.W64, .ADRP (.low (.reg rd1) .W64) e1⟩,
          ⟨.W64, .ADD_e (.low (.reg rd2) .W64) (.low (.reg rn2) .W64) (.imm ⟨.lo12 e2, .S0⟩)⟩,
          ⟨.W64, .NOP⟩ =>
          if rd1 == rd2 && rd1 == rn2 && e1 == e2 then
            let some w2 := readU32LE slice (off + 4)
              | throw s!"truncated AArch64 word during ref scan at {hexNat (vaddr + off + 4)}"
            let dec2 ← decodeArmWord (vaddr + off + 4) w2
            match dec2 with
            | ⟨.W64, .ADR (.low (.reg rd3) .W64) (.int64 targetAddr)⟩ =>
              if rd3 == rd1 then
                let rodatas' := match extractArmLabelAddend e1 with
                  | some (lbl, addend) =>
                    let fullAddr := ((targetAddr.toBitVec.toNat : Int) - addend).toNat
                    (lbl, fullAddr) :: rodatas
                  | none => rodatas
                return ← go (off + 8) adrpPages calls rodatas' ds
            | _ => pure ()
        | _, _, _ => pure ()
      let mut adrpPages' := adrpPages
      let mut calls' := calls
      let mut rodatas' := rodatas
      match expected1, dec1 with
      | ⟨.W64, .BL (.label tgt)⟩, ⟨.W64, .BL (.int64 addr)⟩ =>
        calls' := (tgt, addr.toBitVec.toNat) :: calls'
      | ⟨.W64, .ADRP (.low (.reg rd) .W64) _⟩, ⟨.W64, .ADRP _ (.int64 page)⟩ =>
        adrpPages' := (rd, page.toBitVec.toNat) :: adrpPages'.filter (fun p => p.1 != rd)
      | ⟨.W64, .ADD_e _ (.low (.reg rn) .W64) (.imm ⟨e, .S0⟩)⟩,
        ⟨.W64, .ADD_e _ _ (.imm ⟨.int64 lo, .S0⟩)⟩ =>
        if let some (lbl, addend) := extractArmLabelAddend e then
          if let some (_, page) := adrpPages'.find? (fun p => p.1 == rn) then
            let fullAddr := ((page + lo.toBitVec.toNat : Int) - addend).toNat
            rodatas' := (lbl, fullAddr) :: rodatas'
      | ⟨w1, .LDR _ (.addr ⟨.low (.reg rn) .W64, .imm ⟨e, none⟩⟩)⟩,
        ⟨w2, .LDR _ (.addr ⟨_, .imm ⟨.int64 lo, none⟩⟩)⟩ =>
        if w1 == w2 then
          if let some (lbl, addend) := extractArmLabelAddend e then
            if let some (_, page) := adrpPages'.find? (fun p => p.1 == rn) then
              let fullAddr := ((page + lo.toBitVec.toNat : Int) - addend).toNat
              rodatas' := (lbl, fullAddr) :: rodatas'
      | _, _ => pure ()
      go (off + 4) adrpPages' calls' rodatas' (.instr expected2 :: ds)
    | .instr expected :: ds => do
      let some w32 := readU32LE slice off
        | throw s!"truncated AArch64 word during ref scan at {hexNat (vaddr + off)}"
      let decoded ← decodeArmWord (vaddr + off) w32
      let mut adrpPages' := adrpPages
      let mut calls' := calls
      let mut rodatas' := rodatas
      match expected, decoded with
      | ⟨.W64, .BL (.label tgt)⟩, ⟨.W64, .BL (.int64 addr)⟩ =>
        calls' := (tgt, addr.toBitVec.toNat) :: calls'
      | ⟨.W64, .ADRP (.low (.reg rd) .W64) _⟩, ⟨.W64, .ADRP _ (.int64 page)⟩ =>
        adrpPages' := (rd, page.toBitVec.toNat) :: adrpPages'.filter (fun p => p.1 != rd)
      | ⟨.W64, .ADD_e _ (.low (.reg rn) .W64) (.imm ⟨e, .S0⟩)⟩,
        ⟨.W64, .ADD_e _ _ (.imm ⟨.int64 lo, .S0⟩)⟩ =>
        if let some (lbl, addend) := extractArmLabelAddend e then
          if let some (_, page) := adrpPages'.find? (fun p => p.1 == rn) then
            let fullAddr := ((page + lo.toBitVec.toNat : Int) - addend).toNat
            rodatas' := (lbl, fullAddr) :: rodatas'
      | ⟨w1, .LDR _ (.addr ⟨.low (.reg rn) .W64, .imm ⟨e, none⟩⟩)⟩,
        ⟨w2, .LDR _ (.addr ⟨_, .imm ⟨.int64 lo, none⟩⟩)⟩ =>
        if w1 == w2 then
          if let some (lbl, addend) := extractArmLabelAddend e then
            if let some (_, page) := adrpPages'.find? (fun p => p.1 == rn) then
              let fullAddr := ((page + lo.toBitVec.toNat : Int) - addend).toNat
              rodatas' := (lbl, fullAddr) :: rodatas'
      | _, _ => pure ()
      go (off + 4) adrpPages' calls' rodatas' ds
    | _ :: _ => throw "unexpected data directive in AArch64 ref scan"
  go 0 [] [] [] prog

/-- Extract the first `n` non-label `.instr` directives from a Kraken AArch64 `Program`. -/
def firstArmInstrs (n : Nat) : Program → List Instr
  | [] => []
  | .label _ :: ds => firstArmInstrs n ds
  | .instr ins :: ds =>
    match n with
    | 0 => []
    | m + 1 => ins :: firstArmInstrs m ds
  | _ :: _ => []

/-- Check whether the first few 32-bit words at `(bs, off, pc)` decode and match `prefixInsns`
structurally (ignoring external label targets). -/
def armPrefixMatches (bs : ByteArray) (off pc : Nat) : List Instr → Bool
  | [] => true
  | expected :: rest =>
    match readU32LE bs off with
    | some w32 =>
      match decodeArmWord pc w32 with
      | .ok decoded =>
        armInstrMatches expected decoded pc (fun _ => none) (fun _ => true) &&
        armPrefixMatches bs (off + 4) (pc + 4) rest
      | .error _ => false
    | none => false

/-- Every copy of the AArch64 function `prog` at 4-byte-aligned positions of the executable
`PT_LOAD` segments (only those without `PF_W` unless `writable`): each address where the full
function decodes and matches `prog` (any target for its calls to other functions) and whose calls
agree with the already-located functions in `fnMap`. -/
def armFuncCopies (elf : File) (prog : Program) (fnMap : List (String × Nat))
    (allowAdrpRelax : Bool := false) (writable : Bool := false) : List Nat := Id.run do
  let totalBytes := countArmInstrs prog * 4
  if totalBytes == 0 then return []
  let prefix4 := firstArmInstrs 4 prog
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    if writable || (seg.pFlags &&& PF_W) == 0 then
      let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
      if avail >= totalBytes then
        let nWords := (avail - totalBytes) / 4 + 1
        for wi in [:nWords] do
          let off := wi * 4
          let filePos := seg.pOffset + off
          let va := seg.pVaddr + off
          if armPrefixMatches elf.bytes filePos va prefix4 then
            match sliceBytes elf.bytes filePos totalBytes with
            | some slice =>
              match matchArmProgram slice va prog (fun _ => none) (fun _ => true) allowAdrpRelax with
              | .ok () =>
                match scanArmRefs slice va prog allowAdrpRelax with
                | .ok (calls, _) =>
                  let callsOk := calls.all fun (cname, cva) =>
                    match fnMap.find? (fun p => p.1 == cname) with
                    | some (_, knownVa) => knownVa == cva
                    | none => true
                  if callsOk then
                    hits := va :: hits
                | .error _ => pure ()
              | .error _ => pure ()
            | none => pure ()
  hits.reverse

/-- Locate a unique stripped AArch64 function `prog` by scanning `PF_X && !PF_W` `PT_LOAD` segments
when `.symtab` does not contain it (`armFuncCopies`). -/
def findArmFuncInLoads (elf : File) (prog : Program) (fnMap : List (String × Nat))
    (allowAdrpRelax : Bool := false) : Option Nat :=
  match armFuncCopies elf prog fnMap allowAdrpRelax with
  | [va] => some va
  | _ => none

/-- Discover candidate virtual addresses of all `spec.codeFns` and `spec.rodataSecs` from a linked
AArch64 ELF binary using `.symtab` (or optional `entryHints`), decoded `BL` / `ADRP`+`ADD`/`LDR`
references, and `PF_X && !PF_W` segment scanning for stripped binaries. Unverified until passed to
`verifyArmElf`. -/
def discoverArmElfLayout (spec : ArmElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) (allowAdrpRelax : Bool := false) :
    Except String ArmElfLayout := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  let mut fnMap : List (String × Nat) := entryHints
  for (name, _) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some sym := elf.findSym ("__leanvm_proved_" ++ name) <|> elf.findSym name then
        fnMap := (name, sym.value) :: fnMap
  let mut roMap : List (Label × Nat) := []
  let scanKnown (fnMap0 : List (String × Nat)) (roMap0 : List (Label × Nat)) :
      Except String (List (String × Nat) × List (Label × Nat)) := do
    let mut fMap := fnMap0
    let mut rMap := roMap0
    for _ in List.range (spec.codeFns.length + 1) do
      for (name, prog) in spec.codeFns do
        if let some (_, va) := fMap.find? (fun p => p.1 == name) then
          let sz := countArmInstrs prog * 4
          if let some slice := elf.vaddrToSlice va sz then
            let (calls, rodatas) ← scanArmRefs slice va prog allowAdrpRelax
            for (cname, cva) in calls do
              fMap := (cname, cva) :: fMap.filter (fun p => p.1 != cname)
            for (rlbl, rva) in rodatas do
              if (rMap.find? (fun p => p.1 == rlbl)).isNone then
                rMap := (rlbl, rva) :: rMap
    pure (fMap, rMap)
  (fnMap, roMap) ← scanKnown fnMap roMap
  -- Stripped-binary fallback: scan `PF_X && !PF_W` `PT_LOAD` segments for any still-unlocated
  -- functions (`sphincs_verify` first, so callees resolve before wrappers).
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some va := findArmFuncInLoads elf prog fnMap allowAdrpRelax then
        fnMap := (name, va) :: fnMap
        (fnMap, roMap) ← scanKnown fnMap roMap
  let codeAddrs ← spec.codeFns.mapM fun (name, _) =>
    match fnMap.find? (fun p => p.1 == name) with
    | some (_, va) => pure va
    | none => throw s!"could not locate AArch64 function `{name}`"
  let rodataAddrs ← spec.rodataSecs.mapM fun (lbl, _) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none => throw s!"could not locate AArch64 rodata section `{lbl}`"
  pure { codeAddrs, rodataAddrs }

/-- Discover and certify a linked AArch64 ELF binary against `spec`. -/
def checkLinkedElfArm (spec : ArmElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) (allowAdrpRelax : Bool := false) :
    Except String ArmElfLayout := do
  let lay ← discoverArmElfLayout spec elfBytes entryHints allowAdrpRelax
  verifyArmElf spec elfBytes lay allowAdrpRelax
  pure lay

/-- Whether each call that the copy of `prog` at `va` makes to a function of `callees` lands on
code that matches that function's program (strict or with relaxed `adrp` pairs). With no `callees`
it holds of every copy. A wrapper is a few instructions around one call, so another wrapper with
the same instructions and another callee (`xmss_verify_bool` beside `sphincs_verify_bool`) matches
its program word for word; this tells the two apart, and still counts a second copy of a proved
wrapper that calls a second copy of its proved callee. A copy whose bytes cannot be read back or
scanned counts. -/
def armCopyCallsCopies (elf : File) (prog : Program) (callees : List (String × Program))
    (va : Nat) : Bool :=
  match elf.vaddrToSlice va (countArmInstrs prog * 4) with
  | none => true
  | some slice =>
    match scanArmRefs slice va prog (allowAdrpRelax := true) with
    | .error _ => true
    | .ok (calls, _) =>
      calls.all fun (cname, cva) =>
        match callees.find? (fun p => p.1 == cname) with
        | none => true
        | some (_, cprog) =>
          match elf.vaddrToSlice cva (countArmInstrs cprog * 4) with
          | none => false
          | some cslice =>
            match matchArmProgram cslice cva cprog (fun _ => none) (fun _ => true) true with
            | .ok () => true
            | .error _ => false

/-- The functions of `fns` of which `elf` holds more than one copy, each with the addresses of its
copies. A copy counts only if its calls to the functions of `callees` land on copies of them
(`armCopyCallsCopies`; every copy counts when `callees` is empty). It counts strict copies and relaxed ones (`armFuncCopies` with `allowAdrpRelax`, at every
4-byte-aligned position of every executable segment, writable ones included): words that decode
to the instructions of the function, any target for its calls to other functions, or to the same
with `adrp xN; add xN, xN, :lo12:` pairs rewritten to `nop; adr xN`. Applied to the entry points a
binding calls: a second copy of one is code that `verifyArmElf` checks against nothing, so a caller
could reach it in place of the checked one. A callee needs no such check, as the checked entry
points call the checked callee addresses; rustc can also emit a callee such as `keccak_f` again for
unrelated Rust code. -/
def armDuplicateCopies (fns : List (String × Program)) (elf : File)
    (callees : List (String × Program) := []) : List (String × List Nat) :=
  fns.filterMap fun (name, prog) =>
    match (armFuncCopies elf prog [] (allowAdrpRelax := true) (writable := true)).filter
        (armCopyCallsCopies elf prog callees) with
    | copies@(_ :: _ :: _) => some (name, copies)
    | _ => none

/-- How many instructions `armCallersOf` looks ahead from `adrp` to `ldr`, and from `ldr` to `blr`. -/
def armGotWindow : Nat := 8

/-- The AArch64 call edges into `target` from outside the `excluded` ranges `(start, size)`, at
4-byte-aligned positions of an executable `PT_LOAD` segment: the address of each `bl` or `b`
(26-bit immediate) to `target`, and of each `adrp xN, page` followed, within `armGotWindow`
instructions, by `ldr xM, [xN, #imm]` and then, within as many again, by `blr xM` or `br xM`
(compilers schedule other instructions between them), whose slot value, as the loader leaves it, is
`target` (`File.resolveGotSlot` with `R_AARCH64_RELATIVE`: the relocation addend, or the file
content of a slot without a relocation in `ET_EXEC`), on a page that is read-only at run time (a
segment without `PF_W`, or RELRO with 64 KiB pages outside the words that lazy binding writes in a
file that only a dynamic loader runs, `File.runsWithoutLoader`). The scan does not check that the instructions between keep
`xN` and `xM`. This is an accident gate, not a proof: it shows that the binary holds such an edge,
not that the edge ever runs. -/
def armCallersOf (elf : File) (target : Nat) (excluded : List (Nat × Nat)) : List Nat := Id.run do
  let relSlots := elf.relas.filterMap fun r =>
    if r.rType == R_AARCH64_RELATIVE && r.addend.toInt == (target : Int) then some r.offset else none
  -- A slot is resolved only if a relocation or its file content names `target`.
  let names (slot : Nat) : Bool :=
    relSlots.contains slot ||
      ((elf.vaddrToSlice slot 8).bind (readU64LE · 0)).any (·.toNat == target)
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    if seg.pVaddr % 4 == 0 then
      let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
      for wi in [:avail / 4] do
        let va := seg.pVaddr + 4 * wi
        let pos := seg.pOffset + 4 * wi
        if !excluded.any (fun (s, n) => s ≤ va && va < s + n) then
          if let some w := readU32LE elf.bytes pos then
            if w &&& 0x7C000000 == 0x14000000 then
              let imm := (w &&& 0x3FFFFFF).toNat
              let rel : Int := if imm < 2 ^ 25 then imm else (imm : Int) - 2 ^ 26
              if (va : Int) + 4 * rel == (target : Int) then hits := va :: hits
            else if w &&& 0x9F000000 == 0x90000000 then
              -- `adrp xN`: the page of `va` plus the signed 21-bit page offset.
              let rn := w &&& 31
              let immN := (((w >>> 5) &&& 0x7FFFF) <<< 2 ||| ((w >>> 29) &&& 3)).toNat
              let immP : Int := if immN < 2 ^ 20 then immN else (immN : Int) - 2 ^ 21
              let page : Int := ((va / 4096) * 4096 : Nat) + immP * 4096
              let wordAt (k : Nat) : Option UInt32 :=
                if 4 * (wi + k) + 4 ≤ avail then readU32LE elf.bytes (pos + 4 * k) else none
              -- The first `ldr xM, [xN, #imm12 * 8]` in the window, then `blr xM` or `br xM`.
              let ldrAt := (List.range' 1 armGotWindow).find? fun k =>
                (wordAt k).any fun (l : UInt32) => l &&& 0xFFC00000 == 0xF9400000 && (l >>> 5) &&& 31 == rn
              if let some k := ldrAt then
                if let some l := wordAt k then
                  let rt := l &&& 31
                  let callAt := (List.range' (k + 1) armGotWindow).any fun j =>
                    (wordAt j).any fun (c : UInt32) =>
                      (c &&& 0xFFFFFC1F == 0xD63F0000 || c &&& 0xFFFFFC1F == 0xD61F0000) &&
                        (c >>> 5) &&& 31 == rt
                  if callAt then
                    let slot := (page + (((l >>> 10) &&& 0xFFF).toNat * 8 : Nat)).toNat
                    if names slot then
                      if let .ok t := elf.resolveGotSlot slot R_AARCH64_RELATIVE AARCH64_PAGE_SIZE then
                        if t == target then hits := va :: hits
  hits.reverse

end

public section

theorem verifyArmElf_structuralOk {spec : ArmElfSpec} {elfBytes : ByteArray} {lay : ArmElfLayout}
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    lay.structuralOk spec = true := by
  unfold verifyArmElf at hok
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at hok

theorem verifyArmElf_bytes {spec : ArmElfSpec} {elfBytes : ByteArray} {lay : ArmElfLayout}
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    verifyArmElfBytes spec elfBytes lay = .ok () := by
  unfold verifyArmElf at hok
  rw [verifyArmElf_structuralOk hok] at hok
  simpa using hok

/-- Construct a valid `NativeRustcArm.Host` from any structurally certified AArch64 layout. -/
@[instance_reducible]
def mkArmHost (spec : ArmElfSpec) (lay : ArmElfLayout) (hst : lay.structuralOk spec = true) :
    NativeRustcArm.Host where
  prog := lay.flatProg spec
  layout := lay.flatLayout spec
  addr_determines_offset := by
    by_cases hne : lay.sortedSections spec = []
    · intro j k _
      simp [ArmElfLayout.flatProg, hne, flattenProg, Kraken.Layout.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (lay.flatLayout spec) (.int64 0)
        (lay.sortedSections spec) hne rfl hst'.1.2

/-- The program of the host `mkArmHost` builds: the flattened program of the layout. -/
theorem mkArmHost_prog (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    (mkArmHost spec lay hst).prog = lay.flatProg spec := by rfl

/-- The layout of the host `mkArmHost` builds: four bytes an instruction, from the first section. -/
theorem mkArmHost_layout (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    (mkArmHost spec lay hst).layout = lay.flatLayout spec := by rfl

private theorem mkArmHost_nodup (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    (progLabels (lay.flatProg spec)).Nodup := by
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst
  exact nodup_of_labelKeys (allDistinct_sound hst.2)

private theorem isInfixAt_getElem {α : Type _} {f p : List α} {k j : Nat}
    (hinf : f.IsInfixAt p k) (hj : j < f.length) :
    ∃ (hkj : k + j < p.length), p[k + j] = f[j] := by
  obtain ⟨t, ht⟩ := hinf
  have hlen : (p.drop k).length = f.length + t.length := by rw [← ht, List.length_append]
  rw [List.length_drop] at hlen
  have hkj : k + j < p.length := by omega
  refine ⟨hkj, ?_⟩
  have h1 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = p[k + j] := List.getElem_drop
  rw [← h1]
  have h2 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = (f ++ t)[j]'(by rw [List.length_append]; omega) := by
    grind
  rw [h2, List.getElem_append_left hj]

private theorem mem_rawSections_code (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hlenC : lay.codeAddrs.length = spec.codeFns.length)
    {i : Nat} (hi : i < spec.codeFns.length) :
    armCodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 ∈ lay.rawSections spec := by
  apply List.mem_append_left
  have hi' : i < (spec.codeFns.zip lay.codeAddrs).length := by
    simp [List.length_zip, hlenC, hi]
  refine List.mem_map.mpr ⟨(spec.codeFns.zip lay.codeAddrs)[i], List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_rodata (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    armRodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ lay.rawSections spec := by
  apply List.mem_append_right
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

/-- **Layout theorem for a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkArmHost` builds from `spec` and `lay` holds every code function of `spec.codeFns`
(`Placed`) and resolves every `.rodata` label to its address in `lay.rodataAddrs`. -/
theorem ArmElfLayout.structuralOk_layout (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    let host := mkArmHost spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@NativeRustcArm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) := by
  dsimp only
  have hst' := hst
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨hlenC, hlenR⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkArmHost_nodup spec lay hst
  let host := mkArmHost spec lay hst
  let secs := lay.sortedSections spec
  constructor
  · intro i hi
    have hmem : armCodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hi)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨flatOffsetOf secs m, ?_, fun j hj => ?_⟩
    · have hinf := flat_isInfixAt (.int64 0) secs m hm
      rw [hsec_eq] at hinf
      exact hinf
    · have hinf : spec.codeFns[i].2.IsInfixAt host.prog (flatOffsetOf secs m) := by
        have h := flat_isInfixAt (.int64 0) secs m hm
        rw [hsec_eq] at h
        exact h
      cases hd : spec.codeFns[i].2[j] with
      | label l =>
        obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
        exact findIdx?_label_of_nodup host.prog hnodup hkj (hget.trans hd)
      | instr _ => trivial
      | byteArray _ => trivial
      | word _ _ => trivial
  · intro j hj
    have hmem : armRodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_rodata spec lay hlenR hj)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    have hinf : secs[m].prog.IsInfixAt host.prog (flatOffsetOf secs m) :=
      flat_isInfixAt (ConstExpr.int64 0) secs m hm
    have hlen0 : 0 < secs[m].prog.length := by rw [hsec_eq]; simp [armRodataFlatSec]
    have hl0 : secs[m].prog[0] = .label spec.rodataSecs[j].1 := by grind [armRodataFlatSec]
    obtain ⟨hk0, hget0⟩ := isInfixAt_getElem hinf hlen0
    have hfind : host.prog.findIdx? (· = .label spec.rodataSecs[j].1) = some (flatOffsetOf secs m) := by
      simpa [Nat.add_zero] using findIdx?_label_of_nodup host.prog hnodup hk0 (hget0.trans hl0)
    have hlbl : @Labels.label (@NativeRustcArm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        @NativeRustcArm.Host.addrOf host (flatOffsetOf secs m) :=
      @label_eq_addrOf host spec.rodataSecs[j].1 (flatOffsetOf secs m) hfind
    have haddr : @NativeRustcArm.Host.addrOf host (flatOffsetOf secs m) = Int64.ofNat secs[m].vaddr :=
      flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) secs rfl hflatOk hm
    have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by
      have hj' : j < lay.rodataAddrs.length := by omega
      simp [List.getD, hj']
    rw [hlbl, haddr, hsec_eq, hgetD]
    rfl

/-- **Layout theorem for `verifyArmElf`.** If `verifyArmElf` accepts `lay`, the `Host` that
`mkArmHost` builds from `spec` and `lay` holds every code function of `spec.codeFns` (`Placed`) and
resolves every `.rodata` label to its address in `lay.rodataAddrs`. The proof uses only
`lay.structuralOk spec` (`ArmElfLayout.structuralOk_layout`), so the theorem is a fact about the
layout `lay` and says nothing about `elfBytes`: the byte checks of `verifyArmElfBytes` (decoded
instructions, `.rodata` contents, segment permissions) are executable checks that no theorem
uses. -/
theorem verifyArmElf_layout (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    let hst := verifyArmElf_structuralOk hok
    let host := mkArmHost spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@NativeRustcArm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) :=
  ArmElfLayout.structuralOk_layout spec lay (verifyArmElf_structuralOk hok)

/-- Soundness of the self-discovering entry point `checkLinkedElfArm`. -/
theorem checkLinkedElfArm_verify {spec : ArmElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : ArmElfLayout}
    (hok : checkLinkedElfArm spec elfBytes entryHints = .ok lay) :
    verifyArmElf spec elfBytes lay = .ok () := by
  unfold checkLinkedElfArm at hok
  cases hd : discoverArmElfLayout spec elfBytes entryHints with
  | error e => simp [hd, bind, Except.bind] at hok
  | ok lay' =>
    simp only [hd, bind, Except.bind] at hok
    cases hv : verifyArmElf spec elfBytes lay' with
    | error e => simp [hv] at hok
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      cases u
      exact hv

end

end NativeRustcArm.BinaryBridge
