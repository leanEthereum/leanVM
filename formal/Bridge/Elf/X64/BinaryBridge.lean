module

public import Bridge.Elf.X64.Basic
public import Bridge.Elf.ElfWitness
public import Bridge.Elf.Binary.Elf64
public import Bridge.Elf.Binary.DecodeX64

/-!
# Linked-ELF layout bridge for x86-64

Connects raw linked x86-64 ELF bytes (`ByteArray`) to a concrete Kraken `Host` instance via the
pure Lean ELF64 parser (`Elf.Binary.Elf64`), variable-length scalar x86-64 decoder
(`Elf.Binary.DecodeX64`), and `Elf.ElfWitness` (address-sorted sections with `.word` gap
fillers):

- `verifyX64Elf`: pure, total validator checking ELF64 headers, disjoint `PT_LOAD` segments,
  non-executable `PT_GNU_STACK`, non-export of hidden symbols in `.dynsym`, `PF_X && !PF_W` code
  segments, 1-to-1 decoded instruction match (with exact per-instruction byte sizes and canonical
  NOP alignment padding) for every function in `spec.codeFns`, `PF_R && !PF_W` read-only `.rodata`
  segments with exact byte-for-byte contents, RELRO-protected `R_X86_64_RELATIVE` GOT slots for
  every symbol in `spec.gotSyms`, section non-overlap and non-wrap (`flatSecsOk`), and global
  label uniqueness (`allDistinct`).
- `verifyX64Elf_layout`: a layout theorem. From the structural part of an accepted layout
  (`X64ElfLayout.structuralOk`) it proves that the `Host` built by `mkX64Host` holds every code
  function at its address in the layout (`Placed`), resolves every `.rodata` label to its address
  in the layout, and resolves each GOT slot's label (`gotLabel`) to its address in `lay.gotAddrs`.
  It does not use the ELF bytes:
  the byte checks of `verifyX64ElfBytes` are executable checks that no theorem uses.
- `checkLinkedElfX64`: self-discovering entry point that locates callees, `.rodata` tables, GOT
  slots, and exact per-instruction byte sizes directly from `.symtab` (or entry hints) and decoded
  RIP-relative instructions, then checks the discovered layout with `verifyX64Elf`.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.X64
open NativeRustc.ElfWitness
open NativeRustcX64

@[expose] public section

/-- Specification of the x86-64 functions, `.rodata` tables, and GOT slots to verify in a linked ELF. -/
structure X64ElfSpec where
  /-- Code functions `(symbolName, provedProgram)`. -/
  codeFns    : List (String × Program)
  /-- Read-only data tables `(label, expectedBytes)`. -/
  rodataSecs : List (Label × List UInt8)
  /-- Symbols whose GOT slots must resolve via RELRO (`R_X86_64_RELATIVE` on `ET_DYN`) to their code label. -/
  gotSyms    : List Label
  /-- Symbol names that must not be exported as defined entries in `.dynsym`. -/
  hiddenSyms : List String
  /-- Predicate for dead unreachable panic/message labels allowed to remain external. -/
  allowExt   : Label → Bool := fun _ => false

/-- Concrete virtual-address and instruction-size layout of an x86-64 ELF binary. -/
structure X64ElfLayout where
  /-- Virtual address of each function in `spec.codeFns` (same order). -/
  codeAddrs   : List Nat
  /-- Per-instruction byte sizes of each function in `spec.codeFns` (same order). -/
  instrSizes  : List (List Nat)
  /-- Virtual address of each table in `spec.rodataSecs` (same order). -/
  rodataAddrs : List Nat
  /-- Verified `(symbol, gotSlotVaddr)` pairs. -/
  gotAddrs    : List (Label × Nat)
  deriving Repr, BEq, DecidableEq

/-- Build a `FlatSec` for one x86-64 code function. -/
def x64CodeFlatSec (vaddr : Nat) (prog : Program) (szs : List Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := prog
  dirSizes := instrSizeList prog szs
  byteLen  := szs.foldl (· + ·) 0

/-- Build a `FlatSec` for one read-only data table `[.label lbl, .byteArray bs]`. -/
def x64RodataFlatSec (lbl : Label) (bs : List UInt8) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl, .byteArray ⟨bs.toArray⟩]
  dirSizes := [1, 1]
  byteLen  := bs.length

/-- Build a `FlatSec` for the GOT slot of symbol `sym`: its label `sym@GOTPCREL` (`gotLabel`), where
Kraken resolves a `sym@GOTPCREL(%rip)` operand, and the 8-byte word that holds `sym`'s address. -/
def x64GotFlatSec (sym : Label) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label (gotLabel sym), .word 8 (.label sym)]
  dirSizes := [1, 1]
  byteLen  := 8

/-- Unsorted code, `.rodata` and GOT sections from `spec` and `lay`. -/
def X64ElfLayout.rawSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map
    (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
  ((spec.rodataSecs.zip lay.rodataAddrs).map
    (fun (rd, va) => x64RodataFlatSec rd.1 rd.2 va) ++
  lay.gotAddrs.map (fun (sym, va) => x64GotFlatSec sym va))

/-- Address-sorted code and `.rodata` sections from `spec` and `lay`. -/
def X64ElfLayout.sortedSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSections spec)

/-- Single flattened Kraken `Program` with `.word` gap fillers between sorted sections. -/
def X64ElfLayout.flatProg (spec : X64ElfSpec) (lay : X64ElfLayout) : Program :=
  flattenProg (.int64 0) (lay.sortedSections spec)

/-- The sizes of Kraken's layout of `lay.flatProg spec`, backed by a balanced `NatTree`: an
instruction's and an alignment's size are both the directive's entry. -/
def X64ElfLayout.flatLayout (spec : X64ElfSpec) (lay : X64ElfLayout) : Sizes :=
  let secs := lay.sortedSections spec
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega
    alignSize := fun i => max 1 (tree.get i) }

/-- Compute all `(label, vaddr)` pairs inside one x86-64 function from its verified instruction sizes. -/
def x64ProgramLabels (vaddr : Nat) : Program → List Nat → List (Label × Nat)
  | [], _ => []
  | .label l :: ds, szs => (l, vaddr) :: x64ProgramLabels vaddr ds szs
  | .instr _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .instr _ :: ds, [] => x64ProgramLabels vaddr ds []
  | .align _ _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .align _ _ :: ds, [] => x64ProgramLabels vaddr ds []
  | .byteArray arr :: ds, szs => x64ProgramLabels (vaddr + arr.size) ds szs
  | .word n _ :: ds, szs => x64ProgramLabels (vaddr + n) ds szs
  | .nops n :: ds, szs => x64ProgramLabels (vaddr + n) ds szs
  | .nop _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .nop _ :: ds, [] => x64ProgramLabels vaddr ds []

/-- Build the complete label-to-vaddr lookup table for `spec` and `lay`. -/
def X64ElfLayout.labelTable (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).flatMap
    (fun ((fn, va), szs) => x64ProgramLabels va fn.2 szs) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => (rd.1, va)) ++
  lay.gotAddrs.map (fun (sym, va) => (gotLabel sym, va))

/-- Lookup a GOT slot virtual address in `lay.gotAddrs`. -/
def X64ElfLayout.lookupGot (lay : X64ElfLayout) (l : Label) : Option Nat :=
  (lay.gotAddrs.find? (fun p => p.1 == l)).map (·.2)

/-- Structural `Host` checks (section lengths, `NatTree` bound, non-overlap/no-wrap, and global label uniqueness). -/
def X64ElfLayout.structuralOk (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  let secs := lay.sortedSections spec
  let l := lay.flatLayout spec
  let prog := lay.flatProg spec
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- The alignment of every function's entry: rustc's assembly aligns each function's section to it,
and the ingestion (`RustcIngest.Arch.zeroAligns`) drops an alignment directive inside a function that
pads zero bytes from there. -/
abbrev functionAlign : Nat := 16

/-- Check ELF bytes, segment permissions, decoded x86-64 instructions, `.rodata` bytes, and GOT slots. -/
def verifyX64ElfBytes (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  if elf.ehdr.eMachine != EM_X86_64 then
    throw s!"expected EM_X86_64 (0x3E), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"
  let labels := lay.labelTable spec
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  for (((name, prog), vaddr), expectedSzs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let totalSize := expectedSzs.foldl (· + ·) 0
    if vaddr % functionAlign != 0 then
      throw s!"code section `{name}` at {hexNat vaddr} is not {functionAlign}-byte aligned"
    if !elf.isExecNonWritable vaddr totalSize then
      throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) is not PF_X && !PF_W"
    if !elf.noRelasInRange vaddr totalSize then
      throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr totalSize
      | throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) not in any PT_LOAD segment"
    let decodedSzs ← matchX64Program slice vaddr prog lookupLabel spec.allowExt
    if decodedSzs != expectedSzs then
      throw s!"instruction-size mismatch in `{name}` at {hexNat vaddr}"
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  for sym in spec.gotSyms do
    let some slotVaddr := lay.lookupGot sym
      | throw s!"missing GOT slot address for `{sym}`"
    let some targetVaddr := lookupLabel sym
      | throw s!"missing target label address for GOT symbol `{sym}`"
    let resolved ← elf.resolveGotSlot slotVaddr
    if resolved != targetVaddr then
      throw s!"GOT slot {hexNat slotVaddr} for `{sym}` resolves to {hexNat resolved}, expected {hexNat targetVaddr}"
  pure ()

/-- Complete pure validator for a linked x86-64 ELF binary against `spec` and `lay`. -/
def verifyX64Elf (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Except String Unit :=
  if !lay.structuralOk spec then
    .error "x86-64 ELF section bounds or label uniqueness check failed"
  else
    verifyX64ElfBytes spec elfBytes lay

/-- Extract a single `(label, addend)` from an x86-64 `ConstExpr` if present. -/
def extractX64LabelAddend : ConstExpr → Option (Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 c) => some (l, c.toInt)
  | .sub (.label l) (.int64 c) => some (l, -c.toInt)
  | .sub e .after_current_instruction => extractX64LabelAddend e
  | _ => none

/-- Extract any RIP-relative `.rodata` label reference from a matched `(expected, decoded)` `AddrExpr` pair. -/
def extractRipAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a2.disp with
  | some .rip, some .rip, .int64 disp =>
    match extractX64LabelAddend a1.disp with
    | some (lbl, addend) =>
      let absAddr := (Int64.ofNat nextPc + disp).toBitVec.toNat
      some (lbl, ((absAddr : Int) - addend).toNat)
    | none => none
  | _, _, _ => none

/-- The symbol of a GOT slot's label `sym@GOTPCREL` (`gotLabel`). -/
def gotSymOf? (l : Label) : Option Label :=
  match l.splitOn "@GOTPCREL" with
  | [sym, ""] => some sym
  | _ => none

/-- Extract any GOT slot reference `sym@GOTPCREL(%rip)` from a matched `(expected, decoded)`
`AddrExpr` pair, as the symbol and the slot's address. -/
def extractGotAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a1.disp, a2.disp with
  | some .rip, some .rip, .sub (.label lbl) .after_current_instruction, .int64 disp
  | some .rip, some .rip, .label lbl, .int64 disp =>
    (gotSymOf? lbl).map fun sym => (sym, (Int64.ofNat nextPc + disp).toBitVec.toNat)
  | _, _, _, _ => none

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(RegOrMem, RegOrMem)` pair. -/
def extractRmRefs {w1 w2 : Width} (nextPc : Nat) (x1 : RegOrMem w1) (x2 : RegOrMem w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .mem a1, .mem a2 => (extractGotAddrRef nextPc a1 a2, extractRipAddrRef nextPc a1 a2)
  | _, _ => (none, none)

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(Operand, Operand)` pair. -/
def extractOpRefs {w1 w2 : Width} (nextPc : Nat) (x1 : Operand w1) (x2 : Operand w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .regOrMem rm1, .regOrMem rm2 => extractRmRefs nextPc rm1 rm2
  | _, _ => (none, none)

/-- Scan one x86-64 function directly from a `PT_LOAD` segment starting at `vaddr` (without needing
`sym.size`), returning exact per-instruction byte sizes plus discovered callees, GOT slots, and
`.rodata` references. -/
def scanX64Func (elf : File) (vaddr : Nat) (prog : Program) :
    Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat)) := do
  let some seg := elf.findLoadSegment vaddr 1
    | throw s!"x86-64 function at {hexNat vaddr} not in any PT_LOAD segment"
  let fileOff := seg.pOffset + (vaddr - seg.pVaddr)
  let maxAvail := min (seg.pVaddr + seg.pFilesz - vaddr) (elf.bytes.size - fileOff)
  let cap := min maxAvail (prog.length * 16 + 64)
  let some slice := sliceBytes elf.bytes fileOff cap
    | throw s!"failed to slice x86-64 function at {hexNat vaddr}"
  let rec go (off : Nat) (sizesRev : List Nat)
      (calls : List (String × Nat)) (gots : List (Label × Nat)) (rodatas : List (Label × Nat)) :
      Program →
      Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat))
    | [] => pure (sizesRev.reverse, calls, gots, rodatas)
    | .label _ :: ds => go off sizesRev calls gots rodatas ds
    | .align align (some 0x90) :: ds => do
      if align == 0 then throw "zero alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding slice off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc}"
      go (off + padLen) (padLen :: sizesRev) calls gots rodatas ds
    | .instr expected :: ds => do
      let (decoded, len) ← decodeX64Instr slice off (vaddr + off)
      if len == 0 then throw s!"zero-length decoded x86-64 instruction at {hexNat (vaddr + off)}"
      let nextPc := vaddr + off + len
      let mut calls' := calls
      let mut gots' := gots
      let mut rodatas' := rodatas
      let recordGot (g : Option (Label × Nat)) (c : List (String × Nat)) (gs : List (Label × Nat)) :
          List (String × Nat) × List (Label × Nat) :=
        match g with
        | some (tgt, slotVa) =>
          let gs' := (tgt, slotVa) :: gs
          match elf.resolveGotSlot slotVa with
          | .ok tgtVa => ((tgt, tgtVa) :: c, gs')
          | .error _ => (c, gs')
        | none => (c, gs)
      match expected, decoded with
      | .regular _ _ (.call (.rel (.sub (.label tgt) .after_current_instruction))),
        .regular _ _ (.call (.rel (.int64 addr)))
      | .regular _ _ (.call (.rel (.label tgt))),
        .regular _ _ (.call (.rel (.int64 addr))) =>
        calls' := (tgt, addr.toBitVec.toNat) :: calls'
      | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2)) =>
        let (c', g') := recordGot (extractGotAddrRef nextPc a1 a2) calls' gots'
        calls' := c'; gots' := g'
      | .regular _ _ (.lea _ a1), .regular _ _ (.lea _ a2) =>
        if let some r := extractRipAddrRef nextPc a1 a2 then
          rodatas' := r :: rodatas'
      | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2) =>
        let (g1, r1) := extractRmRefs nextPc o1 d1
        let (g2, r2) := extractOpRefs nextPc o2 d2
        let (c1, gs1) := recordGot g1 calls' gots'
        let (c2, gs2) := recordGot g2 c1 gs1
        calls' := c2; gots' := gs2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
      | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
      | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
      | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
      | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
      | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) =>
        let (_, r1) := extractRmRefs nextPc o1 d1
        let (_, r2) := extractOpRefs nextPc o2 d2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.movzx _ o2), .regular _ _ (.movzx _ d2)
      | .regular _ _ (.movsx _ o2), .regular _ _ (.movsx _ d2) =>
        let (_, r2) := extractRmRefs nextPc o2 d2
        if let some r := r2 then rodatas' := r :: rodatas'
      | _, _ => pure ()
      go (off + len) (len :: sizesRev) calls' gots' rodatas' ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 ref scan at {hexNat (vaddr + off)}"
  go 0 [] [] [] [] prog

/-- Extract the first `n` non-label `.instr` directives from a Kraken x86-64 `Program`. -/
def firstX64Instrs (n : Nat) : Program → List Instr
  | [] => []
  | .label _ :: ds => firstX64Instrs n ds
  | .instr ins :: ds =>
    match n with
    | 0 => []
    | m + 1 => ins :: firstX64Instrs m ds
  | _ :: _ => []

/-- Optional fast multi-byte prefix filter for common x86-64 prologues during stripped-ELF scan. -/
def x64QuickPrefix (insns : List Instr) : List UInt8 :=
  match insns with
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) ::
    (.regular _ .W64 (.push (.regOrMem (.reg (.low .r15 .W64))))) :: _ => [0x55, 0x41, 0x57]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) ::
    (.regular _ .W64 (.call (.mem _))) :: _ => [0x50, 0xFF, 0x15]
  | (.regular _ .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 3)))) :: _ =>
    [0xB8, 0x03, 0x00, 0x00, 0x00]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) :: _ => [0x55]
  | _ => []

/-- Check whether `bs` at `pos` starts with every byte of `pfx`. -/
def bytesStartsWith (bs : ByteArray) (pos : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if pos < bs.size && bs.get! pos == b then bytesStartsWith bs (pos + 1) rest else false

/-- Every copy of the x86-64 function `prog` in the executable `PT_LOAD` segments (only those
without `PF_W` unless `writable`): each address where the full function decodes and matches `prog`
(internal branch targets and GOT slots included, any target for its calls to other functions) and
whose calls agree with the already-located functions in `fnMap`. -/
def x64FuncCopies (elf : File) (prog : Program) (fnMap : List (String × Nat))
    (writable : Bool := false) : List Nat := Id.run do
  let prefix2 := firstX64Instrs 2 prog
  let quickPfx := x64QuickPrefix prefix2
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    if writable || (seg.pFlags &&& PF_W) == 0 then
      let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
      for off in [:avail] do
        let filePos := seg.pOffset + off
        if bytesStartsWith elf.bytes filePos quickPfx then
          let va := seg.pVaddr + off
          let quickOk :=
            if !quickPfx.isEmpty then true
            else
              match prefix2.head?, decodeX64Instr elf.bytes filePos va with
              | some firstIns, .ok (dec0, len0) =>
                len0 > 0 && x64InstrMatches firstIns dec0 va (va + len0) (fun _ => none) (fun _ => true)
              | _, _ => false
          if quickOk then
            match scanX64Func elf va prog with
            | .ok (szs, calls, gots, _) =>
              let totalSz := szs.foldl (· + ·) 0
              if totalSz > 0 then
                let callsOk := calls.all fun (cname, cva) =>
                  match fnMap.find? (fun p => p.1 == cname) with
                  | some (_, knownVa) => knownVa == cva
                  | none => true
                if callsOk then
                  match elf.vaddrToSlice va totalSz with
                  | some slice =>
                    let localLabels := x64ProgramLabels va prog szs ++
                      gots.map fun (sym, slot) => (gotLabel sym, slot)
                    let lookupLocal (l : Label) : Option Nat :=
                      (localLabels.find? (fun p => p.1 == l)).map (·.2)
                    match matchX64Program slice va prog lookupLocal (fun _ => true) with
                    | .ok _ => hits := va :: hits
                    | .error _ => pure ()
                  | none => pure ()
            | .error _ => pure ()
  hits.reverse

/-- Locate a unique stripped x86-64 function `prog` by scanning `PF_X && !PF_W` `PT_LOAD` segments
when `.symtab` does not contain it (`x64FuncCopies`). -/
def findX64FuncInLoads (elf : File) (prog : Program) (fnMap : List (String × Nat)) : Option Nat :=
  match x64FuncCopies elf prog fnMap with
  | [va] => some va
  | _ => none

/-- Discover candidate virtual addresses, instruction sizes, `.rodata` addresses, and GOT slots
directly from a linked x86-64 ELF binary (using `.symtab`, `entryHints`, call-graph decoding, and
`PF_X && !PF_W` segment scanning for stripped binaries). Unverified until passed to `verifyX64Elf`. -/
def discoverX64ElfLayout (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) : Except String X64ElfLayout := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  let mut fnMap : List (String × Nat) := entryHints
  for (name, _) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some sym := elf.findSym ("__leanvm_proved_" ++ name) <|> elf.findSym name then
        fnMap := (name, sym.value) :: fnMap
  let mut sizeMap : List (String × List Nat) := []
  let mut gotMap : List (Label × Nat) := []
  let mut roMap : List (Label × Nat) := []
  let scanKnown (fnMap0 : List (String × Nat)) (sizeMap0 : List (String × List Nat))
      (gotMap0 : List (Label × Nat)) (roMap0 : List (Label × Nat)) :
      Except String (List (String × Nat) × List (String × List Nat) × List (Label × Nat) × List (Label × Nat)) := do
    let mut fMap := fnMap0
    let mut sMap := sizeMap0
    let mut gMap := gotMap0
    let mut rMap := roMap0
    for _ in List.range (spec.codeFns.length + 1) do
      for (name, prog) in spec.codeFns do
        if let some (_, va) := fMap.find? (fun p => p.1 == name) then
          if (sMap.find? (fun p => p.1 == name)).isNone then
            let (szs, calls, gots, rodatas) ← scanX64Func elf va prog
            sMap := (name, szs) :: sMap
            for (cname, cva) in calls do
              if (fMap.find? (fun p => p.1 == cname)).isNone then
                fMap := (cname, cva) :: fMap
            for (gname, gva) in gots do
              if (gMap.find? (fun p => p.1 == gname)).isNone then
                gMap := (gname, gva) :: gMap
            for (rlbl, rva) in rodatas do
              if (rMap.find? (fun p => p.1 == rlbl)).isNone then
                rMap := (rlbl, rva) :: rMap
    pure (fMap, sMap, gMap, rMap)
  (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  -- Stripped-binary fallback: scan `PF_X && !PF_W` `PT_LOAD` segments for any still-unlocated
  -- functions (largest functions first, e.g. `sphincs_verify`, so callees are resolved before wrappers).
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some va := findX64FuncInLoads elf prog fnMap then
        fnMap := (name, va) :: fnMap
        (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  let codeAddrs ← spec.codeFns.mapM fun (name, _) =>
    match fnMap.find? (fun p => p.1 == name) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 function `{name}`"
  let instrSizes ← spec.codeFns.mapM fun (name, _) =>
    match sizeMap.find? (fun p => p.1 == name) with
    | some (_, szs) => pure szs
    | none => throw s!"could not determine x86-64 instruction sizes for `{name}`"
  let rodataAddrs ← spec.rodataSecs.mapM fun (lbl, _) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 rodata section `{lbl}`"
  let gotAddrs := gotMap.reverse
  pure { codeAddrs, instrSizes, rodataAddrs, gotAddrs }

/-- Discover and certify a linked x86-64 ELF binary against `spec`. -/
def checkLinkedElfX64 (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) : Except String X64ElfLayout := do
  let lay ← discoverX64ElfLayout spec elfBytes entryHints
  verifyX64Elf spec elfBytes lay
  pure lay

/-- Whether the bytes at `va` decode to `prog`, with its own branch targets and GOT slots. -/
def x64ProgramAt (elf : File) (va : Nat) (prog : Program) : Bool :=
  match scanX64Func elf va prog with
  | .error _ => false
  | .ok (szs, _, gots, _) =>
    match elf.vaddrToSlice va (szs.foldl (· + ·) 0) with
    | none => false
    | some slice =>
      let localLabels := x64ProgramLabels va prog szs ++ gots.map fun (sym, slot) => (gotLabel sym, slot)
      match matchX64Program slice va prog (fun l => (localLabels.find? (fun p => p.1 == l)).map (·.2))
          (fun _ => true) with
      | .ok _ => true
      | .error _ => false

/-- Whether the bytes at `va` are the wrapper of another scheme: they decode to a program of
`others` (`x64ProgramAt`) that makes at least one call whose target the file fixes (a direct call,
or one through a GOT slot whose value the file fixes), and every such call reaches `verifier`. A
wrapper is a few instructions around one call, so one scheme's wrapper (`xmss_verify_bool` beside
`sphincs_verify_bool`) can match the other's program byte for byte and differ only in its callee.
Bytes that cannot be scanned are no wrapper. -/
def x64IsOtherWrapper (elf : File) (others : List Program) (verifier : Nat) (va : Nat) : Bool :=
  others.any fun oprog =>
    x64ProgramAt elf va oprog &&
      match scanX64Func elf va oprog with
      | .error _ => false
      | .ok (_, calls, _, _) => !calls.isEmpty && calls.all (·.2 == verifier)

/-- The functions of `fns` of which `elf` holds more than one copy, each with the addresses of its
copies. A copy does not count when it is the wrapper of another scheme: `otherVerifier` is the
address of that scheme's verifier in `elf`, from a check of the whole file against that scheme's
specification (`checkLinkedElfX64`), and `others` are that scheme's wrappers (`x64IsOtherWrapper`).
Without `otherVerifier` every copy counts, and so does every copy that calls anything else,
whatever it calls. It counts strict copies only (`x64FuncCopies` at every byte offset of every
executable segment, writable ones included): bytes that decode to the instructions of the
function, any target for its calls to other functions. A copy whose GOT loads or calls a linker
relaxed (`lea`, `addr32 call`) is not counted. Applied to the entry points a binding calls: a
second copy of one is code that `verifyX64Elf` checks against nothing, so a caller could reach it
in place of the checked one. A callee needs no such check, as the checked entry points call the
checked callee addresses; rustc can also emit a callee such as `keccak_f` again for unrelated Rust
code. -/
def x64DuplicateCopies (fns : List (String × Program)) (elf : File) (others : List Program := [])
    (otherVerifier : Option Nat := none) : List (String × List Nat) :=
  fns.filterMap fun (name, prog) =>
    let copies := x64FuncCopies elf prog [] (writable := true)
    let counted := match otherVerifier with
      | none => copies
      | some verifier => copies.filter (! x64IsOtherWrapper elf others verifier ·)
    match counted with
    | _ :: _ :: _ => some (name, counted)
    | _ => none

/-- The x86-64 call edges into `target` from outside the `excluded` ranges `(start, size)`: the
address of each `call` or `jmp` with a 32-bit displacement (`E8`, `E9`) to `target`, and of each
`call` or `jmp` through a RIP-relative slot (`FF 15`, `FF 25`) whose value, as the loader leaves it,
is `target` (`File.resolveGotSlot`: the `R_X86_64_RELATIVE` addend, or the file content of a slot
without a relocation in `ET_EXEC`), outside `PT_DYNAMIC`, on a page that is read-only at run time (a
segment without `PF_W`, or RELRO outside the words that lazy binding writes in a file that only a
dynamic loader runs, `File.runsWithoutLoader`). A byte scan of every executable `PT_LOAD` segment
finds them, so a match can also lie inside the bytes of another instruction. This is an accident
gate, not a proof: it shows that the binary holds such an edge, not that the edge ever runs. -/
def x64CallersOf (elf : File) (target : Nat) (excluded : List (Nat × Nat)) : List Nat := Id.run do
  let relSlots := elf.relas.filterMap fun r =>
    if r.rType == R_X86_64_RELATIVE && r.addend.toInt == (target : Int) then some r.offset else none
  -- A slot is resolved only if a relocation or its file content names `target`.
  let names (slot : Nat) : Bool :=
    relSlots.contains slot ||
      ((elf.vaddrToSlice slot 8).bind (readU64LE · 0)).any (·.toNat == target)
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
    for off in [:avail] do
      let va := seg.pVaddr + off
      let pos := seg.pOffset + off
      if !excluded.any (fun (s, n) => s ≤ va && va < s + n) then
        let b := elf.bytes.get! pos
        if (b == 0xE8 || b == 0xE9) && off + 5 ≤ avail then
          if let some rel := readI32LE elf.bytes (pos + 1) then
            if (va : Int) + 5 + rel == (target : Int) then hits := va :: hits
        else if b == 0xFF && off + 6 ≤ avail then
          let m := elf.bytes.get! (pos + 1)
          if m == 0x15 || m == 0x25 then
            if let some rel := readI32LE elf.bytes (pos + 2) then
              let slot := ((va : Int) + 6 + rel).toNat
              if names slot then
                if let .ok t := elf.resolveGotSlot slot then
                  if t == target then hits := va :: hits
  hits.reverse

end

public section

theorem verifyX64Elf_structuralOk {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    lay.structuralOk spec = true := by
  unfold verifyX64Elf at hok
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at hok

theorem verifyX64Elf_bytes {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    verifyX64ElfBytes spec elfBytes lay = .ok () := by
  unfold verifyX64Elf at hok
  rw [verifyX64Elf_structuralOk hok] at hok
  simpa using hok

/-- Construct a valid Kraken `Host` from any structurally certified x86-64 layout. -/
@[instance_reducible]
def mkX64Host (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true) :
    Host where
  prog := lay.flatProg spec
  layout := (lay.flatLayout spec).toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    by_cases hne : lay.sortedSections spec = []
    · intro j k _
      simp [X64ElfLayout.flatProg, hne, flattenProg, Sizes.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (Const := ConstExpr) (lay.flatLayout spec)
        (.int64 0) (lay.sortedSections spec) hne rfl hst'.1.2

private theorem mkX64Host_nodup (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    (progLabels (lay.flatProg spec)).Nodup := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst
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

private theorem mem_rawSections_code (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenC : lay.codeAddrs.length = spec.codeFns.length)
    (hlenS : lay.instrSizes.length = spec.codeFns.length)
    {i : Nat} (hi : i < spec.codeFns.length) :
    x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.rawSections spec := by
  apply List.mem_append_left
  have hi' : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp [List.length_zip, hlenC, hlenS, hi]
  refine List.mem_map.mpr ⟨((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes)[i], List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_rodata (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ lay.rawSections spec := by
  apply List.mem_append_right
  apply List.mem_append_left
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_got (spec : X64ElfSpec) (lay : X64ElfLayout) {sym : Label}
    {va : Nat} (h : (sym, va) ∈ lay.gotAddrs) : x64GotFlatSec sym va ∈ lay.rawSections spec :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(sym, va), h, rfl⟩))

private theorem mem_of_lookupGot {lay : X64ElfLayout} {l : Label} {a : Nat}
    (h : lay.lookupGot l = some a) : (l, a) ∈ lay.gotAddrs := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some hp
  simp only [beq_iff_eq] at hl
  rw [← hl]
  exact List.mem_of_find?_eq_some hp

/-- A section `[.label l, …]` of the sorted sections puts `l` at the section's address. -/
private theorem label_of_headSec (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.sortedSections spec) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay hst)) l = Int64.ofNat s.vaddr := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨_, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  let host := mkX64Host spec lay hst
  let secs := lay.sortedSections spec
  obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hs
  have hinf : secs[m].prog.IsInfixAt host.prog (flatOffsetOf secs m) :=
    flat_isInfixAt (ConstExpr.int64 0) secs m hm
  have hlen0 : 0 < secs[m].prog.length := by
    change 0 < (lay.sortedSections spec)[m].prog.length
    rw [hsec_eq, hp]; simp
  have hl0 : secs[m].prog[0] = .label l := by
    change (lay.sortedSections spec)[m].prog[0]'(by rw [hsec_eq, hp]; simp) = _
    simp only [hsec_eq, hp, List.getElem_cons_zero]
  obtain ⟨hk0, hget0⟩ := isInfixAt_getElem hinf hlen0
  have hfind : host.prog.findIdx? (· = .label l) = some (flatOffsetOf secs m) := by
    simpa [Nat.add_zero] using findIdx?_label_of_nodup host.prog hnodup hk0 (hget0.trans hl0)
  have hlbl : @Kraken.Labels.label! (@instLabelsOfHost host) l =
      @Host.addrOf host (flatOffsetOf secs m) :=
    @label_eq_addrOf host l (flatOffsetOf secs m) hfind
  have haddr : @Host.addrOf host (flatOffsetOf secs m) = Int64.ofNat secs[m].vaddr := by
    have h := flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) secs rfl hflatOk hm
    rw [← Sizes.toLayout_apply] at h
    exact h
  rw [hlbl, haddr]
  change Int64.ofNat (lay.sortedSections spec)[m].vaddr = _
  rw [hsec_eq]

/-- **Layout theorem for a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns`
(`Placed`), resolves every `.rodata` label to its address in `lay.rodataAddrs`, and resolves the
GOT slot label of each symbol of `lay.gotAddrs` (`gotLabel`) to its slot's address. -/
theorem X64ElfLayout.structuralOk_layout (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l a, lay.lookupGot l = some a →
      @Kraken.Labels.label! (@instLabelsOfHost host) (gotLabel l) = Int64.ofNat a) := by
  dsimp only
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨hlenC, hlenS⟩, hlenR⟩, _⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  let host := mkX64Host spec lay hst
  let secs := lay.sortedSections spec
  refine ⟨?_, ?_, fun l a hl => ?_⟩
  · intro i hi
    have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hlenS hi)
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
      | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  · intro j hj
    have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by
      have hj' : j < lay.rodataAddrs.length := by omega
      simp [List.getD, hj']
    rw [hgetD]
    exact label_of_headSec spec lay hst ((mem_sortByVaddr _ _).mpr (mem_rawSections_rodata spec lay hlenR hj))
      (rest := [_]) rfl
  · exact label_of_headSec spec lay hst
      ((mem_sortByVaddr _ _).mpr (mem_rawSections_got spec lay (mem_of_lookupGot hl))) (rest := [_]) rfl

/-- **Layout theorem for `verifyX64Elf`.** If `verifyX64Elf` accepts `lay`, the `Host` that
`mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns` (`Placed`),
resolves every `.rodata` label to its address in `lay.rodataAddrs`, and resolves the GOT slot label
of each symbol of `lay.gotAddrs` to its slot's address. The proof uses only `lay.structuralOk spec` (`X64ElfLayout.structuralOk_layout`),
so the theorem is a fact about the layout `lay` and says nothing about `elfBytes`: the byte checks
of `verifyX64ElfBytes` (decoded instructions, `.rodata` contents, GOT relocations, segment
permissions) are executable checks that no theorem uses. -/
theorem verifyX64Elf_layout (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    let hst := verifyX64Elf_structuralOk hok
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l a, lay.lookupGot l = some a →
      @Kraken.Labels.label! (@instLabelsOfHost host) (gotLabel l) = Int64.ofNat a) :=
  X64ElfLayout.structuralOk_layout spec lay (verifyX64Elf_structuralOk hok)

/-- Soundness of the self-discovering entry point `checkLinkedElfX64`. -/
theorem checkLinkedElfX64_verify {spec : X64ElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : X64ElfLayout}
    (hok : checkLinkedElfX64 spec elfBytes entryHints = .ok lay) :
    verifyX64Elf spec elfBytes lay = .ok () := by
  unfold checkLinkedElfX64 at hok
  cases hd : discoverX64ElfLayout spec elfBytes entryHints with
  | error e => simp [hd, bind, Except.bind] at hok
  | ok lay' =>
    simp only [hd, bind, Except.bind] at hok
    cases hv : verifyX64Elf spec elfBytes lay' with
    | error e => simp [hv] at hok
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      cases u
      exact hv

end

end NativeRustcX64.BinaryBridge
