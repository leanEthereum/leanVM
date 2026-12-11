module

public import Elf.Arm.BinaryBridge
public import Elf.Arm.ByteMachine

/-!
# The code memory of a loaded static AArch64 ELF

`loadMem` is the loader model: the memory that loading an ELF64 file gives, each byte of each
`PT_LOAD` segment at its virtual address, and zero where a segment's memory is longer than its
file contents. It is trusted as the model of how a kernel maps a static executable, and it reads
the file through the parser `NativeRustc.Binary.Elf64.parse`, which is trusted with it.

The model is of static executables only. `isStaticExec` is the check that a file is one: an AArch64
`ET_EXEC` with no `PT_INTERP`, no `PT_DYNAMIC` and no relocation. Nothing here models a dynamic
loader, which maps a file at another base and rewrites the words its relocations name. No proof
uses `isStaticExec`: it is the condition under which `loadMem` is a model of what a kernel does, and
a statement about `loadMem f` takes it as a hypothesis to say so.

`strictCodeOk` is the check that a file holds the functions of a specification at the addresses of
a layout: the code half of `verifyArmElfBytes`, with no label left unresolved and no relaxed `ADRP`
pair, under the label table of the layout. `strictRodataOk` is the `.rodata` half: the file holds
each table of the specification at its address, in a readable segment that is not writable.
`strictFileOk` is both.

The machine of `Elf.Arm.ByteMachine` keeps code and data apart: `loadMem f` is its code memory, and
its loads read Kraken's data memory. `DataFromFile` says of a data memory that, on a range of
addresses, it holds the bytes of the loaded file. It is how a statement says that a table the code
reads is the one in the file: the loader model for data, on that range.

This file holds definitions only.
-/

namespace NativeRustcArm.Loader

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine

@[expose] public section

/-- Whether `f` is a static AArch64 executable: an `ET_EXEC` for `EM_AARCH64` with no `PT_INTERP`,
no `PT_DYNAMIC` and no relocation. A kernel maps the `PT_LOAD` segments of such a file at their
addresses and nothing rewrites them before the entry point runs. -/
def isStaticExec (f : File) : Bool :=
  f.ehdr.eType == ET_EXEC && f.ehdr.eMachine == EM_AARCH64 &&
    !f.phdrs.any (·.pType == PT_INTERP) && !f.phdrs.any (·.pType == PT_DYNAMIC) && f.relas.isEmpty

/-- The byte that the segment `p` of `f` maps at the address `a`: the file's byte within the
segment's file contents, zero in the rest of its memory, and nothing outside the segment. -/
def segByte (f : File) (p : Phdr) (a : Nat) : Option UInt8 :=
  if p.pVaddr ≤ a ∧ a < p.pVaddr + p.pMemsz then
    if a < p.pVaddr + p.pFilesz then
      if h : p.pOffset + (a - p.pVaddr) < f.bytes.size then
        some (f.bytes.get (p.pOffset + (a - p.pVaddr)) h)
      else none
    else some 0
  else none

/-- **The loader model.** The memory of the loaded file `f`: at each address, the byte of the first
`PT_LOAD` segment that maps it. -/
def loadMem (f : File) : CodeMem := fun a =>
  f.loadSegments.findSome? fun p => segByte f p a

/-- Whether `f` holds each function of `spec` at its address in `lay`: the `PT_LOAD` segments are
disjoint, `lay` passes the structural checks, and each function's bytes lie in an executable segment
that is not writable and `matchArmProgram` accepts them under the label table of `lay`, with no
label left unresolved and no relaxed `ADRP` pair. -/
def strictCodeOk (spec : ArmElfSpec) (f : File) (lay : ArmElfLayout) : Bool :=
  f.loadSegmentsDisjoint AARCH64_PAGE_SIZE && lay.structuralOk spec &&
    (spec.codeFns.zip lay.codeAddrs).all fun p =>
      f.isExecNonWritable p.2 (countArmInstrs p.1.2 * 4) &&
        match f.vaddrToSlice p.2 (countArmInstrs p.1.2 * 4) with
        | some slice =>
          (matchArmProgram slice p.2 p.1.2 (tableLookup (lay.labelTable spec)) (fun _ => false)
            false).isOk
        | none => false

/-- Whether `f` holds each table of `spec` at its address in `lay`: the `.rodata` half of
`verifyArmElfBytes`. The bytes of the table lie in a readable segment that is not writable, and the
file holds them there. A table of no bytes has nothing to check. -/
def strictRodataOk (spec : ArmElfSpec) (f : File) (lay : ArmElfLayout) : Bool :=
  (spec.rodataSecs.zip lay.rodataAddrs).all fun p =>
    p.1.2.isEmpty ||
      (f.isReadOnly p.2 p.1.2.length &&
        match f.vaddrToSlice p.2 p.1.2.length with
        | some slice => slice.data.toList == p.1.2
        | none => false)

/-- Whether `f` holds the functions and the tables of `spec` at their addresses in `lay`:
`strictCodeOk` and `strictRodataOk`. -/
def strictFileOk (spec : ArmElfSpec) (f : File) (lay : ArmElfLayout) : Bool :=
  strictCodeOk spec f lay && strictRodataOk spec f lay

/-- The data memory `d` holds, at each of the `n` addresses from `a`, the byte of the loaded file
`f` (`loadMem`). This is the loader model for data, on one range: a kernel that maps `f` leaves the
bytes of a segment that is not writable in memory, where a load reads them. -/
def DataFromFile (f : File) (d : DataMem) (a n : Nat) : Prop :=
  ∀ i, i < n → d.get? (BitVec.ofNat 64 (a + i)) = loadMem f (a + i)

end

end NativeRustcArm.Loader
