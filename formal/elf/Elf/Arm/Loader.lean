module

public import Elf.Arm.BinaryBridge
public import Elf.Arm.ByteMachine

/-!
# The code memory of a loaded static AArch64 ELF

`loadMem` is the loader model: the memory that loading an ELF64 file gives, each byte of each
`PT_LOAD` segment at its virtual address, and zero where a segment's memory is longer than its
file contents. It is trusted as the model of how a kernel maps a static executable, and it reads
the file through the parser `NativeRustc.Binary.Elf64.parse`, which is trusted with it.

The model is of static executables only. `isStaticExec` is the check that a file is one: an
`ET_EXEC` with no `PT_INTERP`, no `PT_DYNAMIC` and no relocation. Nothing here models a dynamic
loader, which maps a file at another base and rewrites the words its relocations name.

`strictCodeOk` is the check that a file holds the functions of a specification at the addresses of
a layout: the code half of `verifyArmElfBytes`, with no label left unresolved and no relaxed `ADRP`
pair, under the label table of the layout.

This file holds definitions only.
-/

namespace NativeRustcArm.Loader

open NativeRustc.Binary.Elf64 NativeRustc.Binary.Arm
open NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine

@[expose] public section

/-- Whether `f` is a static executable: an `ET_EXEC` with no `PT_INTERP`, no `PT_DYNAMIC` and no
relocation. A kernel maps the `PT_LOAD` segments of such a file at their addresses and nothing
rewrites them before the entry point runs. -/
def isStaticExec (f : File) : Bool :=
  f.ehdr.eType == ET_EXEC && !f.phdrs.any (·.pType == PT_INTERP) &&
    !f.phdrs.any (·.pType == PT_DYNAMIC) && f.relas.isEmpty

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

end

end NativeRustcArm.Loader
