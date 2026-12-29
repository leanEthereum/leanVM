module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormIntoIter2
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormIntoIter2

/-!
# The drop glue of `array::IntoIter<Option<Form>, 3>`, on an empty range: its cut and walk

The glue (`ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code`) pushes six registers, takes 24 bytes of locals, and
loads the alive range's `start` and `end` (the iterator's words 0 and 8, at RDI). The walk from the entry (`wE`)
stops at the loop over the range (directive 21, leaf 0) when `end` and `start` differ, and else returns (leaf 1).

The entry's regions: the frame (region 0, 72 bytes below the return address) and the iterator's 16 bytes (region 1,
RDI, read-only).
-/

namespace ProverAsm.Bus.X64.LayoutTables.IterDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormIntoIter2

set_option Elab.async false

@[expose] public section

/-- The entry: the frame and the iterator's range. -/
def entry : Cut2 := Cut2.entry 72 [(Reg64.rdi.idx, 16)] [] [] 0 [1]

/-- The cuts' directives. -/
def cuts : List Nat := [21]

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

/-! ## The checks -/

/-- The return: the frame's 72 bytes the only writes. -/
theorem e1_exit : exitOk 72 entry.toCut wE.S1 (.var 16) [(0, 0, 72)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.IterDrop
