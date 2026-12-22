module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure02

/-!
# `sort4_stable`'s walks

From each cut to the next: the entry to `b`; `b` to `c` or a panic block; `c` to `d` or a panic
block; `d` to `f` or a panic block; `f` to the return or a panic block.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wB := run code (jumpTable code) cuts b.i b.S

sym_walk wC := run code (jumpTable code) cuts c.i c.S

sym_walk wD := run code (jumpTable code) cuts d.i d.S

sym_walk wF := run code (jumpTable code) cuts f.i f.S

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
