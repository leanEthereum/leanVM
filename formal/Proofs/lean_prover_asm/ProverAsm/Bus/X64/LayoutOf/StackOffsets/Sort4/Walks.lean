module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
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

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okEB : edgeOkF 18 σB entry b 3 wEntry.S0 [(0, 0, 56)] = true := by decide +kernel

theorem okBC : edgeOkF 18 σC b c 7 wB.S4 [(0, 0, 56)] = true := by decide +kernel

theorem okCD : edgeOkF 18 σD c d 7 wC.S2 [(0, 0, 56)] = true := by decide +kernel

theorem okDF : edgeOkF 18 σF d f 8 wD.S2 [(0, 0, 56)] = true := by decide +kernel

theorem okX : exitOk 56 f.toCut wF.S2 (.var 16) [(0, 0, 56), (2, 0, 32)] = true := by decide +kernel

theorem outWrites : ∀ j < 4, ∀ t < 8,
    findWrite 2 (8 * j + t) wF.S2.mem = some (outW.getD j (.lit 0), t) := by decide +kernel

theorem wwE : writesWithin wEntry.S0 [(0, 0, 56)] = true := by decide +kernel

theorem wwB : writesWithin wB.S4 [(0, 0, 56)] = true := by decide +kernel

theorem wwC : writesWithin wC.S2 [(0, 0, 56)] = true := by decide +kernel

theorem wwD : writesWithin wD.S2 [(0, 0, 56)] = true := by decide +kernel

theorem wwF : writesWithin wF.S2 [(0, 0, 56), (2, 0, 32)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
