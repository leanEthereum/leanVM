module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure0

/-!
# `median3_rec`'s walks

From each cut to the next: the entry to `md` (below 8) or the first call; `k1` to the second call;
`k2` to the third; `k3` to `md`; `md` to `ms` or a panic block; `ms` to the return (two paths) or a
panic block.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wK1 := run code (jumpTable code) cuts k1.i k1.S

sym_walk wK2 := run code (jumpTable code) cuts k2.i k2.S

sym_walk wK3 := run code (jumpTable code) cuts k3.i k3.S

sym_walk wMd := run code (jumpTable code) cuts md.i md.S

sym_walk wMs := run code (jumpTable code) cuts ms.i ms.S

/-- `n / 8` and the runs' offsets `32 (n / 8)`, `56 (n / 8)`, as the code computes them. -/
def q8 : Sym := .bin .shr .W64 (.var 2) (.lit 3)

/-- The first call's ghosts. -/
def σK1 : List (Nat × Sym) :=
  [(26, q8), (27, .bin .shl .W64 q8 (.lit 5)), (28, .bin .mul .W64 q8 (.lit 56))]

/-- The second call's ghosts. -/
def σK2 : List (Nat × Sym) := [(25, .var 25), (26, .var 26), (27, .var 27), (28, .var 28)]

/-- The third call's ghosts. -/
def σK3 : List (Nat × Sym) := [(25, .var 25), (29, .var 29)]

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okEMd : edgeOkF 18 (σM (.var 5) (.var 4) (.var 3)) entry md 2 wEntry.S0 [(0, 0, 64)] = true := by
  decide +kernel

theorem okEK1 : callOk2 σK1 [(.rax, 25)] [] entry k1 2 wEntry.S1 [(0, 0, 64)] [] [] = true := by
  decide +kernel

theorem okK1K2 : callOk2 σK2 [(.rax, 29)] [] k1 k2 2 wK1.S0 [(0, 0, 64)] [] [] = true := by
  decide +kernel

theorem okK2K3 : callOk2 σK3 [(.rax, 30)] [] k2 k3 2 wK2.S0 [(0, 0, 64)] [] [] = true := by
  decide +kernel

theorem okK3Md : edgeOkF 18 (σM (.var 25) (.var 29) (.var 30)) k3 md 2 wK3.S0 [(0, 0, 64)] = true := by
  decide +kernel

theorem okMdMs : edgeOkF 18 σMM md ms 6 wMd.S2 [(0, 0, 64)] = true := by decide +kernel

theorem okX1 : exitOk 64 ms.toCut wMs.S1 (.var 16) [(0, 0, 64)] = true := by decide +kernel

theorem okX2 : exitOk 64 ms.toCut wMs.S2 (.var 16) [(0, 0, 64)] = true := by decide +kernel

/-- The first call's arguments. -/
theorem regsE1 : wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.var 5) ∧
    wEntry.S1.reg .rsi = some (.bin .add .W64 (.var 5) (.bin .shl .W64 q8 (.lit 5))) ∧
    wEntry.S1.reg .rdx = some (.bin .add .W64 (.var 5) (.bin .mul .W64 q8 (.lit 56))) ∧
    wEntry.S1.reg .rcx = some q8 ∧ wEntry.S1.reg .r8 = some (.ptr 1 0) := by decide +kernel

/-- The second call's arguments. -/
theorem regsK1 : wK1.S0.reg .rsp = some (.ptr 0 0) ∧ wK1.S0.reg .rdi = some (.var 4) ∧
    wK1.S0.reg .rsi = some (.bin .add .W64 (.var 4) (.var 27)) ∧
    wK1.S0.reg .rdx = some (.bin .add .W64 (.var 4) (.var 28)) ∧
    wK1.S0.reg .rcx = some (.var 26) ∧ wK1.S0.reg .r8 = some (.ptr 1 0) := by decide +kernel

/-- The third call's arguments. -/
theorem regsK2 : wK2.S0.reg .rsp = some (.ptr 0 0) ∧ wK2.S0.reg .rdi = some (.var 3) ∧
    wK2.S0.reg .rsi = some (.bin .add .W64 (.var 3) (.var 27)) ∧
    wK2.S0.reg .rdx = some (.bin .add .W64 (.var 3) (.var 28)) ∧
    wK2.S0.reg .rcx = some (.var 26) ∧ wK2.S0.reg .r8 = some (.ptr 1 0) := by decide +kernel

/-- The returns' results: `a`, or `c` or `b`. -/
theorem raxMs : wMs.S1.reg .rax = some (.ptr 3 0) ∧
    ∃ b, wMs.S2.reg .rax = some (.ite b (.ptr 5 0) (.ptr 4 0)) := ⟨rfl, _, rfl⟩

theorem wwE0 : writesWithin wEntry.S0 [(0, 0, 64)] = true := by decide +kernel

theorem wwE1 : writesWithin wEntry.S1 [(0, 0, 64)] = true := by decide +kernel

theorem wwK1 : writesWithin wK1.S0 [(0, 0, 64)] = true := by decide +kernel

theorem wwK2 : writesWithin wK2.S0 [(0, 0, 64)] = true := by decide +kernel

theorem wwK3 : writesWithin wK3.S0 [(0, 0, 64)] = true := by decide +kernel

theorem wwMd : writesWithin wMd.S2 [(0, 0, 64)] = true := by decide +kernel

theorem wwMs1 : writesWithin wMs.S1 [(0, 0, 64)] = true := by decide +kernel

theorem wwMs2 : writesWithin wMs.S2 [(0, 0, 64)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
