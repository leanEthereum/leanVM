module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::memory`'s walks: `constant(SEP_MEM)` and `col(count, 1)`

From the entry: `malloc(544)` (`entry` to `m1`), its null test (`m1` to `b1`), the leaf that builds
`constant(SEP_MEM)` at the frame's 32 in region 6 and copies the address to the frame's 56 (`b1` to `x1`), and
`col(count, 1)` into the frame's 128 (`x1` to `c1`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemory ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr constW hasWord wroteLen)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wM1 := run code (jumpTable code) cuts m1.i m1.S

sym_walk wB1 := run code (jumpTable code) cuts b1.i b1.S

sym_walk wX1 := run code (jumpTable code) cuts x1.i x1.S

theorem entry_regs : wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

/-- **`malloc(544)`**, from the entry to `m1`. -/
theorem entry_call : callOk2 [] [(.rax, 50)] [] entry m1 6 wEntry.S0 [(0, 0, 208)] [] [] = true := by
  decide +kernel

/-- **A block**, from `m1` to `b1`: region 6. -/
theorem m1_edge : edgeOk2 [] m1 b1 6 wM1.S1 [] = true := by decide +kernel

theorem m1_within : writesWithin wM1.S1 [] = true := by decide +kernel

/-- **`constant(SEP_MEM)` and the address copied**, from `b1` to `x1`: the leaf writes the form at the frame's 32,
its leaf in region 6 and the address's words at the frame's 56 (the ghosts 22 to 24); the edge drops region 6. -/
theorem b1_edge : edgeOk2 addrLoads b1 x1 6 wB1.S0 [(0, 0, 208), (6, 0, 544)] = true := by decide +kernel

theorem b1_within : writesWithin wB1.S0 [(0, 0, 208), (6, 0, 544)] = true := by decide +kernel

theorem b1_const : (formWr 0 32 6 ++ constW 6 (2, 0, 0)).all (hasWord b1 wB1.S0) = true := by decide +kernel

theorem b1_len : wroteLen wB1.S0 6 = true := by decide +kernel

/-- `col(count, 1)`'s arguments: RDI the frame's 128, RSI `count` (ghost 3), RDX `1`. -/
theorem x1_regs : wX1.S0.reg .rsp = some (.ptr 0 0) ∧ wX1.S0.reg .rdi = some (.ptr 0 128) ∧
    wX1.S0.reg .rsi = some (.var 3) ∧ wX1.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`col(count, 1)`**, from `x1` to `c1`. -/
theorem x1_call : callOk2 [] [] [] x1 c1 6 wX1.S0 [(0, 0, 208)] [(0, 128, 152)] [] = true := by decide +kernel

theorem x1_writes : ([(32, 24)].all fun q => untouched wX1.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Memory
