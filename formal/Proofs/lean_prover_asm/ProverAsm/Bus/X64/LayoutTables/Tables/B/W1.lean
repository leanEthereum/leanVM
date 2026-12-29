module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline

/-!
# `tables`' phase B: the walks from `bA` to `bC3`

The three `cols`: each walk's leaf and its checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wBA := run code jt cutsB bA.i bA.S

sym_walk wBC1 := run code jt cutsB bC1.i bC1.S

sym_walk wBC2 := run code jt cutsB bC2.i bC2.S

sym_walk wBC3 := run code jt cutsB bC3.i (withRo bC3 (labWB.filter fun w => w.r < 31)).S

/-- The columns' header, B's record before `Flushes::default()` overwrites it. -/
def recsB : List (Nat × Nat) := [(1176, 24)]

/-! ## The three `cols` -/

/-- The first `cols`' names, as the leaf writes them at the frame's 408 (label, length): `pc`, `fp`, `F`, `fill`. -/
def namesB1 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", 2), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", 2),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.267", 1), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.268", 4)]

/-- The second `cols`' names: `o_m0` to `o_m3`. -/
def namesB2 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.271", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.272", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.273", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.274", 4)]

/-- The third `cols`' names: `o_tail`, `o_b8`, `o_cap`, `o_out`. -/
def namesB3 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.275", 6), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.276", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.277", 5), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.278", 5)]

/-- The first `cols`' arguments: RDI the frame's 1416, RSI the names at 408, RDX and RCX `KECCAK_HEAD`. -/
theorem bA_regs : wBA.S0.reg .rsp = some (.ptr 0 0) ∧ wBA.S0.reg .rdi = some (.ptr 0 1416) ∧
    wBA.S0.reg .rsi = some (.ptr 0 408) ∧ wBA.S0.reg .rdx = some (.label keccakHeadLabel) ∧
    wBA.S0.reg .rcx = some (.lit keccakHeadNames.length) ∧ strsOk wBA.S0 namesB1 = true := by
  decide +kernel

/-- **The first `cols`**, from `bA` to `bC1`: its four words the ghosts 31 to 34. -/
theorem bA_call :
    callOk2 [] [] (colsResAt 1416 4 31) bA bC1 50 wBA.S0 [(0, 0, 2064)] [(0, 1416, 1448)] [] = true := by
  decide +kernel

theorem bA_writes : (recsB.all fun q => untouched wBA.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `cols`' arguments: RDI the frame's 200. -/
theorem bC1_regs : wBC1.S0.reg .rsp = some (.ptr 0 0) ∧ wBC1.S0.reg .rdi = some (.ptr 0 200) ∧
    wBC1.S0.reg .rsi = some (.ptr 0 408) ∧ wBC1.S0.reg .rdx = some (.label keccakHeadLabel) ∧
    wBC1.S0.reg .rcx = some (.lit keccakHeadNames.length) ∧ strsOk wBC1.S0 namesB2 = true := by
  decide +kernel

/-- **The second `cols`**, from `bC1` to `bC2`: its four words the ghosts 35 to 38. -/
theorem bC1_call :
    callOk2 [] [] (colsResAt 200 4 35) bC1 bC2 50 wBC1.S0 [(0, 0, 2064)] [(0, 200, 232)] [] = true := by
  decide +kernel

theorem bC1_writes : (recsB.all fun q => untouched wBC1.S0 0 q.1 q.2) = true := by decide +kernel

/-- The third `cols`' arguments: RDI the frame's 1416. -/
theorem bC2_regs : wBC2.S0.reg .rsp = some (.ptr 0 0) ∧ wBC2.S0.reg .rdi = some (.ptr 0 1416) ∧
    wBC2.S0.reg .rsi = some (.ptr 0 408) ∧ wBC2.S0.reg .rdx = some (.label keccakHeadLabel) ∧
    wBC2.S0.reg .rcx = some (.lit keccakHeadNames.length) ∧ strsOk wBC2.S0 namesB3 = true := by
  decide +kernel

/-- **The third `cols`**, from `bC2` to `bC3`: its four words the ghosts 39 to 42. -/
theorem bC2_call :
    callOk2 [] [] (colsResAt 1416 4 39) bC2 bC3 50 wBC2.S0 [(0, 0, 2064)] [(0, 1416, 1448)] [] = true := by
  decide +kernel

theorem bC2_writes : (recsB.all fun q => untouched wBC2.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `Flushes::default()` and `col(pc, 1)` -/

/-- `col`'s arguments: RDI the frame's 1416, RSI `pc` (R13), RDX `1`. -/
theorem bC3_regs : wBC3.S0.reg .rsp = some (.ptr 0 0) ∧ wBC3.S0.reg .rdi = some (.ptr 0 1416) ∧
    wBC3.S0.reg .rsi = some (.var 31) ∧ wBC3.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`col(pc, 1)`**, from `bC3` to `bC`. -/
theorem bC3_call : callOk2 [] [] [] bC3 bC 50 wBC3.S0 [(0, 0, 2064)] [(0, 1416, 1440)] [] = true := by
  decide +kernel

/-- The columns' capacity and pointer at the frame's 384 and 376 kept. -/
theorem bC3_writes : ([(384, 8), (376, 8)].all fun q => untouched wBC3.S0 0 q.1 q.2) = true := by decide +kernel

/-- `Flushes::default()` at the frame's 1176. -/
theorem bC3_fl : wroteAll wBC3.S0 (flWAt 1176) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
