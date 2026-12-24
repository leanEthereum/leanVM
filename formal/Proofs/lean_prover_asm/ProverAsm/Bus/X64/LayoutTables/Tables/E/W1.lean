module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.E.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols

/-!
# `tables`' phase E: the walks from `eD` to `eC3`

`named(SET_COLUMNS)` and the two `cols`: each walk's leaf and its checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wED := run code jt cutsE eD.i eD.S

sym_walk wEN := run code jt cutsE eN.i eN.S

sym_walk wEC5 := run code jt cutsE eC5.i eC5.S

/-- The three `Table`s E keeps on the frame (offset, bytes): XOR, MUL, KECCAK. -/
def recsE : List (Nat × Nat) := [(1176, 104), (1032, 104), (1832, 104)]

/-! ## `named` -/

/-- `named`'s arguments: RDI SET's columns' header (the frame's 56), RSI and RDX `SET_COLUMNS`. -/
theorem eD_regs : wED.S0.reg .rsp = some (.ptr 0 0) ∧ wED.S0.reg .rdi = some (.ptr 0 56) ∧
    wED.S0.reg .rsi = some (.label setColumnsLabel) ∧ wED.S0.reg .rdx = some (.lit 8) := by
  decide +kernel

/-- **`named`**, from `eD` to `eN`. -/
theorem eD_call : callOk2 [] [] [] eD eN 10 wED.S0 [(0, 0, 2064)] [(0, 56, 80)] [] = true := by decide +kernel

theorem eD_writes : (recsE.all fun q => untouched wED.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The two `cols` -/

/-- The first `cols`' names, as the leaf writes them at the frame's 408 (label, length). -/
def namesE5 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", 2), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", 2),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.219", 1), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.43", 3),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", 6)]

/-- The second `cols`' names. -/
def namesE3 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.221", 3), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.222", 3),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.223", 3)]

/-- The first `cols`' arguments: RDI the frame's 88, RSI the names at 408, RDX and RCX `SET_COLUMNS`. -/
theorem eN_regs : wEN.S0.reg .rsp = some (.ptr 0 0) ∧ wEN.S0.reg .rdi = some (.ptr 0 88) ∧
    wEN.S0.reg .rsi = some (.ptr 0 408) ∧ wEN.S0.reg .rdx = some (.label setColumnsLabel) ∧
    wEN.S0.reg .rcx = some (.lit 8) ∧ strsOk wEN.S0 namesE5 = true := by
  decide +kernel

/-- **The first `cols`**, from `eN` to `eC5`: its five words the ghosts 31 to 35. -/
theorem eN_call : callOk2 [] [] (colsResAt 88 5 31) eN eC5 10 wEN.S0 [(0, 0, 2064)] [(0, 88, 128)] [] = true := by
  decide +kernel

theorem eN_writes : ((recsE ++ [(56, 24)]).all fun q => untouched wEN.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `cols`' arguments: RDI the frame's 24. -/
theorem eC5_regs : wEC5.S0.reg .rsp = some (.ptr 0 0) ∧ wEC5.S0.reg .rdi = some (.ptr 0 24) ∧
    wEC5.S0.reg .rsi = some (.ptr 0 408) ∧ wEC5.S0.reg .rdx = some (.label setColumnsLabel) ∧
    wEC5.S0.reg .rcx = some (.lit 8) ∧ strsOk wEC5.S0 namesE3 = true := by
  decide +kernel

/-- **The second `cols`**, from `eC5` to `eC3`: its three words the ghosts 36 to 38. -/
theorem eC5_call :
    callOk2 [] [] (colsResAt 24 3 36) eC5 eC3 10 wEC5.S0 [(0, 0, 2064)] [(0, 24, 48)] [] = true := by
  decide +kernel

theorem eC5_writes : ((recsE ++ [(56, 24)]).all fun q => untouched wEC5.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
