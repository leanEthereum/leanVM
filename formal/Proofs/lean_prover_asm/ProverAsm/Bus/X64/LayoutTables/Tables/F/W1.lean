module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols

/-!
# `tables`' phase F: the walks from `fE` to `fC3`

`named(DEREF_COLUMNS)` and the two `cols`: each walk's leaf and its checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFE := run code jt cutsF fE.i fE.S

sym_walk wFN := run code jt cutsF fN.i fN.S

sym_walk wFC4 := run code jt cutsF fC4.i fC4.S

/-- The four `Table`s F keeps on the frame (offset, bytes): XOR, MUL, SET, KECCAK. -/
def recsF : List (Nat × Nat) := [(1176, 104), (1032, 104), (920, 104), (1832, 104)]

/-! ## `named` -/

/-- `named`'s arguments: RDI DEREF's columns' header (the frame's 848), RSI and RDX `DEREF_COLUMNS`. -/
theorem fE_regs : wFE.S0.reg .rsp = some (.ptr 0 0) ∧ wFE.S0.reg .rdi = some (.ptr 0 848) ∧
    wFE.S0.reg .rsi = some (.label derefColumnsLabel) ∧ wFE.S0.reg .rdx = some (.lit 15) := by
  decide +kernel

/-- **`named`**, from `fE` to `fN`. -/
theorem fE_call : callOk2 [] [] [] fE fN 10 wFE.S0 [(0, 0, 2064)] [(0, 848, 872)] [] = true := by decide +kernel

theorem fE_writes : (recsF.all fun q => untouched wFE.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The two `cols` -/

/-- The first `cols`' names, as the leaf writes them at the frame's 408 (label, length). -/
def names4 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.263", 7), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.264", 10),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.265", 9), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", 6)]

/-- The second `cols`' names. -/
def names3 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.260", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.261", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.262", 4)]

/-- The first `cols`' arguments: RDI the frame's 88, RSI the names at 408, RDX and RCX `DEREF_COLUMNS`. -/
theorem fN_regs : wFN.S0.reg .rsp = some (.ptr 0 0) ∧ wFN.S0.reg .rdi = some (.ptr 0 88) ∧
    wFN.S0.reg .rsi = some (.ptr 0 408) ∧ wFN.S0.reg .rdx = some (.label derefColumnsLabel) ∧
    wFN.S0.reg .rcx = some (.lit 15) ∧ strsOk wFN.S0 names4 = true := by
  decide +kernel

/-- **The first `cols`**, from `fN` to `fC4`: its four words the ghosts 31 to 34. -/
theorem fN_call : callOk2 [] [] (colsResAt 88 4 31) fN fC4 10 wFN.S0 [(0, 0, 2064)] [(0, 88, 120)] [] = true := by
  decide +kernel

theorem fN_writes : ((recsF ++ [(848, 24)]).all fun q => untouched wFN.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `cols`' arguments: RDI the frame's 824. -/
theorem fC4_regs : wFC4.S0.reg .rsp = some (.ptr 0 0) ∧ wFC4.S0.reg .rdi = some (.ptr 0 824) ∧
    wFC4.S0.reg .rsi = some (.ptr 0 408) ∧ wFC4.S0.reg .rdx = some (.label derefColumnsLabel) ∧
    wFC4.S0.reg .rcx = some (.lit 15) ∧ strsOk wFC4.S0 names3 = true := by
  decide +kernel

/-- **The second `cols`**, from `fC4` to `fC3`: its three words the ghosts 35 to 37. -/
theorem fC4_call :
    callOk2 [] [] (colsResAt 824 3 35) fC4 fC3 10 wFC4.S0 [(0, 0, 2064)] [(0, 824, 848)] [] = true := by
  decide +kernel

theorem fC4_writes : ((recsF ++ [(848, 24)]).all fun q => untouched wFC4.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
