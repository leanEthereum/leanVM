module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Pad
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.C.Pad
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Recs
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Recs
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Rod
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Rod
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit

/-!
# `tables`' phase C: the walks and their checks
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

sym_walk wBEnd := run code jt cutsC bEnd.i bEnd.S

sym_walk wCM := run code jt cutsC cM.i cM.S

sym_walk wCZ := run code jt cutsC cZ.i cZ.S

sym_walk wCS := run code jt cutsC cS.i cS.S

sym_walk wCL := run code jt cutsC cL.i cL.S

/-- The length and the padding's bytes, `malloc`'s argument, as ghosts 53 and 54. -/
def σC : List (Nat × Sym) := [(53, .lit lenC), (54, .lit (24 * lenC))]

/-! ## `malloc(24 · lenB)` -/

theorem bEnd_regs : wBEnd.S0.reg .rsp = some (.ptr 0 0) ∧ wBEnd.S0.reg .rdi = some (.lit (24 * lenC)) := by
  decide +kernel

/-- **`malloc` for KECCAK's padding**, from `bEnd` to `cM`. -/
theorem bEnd_call : callOk2 σC [(.rax, 48)] [] bEnd cM (10 + labsB.length) wBEnd.S0 [(0, 0, 2064)] [] [] = true :=
    by decide +kernel

theorem bEnd_cov : (bEnd.dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP σC (exOf [(.rax, 48)] []) bEnd cM (10 + labsB.length)) = true := by
  decide +kernel

theorem bEnd_writes : (rBEnd.recs.all fun q => untouched wBEnd.S0 0 q.1 q.2) = true := by decide +kernel

theorem bEnd_labs : LabsOk bEnd = true ∧ BornG bEnd = true := by decide +kernel

/-! ## The null test, `memset` -/

theorem cM_edge : edgeOk2 [] cM cZ (10 + labsB.length) wCM.S1 [] = true := by decide +kernel

theorem cM_within : writesWithin wCM.S1 [] = true := by decide +kernel

theorem cM_cov : (cM.dirty ++ []).all (coveredP [] [] cM cZ (10 + labsB.length)) = true := by decide +kernel

theorem cM_labs : LabsOk cM = true := by decide +kernel

theorem cZ_regs : wCZ.S0.reg .rsp = some (.ptr 0 0) ∧ wCZ.S0.reg .rdi = some (.var 48) ∧
    wCZ.S0.reg .rsi = some (.lit 0) ∧ wCZ.S0.reg .rdx = some (.lit (24 * lenC - 24)) := by
  decide +kernel

theorem cZ_call : callOk2 [] [] [] cZ cS (10 + labsB.length) wCZ.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem cZ_cov : (cZ.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf [] []) cZ cS) = true := by decide +kernel

theorem cZ_writes : (rBEnd.recs.all fun q => untouched wCZ.S0 0 q.1 q.2) = true := by decide +kernel

theorem cZ_labs : LabsOk cZ = true := by decide +kernel

/-! ## The padding's block a region -/

theorem cS_edge : edgeOk2 [(48, laC)] cS cL (10 + labsB.length) wCS.S0 [] = true := by decide +kernel

theorem cS_within : writesWithin wCS.S0 [] = true := by decide +kernel

theorem cS_cov : (cS.dirty ++ []).all (covered [(48, laC)] [] cS cL) = true := by decide +kernel

theorem cS_labs : LabsOk cS = true ∧ (∀ q ∈ rsGb false ++ labRs labsB, q.1 ≠ 48) ∧
    ∀ q ∈ rsGb false ++ labRs labsB, 0 < q.2 ∨ q = (22, 0) := by
  decide +kernel

/-! ## The `Table`'s header, the zero state, `keccak_f` -/

theorem cL_regs : wCL.S0.reg .rsp = some (.ptr 0 0) ∧ wCL.S0.reg .rdi = some (.ptr 0 1416) := by decide +kernel

/-- **`keccak_f`**, from `cL` to `cK`: the lanes its memory results. -/
theorem cL_call :
    callOk2 [] [] kRes cL cK cL.rs.length wCL.S0 [(0, 0, 2064), (50, 24 * lenC - 24, 24 * lenC)] [(0, 1416, 1616)]
        [] = true := by
  decide +kernel

theorem cL_cov : (cL.dirty ++ [(0, 0, 2064), (50, 24 * lenC - 24, 24 * lenC)] ++ [(0, 1416, 1616)]).all
    (covered [] (exOf [] kRes) cL cK) = true := by
  decide +kernel

/-- The leaf's words: the columns' capacity and pointer copied to the frame's 1832 and 1840, their length written at
1848, the `Flushes` copied to 1880, the state at 1416 zero. -/
theorem cL_words : copied wCL.S0 0 1832 0 384 1 = true ∧ copied wCL.S0 0 1840 0 376 1 = true ∧
    wrote wCL.S0 0 1848 (.lit lenC) = true ∧ copied wCL.S0 0 1880 0 88 6 = true ∧
    ((List.range 25).all fun j => wrote wCL.S0 0 (1416 + 8 * j) (.lit 0)) = true := by
  decide +kernel

/-- The leaf leaves the records' frame bytes and the frame's 384 and 376 alone, and zeroes the last element. -/
theorem cL_writes : (rBEnd.recs.all fun q => untouched wCL.S0 0 q.1 q.2) = true ∧
    ((List.range 3).all fun j => wrote wCL.S0 50 (24 * lenC - 24 + 8 * j) (.lit 0)) = true := by
  decide +kernel

theorem cL_labs : LabsOk cL = true ∧ BornG cL = true ∧ DirtyG cL = true ∧
    LimG cL [(0, 0, 2064), (50, 24 * lenC - 24, 24 * lenC)] = true ∧
    limG [(48, 24 * lenC)] [(0, 0, 2064), (50, 24 * lenC - 24, 24 * lenC)] labsB.length = true ∧
    cL.rs[50]? = some (48, 24 * lenC) := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
