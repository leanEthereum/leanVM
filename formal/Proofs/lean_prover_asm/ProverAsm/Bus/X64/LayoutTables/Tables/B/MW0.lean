module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab

/-!
# `tables`' phase B: the walk from `bytecode` to the message cells' loop

The leaf copies the cells' lanes from the label regions `.LCPI1172_6` to `.LCPI1172_21` to the frame (`laneW`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The label regions' words the walk from `bBC` reads: `.LCPI1172_6` to `.LCPI1172_21`. -/
def roBBC : List Write := labWB.filter fun w => 31 ≤ w.r ∧ w.r < 48

sym_walk wBBC := run code jt cutsBM bBC.i (withRo bBC roBBC).S

theorem bBC_edge : edgeOk2 [] bBC (mH 0) 50 wBBC.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem bBC_within : writesWithin wBBC.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem bBC_cov : (bBC.dirty ++ [(0, 0, 2064)]).all (coveredP [] [] bBC (mH 0) 50) = true := by decide +kernel

theorem bBC_writes : (recsBL.all fun q => untouched wBBC.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
