module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W4
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `tables`' phase F: the walk from `fB6` to `fP`

The leaf fills `prod(f_fp, v3_0, 0)`'s leaf, copies `col(v3_0, 0)` (the frame's 200) and `prod(f_pc, v3_0, 0)` (88)
through the frame's 408 and 432 into the array at 104 and 128, writes the third form at 152 and the alive range
`0..3` at 88, and calls `prod(f_pc, pc, 2)` into the frame's 200.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFB6 := run code jt cutsF fB6.i fB6.S

/-- `prod(f_pc, pc, 2)`'s arguments: RDI the frame's 200, RSI `f_pc` (`5`), RDX `pc` (`0`), RCX `2`. -/
theorem fB6_regs : wFB6.S0.reg .rsp = some (.ptr 0 0) ∧ wFB6.S0.reg .rdi = some (.ptr 0 200) ∧
    wFB6.S0.reg .rsi = some (.lit 5) ∧ wFB6.S0.reg .rdx = some (.lit 0) ∧ wFB6.S0.reg .rcx = some (.lit 2) := by
  decide +kernel

/-- **`prod(f_pc, pc, 2)`**, from `fB6` to `fP`, which drops the inline form's two regions. -/
theorem fB6_call : callOk2 [] [] [] fB6 fP 10 wFB6.S0 [(0, 0, 2064), (11, 0, 544)] [(0, 200, 224)] [] = true := by
  decide +kernel

/-- `prod(f_fp, v3_0, 0)`, inline: its `Form` at the frame's 152, its leaf (region 11) and its key (region 10). -/
theorem fB6_inline :
    (formW 152 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord fB6 wFB6.S0) = true := by
  decide +kernel

theorem fB6_len : wroteLen wFB6.S0 11 = true := by decide +kernel

/-- The records the leaf keeps in place: those from `fN` on. -/
theorem fB6_writes : (recsFN.all fun q => untouched wFB6.S0 0 q.1 q.2) = true := by decide +kernel

/-- Where `fB6`'s leaf moves the forms: `col(v3_0, 0)` from 200 to 104, `prod(f_pc, v3_0, 0)` from 88 to 128. -/
def ρB6 (o : Nat) : Nat := if o = 200 then 104 else if o = 88 then 128 else o

theorem fB6_moved : ([200, 88].all fun o => movedOk wFB6.S0 o (ρB6 o)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
