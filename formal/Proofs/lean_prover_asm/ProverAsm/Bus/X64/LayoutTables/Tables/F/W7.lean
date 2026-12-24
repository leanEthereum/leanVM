module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W6

/-!
# `tables`' phase F: the walks of `Form::sum` (`fB8` to `fT1`)

`fB8`'s leaf fills `prod(f_fp, fp, 0)`'s leaf (its `Form` at the frame's 552), moves `prod(f_pc, pc, 2)` from 200 to
528, starts the accumulator `Form::default()` at 24 and copies it to 200, the first element from 104 to 224, and
calls `add` into 280. Each later walk copies the sum from 280 to 24 and on to 200, the next element to 224, and calls
`add` again; `fS3`'s moves the second array's two forms from 528 and 552 to 104 and 128 first.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFB8 := run code jt cutsF fB8.i fB8.S

sym_walk wFS1 := run code jt cutsF fS1.i fS1.S

sym_walk wFS2 := run code jt cutsF fS2.i fS2.S

sym_walk wFS3 := run code jt cutsF fS3.i fS3.S

sym_walk wFT1 := run code jt cutsF fT1.i fT1.S

/-- `add`'s writes: the result at the frame's `od`, the two operands at `os` and `ox`. -/
def addWAt (od os ox : Nat) : List (Nat × Nat × Nat) :=
  [(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)

/-- `Form::sum`'s `add`s here: the result at the frame's 280, the two operands at 200 and 224. -/
abbrev addW : List (Nat × Nat × Nat) := addWAt 280 200 224

/-- `<Form as Add>::add`'s arguments: RDI the frame's `od`, RSI `os`, RDX `ox`. -/
abbrev AddRegsAt (od os ox : Nat) (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 od) ∧ S.reg .rsi = some (.ptr 0 os) ∧
    S.reg .rdx = some (.ptr 0 ox)

/-- Those of `Form::sum`'s `add`s here: RDI the frame's 280, RSI 200, RDX 224. -/
abbrev AddRegs (S : SState) : Prop := AddRegsAt 280 200 224 S

/-! ## `fB8` -/

/-- Where `fB8`'s leaf moves the forms: the first element from 104 to 224, `prod(f_pc, pc, 2)` from 200 to 528. -/
def ρB8 (o : Nat) : Nat := if o = 104 then 224 else if o = 200 then 528 else o

theorem fB8_regs : AddRegs wFB8.S0 := by decide +kernel

/-- **`add`**, from `fB8` to `fS1`, which drops the inline form's two regions. -/
theorem fB8_call : callOk2 [] [] [] fB8 fS1 10 wFB8.S0 [(0, 0, 2064), (11, 0, 544)] addW [] = true := by decide +kernel

theorem fB8_cov : (fB8.dirty ++ [(0, 0, 2064), (11, 0, 544)] ++ addW).all (coveredP [] (exOf [] []) fB8 fS1 10) = true :=
  by decide +kernel

/-- `prod(f_fp, fp, 0)`, inline: its `Form` at the frame's 552, its leaf (region 11) and its key (region 10). -/
theorem fB8_inline :
    (formW 552 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.lit 1, .lit 6]).all (hasWord fB8 wFB8.S0) = true := by
  decide +kernel

theorem fB8_len : wroteLen wFB8.S0 11 = true := by decide +kernel

/-- `Form::default()` at the frame's 200: no root, length `0`. -/
theorem fB8_empty : ([⟨0, 200, 8, .lit 0⟩, ⟨0, 216, 8, .lit 0⟩] : List Write).all (hasWord fB8 wFB8.S0) = true := by
  decide +kernel

theorem fB8_writes : (recsFN.all fun q => untouched wFB8.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB8_moved : ([104, 128, 152, 200].all fun o => movedOk wFB8.S0 o (ρB8 o)) = true := by decide +kernel

/-! ## The first loop -/

/-- Where `fS1`'s and `fS2`'s leaves move the forms: the sum from 280 to 200, the element at `e` to 224. -/
def ρS (e o : Nat) : Nat := if o = 280 then 200 else if o = e then 224 else o

theorem fS1_regs : AddRegs wFS1.S0 := by decide +kernel

theorem fS1_call : callOk2 [] [] [] fS1 fS2 10 wFS1.S0 [(0, 0, 2064)] addW [] = true := by decide +kernel

theorem fS1_cov : (fS1.dirty ++ [(0, 0, 2064)] ++ addW).all (coveredP [] (exOf [] []) fS1 fS2 10) = true := by
  decide +kernel

theorem fS1_writes : (recsFN.all fun q => untouched wFS1.S0 0 q.1 q.2) = true := by decide +kernel

theorem fS1_moved : ([128, 152, 528, 552, 280].all fun o => movedOk wFS1.S0 o (ρS 128 o)) = true := by decide +kernel

theorem fS2_regs : AddRegs wFS2.S0 := by decide +kernel

theorem fS2_call : callOk2 [] [] [] fS2 fS3 10 wFS2.S0 [(0, 0, 2064)] addW [] = true := by decide +kernel

theorem fS2_cov : (fS2.dirty ++ [(0, 0, 2064)] ++ addW).all (coveredP [] (exOf [] []) fS2 fS3 10) = true := by
  decide +kernel

theorem fS2_writes : (recsFN.all fun q => untouched wFS2.S0 0 q.1 q.2) = true := by decide +kernel

theorem fS2_moved : ([152, 528, 552, 280].all fun o => movedOk wFS2.S0 o (ρS 152 o)) = true := by decide +kernel

/-! ## The second loop -/

/-- Where `fS3`'s leaf moves the forms: the sum from 280 to 200, the second array's from 528 (through 104) to 224
and from 552 to 128. -/
def ρS3 (o : Nat) : Nat := if o = 280 then 200 else if o = 528 then 224 else if o = 552 then 128 else o

theorem fS3_regs : AddRegs wFS3.S0 := by decide +kernel

theorem fS3_call : callOk2 [] [] [] fS3 fT1 10 wFS3.S0 [(0, 0, 2064)] addW [] = true := by decide +kernel

theorem fS3_cov : (fS3.dirty ++ [(0, 0, 2064)] ++ addW).all (coveredP [] (exOf [] []) fS3 fT1 10) = true := by
  decide +kernel

theorem fS3_writes : (recsFN.all fun q => untouched wFS3.S0 0 q.1 q.2) = true := by decide +kernel

theorem fS3_moved : ([528, 552, 280].all fun o => movedOk wFS3.S0 o (ρS3 o)) = true := by decide +kernel

theorem fT1_regs : AddRegs wFT1.S0 := by decide +kernel

theorem fT1_call : callOk2 [] [] [] fT1 fT2 10 wFT1.S0 [(0, 0, 2064)] addW [] = true := by decide +kernel

theorem fT1_cov : (fT1.dirty ++ [(0, 0, 2064)] ++ addW).all (coveredP [] (exOf [] []) fT1 fT2 10) = true := by
  decide +kernel

theorem fT1_writes : (recsFN.all fun q => untouched wFT1.S0 0 q.1 q.2) = true := by decide +kernel

theorem fT1_moved : ([128, 280].all fun o => movedOk wFT1.S0 o (ρS 128 o)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
