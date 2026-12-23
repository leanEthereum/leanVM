module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W5

/-!
# `tables`' phase E: the walks from `eB12` to `eV`

The leaf from `eB12` writes the constant's leaf into the operands' buffer at 96, copies the four forms into it and
writes the vector's header at the frame's 920; then `bytecode`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wEB12 := run code jt cutsE eB12.i eB12.S

sym_walk wEV := run code jt cutsE eV.i eV.S

/-- The operands' frame offsets: `col(o, 0)`, `col(k_0, 0)`, `col(k_1, 0)`, `col(k_2, 0)`. -/
def opsOE : List Nat := [280, 200, 920, 408]

/-- **The operands a record at the frame's 920**, from `eB12` to `eV`, which drops regions 10 and 11. -/
theorem eB12_edge : edgeOk2 [] eB12 eV 10 wEB12.S0 limV = true := by decide +kernel

theorem eB12_within : writesWithin wEB12.S0 limV = true := by decide +kernel

theorem eB12_cov : (eB12.dirty ++ limV).all (coveredP [] [] eB12 eV 10) = true := by decide +kernel

/-- The constant's leaf (region 11), its `Form` the buffer's fifth (at 96), the vector's header. -/
theorem eB12_words :
    (formWr 10 96 11 ++ constW 11 ++
      [(⟨0, 920, 8, .lit 5⟩ : Write), ⟨0, 928, 8, .ptr 10 0⟩, ⟨0, 936, 8, .lit 5⟩]).all
      (hasWord eB12 wEB12.S0) = true := by
  decide +kernel

theorem eB12_len : wroteLen wEB12.S0 11 = true := by decide +kernel

/-- The four forms copied into the buffer: each one's root and length, its height `0`. -/
theorem eB12_copies : (List.range 4).all (fun i => copied wEB12.S0 10 (24 * i) 0 (opsOE.getD i 0) 1 &&
    copied wEB12.S0 10 (24 * i + 16) 0 (opsOE.getD i 0 + 16) 1 && wrote wEB12.S0 10 (24 * i + 8) (.lit 0)) = true := by
  decide +kernel

/-- The four forms' height words on the frame, `0`, as the cut knows them. -/
theorem eB12_known : (opsOE.all fun o => eB12.words.contains ⟨0, o + 8, 8, .lit 0⟩) = true := by decide +kernel

theorem eB12_writes : (recsEL.all fun q => untouched wEB12.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `bytecode` -/

/-- `bytecode`'s arguments: RDI SET's `Flushes` (the frame's 88), RSI `pc`, RDX `cnt_bc`, RCX `OP_SET`, R8 the
operands (the frame's 920). -/
theorem eV_regs : wEV.S0.reg .rsp = some (.ptr 0 0) ∧ wEV.S0.reg .rdi = some (.ptr 0 88) ∧
    wEV.S0.reg .rsi = some (.var 31) ∧ wEV.S0.reg .rdx = some (.var 35) ∧ wEV.S0.reg .rcx = some (.lit 2) ∧
    wEV.S0.reg .r8 = some (.ptr 0 920) := by
  decide +kernel

/-- **`bytecode`**, from `eV` to `eBC`. -/
theorem eV_call : callOk2 [] [] [] eV eBC 10 wEV.S0 [(0, 0, 2064)]
    ([(88, 48), (920, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem eV_writes : ((recsEL ++ [(920, 24)]).all fun q => untouched wEV.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
