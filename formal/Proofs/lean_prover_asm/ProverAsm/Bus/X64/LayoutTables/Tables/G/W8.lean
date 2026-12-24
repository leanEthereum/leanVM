module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W7
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gV2`

`constraints`' `vec![constant(E::ZERO); 2]`: the constant's leaf from `malloc(544)` (the edge after it making the
constant a record at the frame's 56, its leaf's base the ghost 49), the vector's buffer from `malloc(48)`, and the
call `clone_subtree`: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGV2 := run code jt cutsG gV2.i gV2.S

sym_walk wGM33 := run code jt cutsG gM33.i gM33.S

sym_walk wGB33 := run code jt cutsG gB33.i gB33.S

sym_walk wGD15 := run code jt cutsG gD15.i gD15.S

sym_walk wGM34 := run code jt cutsG gM34.i gM34.S

sym_walk wGB34 := run code jt cutsG gB34.i gB34.S

/-- The frame's records from `gV2` on: those from `gBC` on, `constraints`' two forms' vector. -/
def recsV2 : List (Nat × Nat) := recsBC ++ [(848, 24)]

/-! ## The constant's leaf -/

theorem gV2_regs : wGV2.S0.reg .rsp = some (.ptr 0 0) ∧ wGV2.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gV2` to `gM33`. -/
theorem gV2_call : callOk2 [] [(.rax, 49)] [] gV2 gM33 10 wGV2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gV2_writes : (recsV2.all fun q => untouched wGV2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM33` to `gB33`: region 10. -/
theorem gM33_edge : edgeOk2 [] gM33 gB33 10 wGM33.S1 [] = true := by decide +kernel

theorem gM33_within : writesWithin wGM33.S1 [] = true := by decide +kernel

/-- The ranges the constant's leaf writes: the frame and the leaf. -/
def limC0 : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 544)]

/-- The leaf's base, region 10's, the ghost 49 past the edge. -/
def σ49 : List (Nat × Sym) := [(49, .ptr 10 0)]

/-- **The constant at the frame's 56**, from `gB33` to `gD15`, which drops region 10. -/
theorem gB33_edge : edgeOk2 σ49 gB33 gD15 10 wGB33.S0 limC0 = true := by decide +kernel

theorem gB33_within : writesWithin wGB33.S0 limC0 = true := by decide +kernel

theorem gB33_cov : (gB33.dirty ++ limC0).all (coveredP σ49 [] gB33 gD15 10) = true := by decide +kernel

theorem gB33_inline : (formWr 0 56 10 ++ constW 10).all (hasWord gB33 wGB33.S0) = true := by decide +kernel

theorem gB33_len : wroteLen wGB33.S0 10 = true := by decide +kernel

theorem gB33_writes : (recsV2.all fun q => untouched wGB33.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `zeros`' buffer and `clone_subtree` -/

theorem gD15_regs : wGD15.S0.reg .rsp = some (.ptr 0 0) ∧ wGD15.S0.reg .rdi = some (.lit 48) := by decide +kernel

/-- **`malloc(48)`**, from `gD15` to `gM34`. -/
theorem gD15_call : callOk2 [] [(.rax, 52)] [] gD15 gM34 10 wGD15.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem gD15_writes : ((recsBC ++ [(56, 24), (848, 24)]).all fun q => untouched wGD15.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **A block**, from `gM34` to `gB34`: region 10. -/
theorem gM34_edge : edgeOk2 [] gM34 gB34 10 wGM34.S1 [] = true := by decide +kernel

theorem gM34_within : writesWithin wGM34.S1 [] = true := by decide +kernel

/-- `clone_subtree`'s arguments: RDI the frame's 408, RSI the constant's leaf (the ghost 49, the root of the form at
the frame's 56, of height `0`), RDX the height `0`. -/
theorem gB34_regs : wGB34.S0.reg .rsp = some (.ptr 0 0) ∧ wGB34.S0.reg .rdi = some (.ptr 0 408) ∧
    wGB34.S0.reg .rsi = some (.var 49) ∧ wGB34.S0.reg .rdx = some (.lit 0) ∧
    hasWord gB34 wGB34.S0 ⟨0, 56, 8, .var 49⟩ = true ∧ hasWord gB34 wGB34.S0 ⟨0, 64, 8, .lit 0⟩ = true := by
  decide +kernel

/-- **`clone_subtree`**, from `gB34` to `gK`. -/
theorem gB34_call : callOk2 [] [] [] gB34 gK 11 wGB34.S0 [(0, 0, 2064)]
    ([(408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gB34_writes : ((recsBC ++ [(56, 24), (848, 24)]).all fun q => untouched wGB34.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
