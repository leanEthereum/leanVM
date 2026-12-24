module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W5
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gBC`

The three `memory_cols(prod(fp, o, 0), cnt, &[v])`: each one's address built inline (a key's buffer and a leaf from
`malloc`, the edge after the form dropping their regions), the column `v` written at the frame's 200, and the call:
each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGBC := run code jt cutsG gBC.i gBC.S

sym_walk wGM18 := run code jt cutsG gM18.i gM18.S

sym_walk wGB18 := run code jt cutsG gB18.i gB18.S

sym_walk wGM19 := run code jt cutsG gM19.i gM19.S

sym_walk wGB19 := run code jt cutsG gB19.i gB19.S

sym_walk wGD8 := run code jt cutsG gD8.i gD8.S

sym_walk wGMC1 := run code jt cutsG gMC1.i gMC1.S

sym_walk wGM20 := run code jt cutsG gM20.i gM20.S

sym_walk wGB20 := run code jt cutsG gB20.i gB20.S

sym_walk wGM21 := run code jt cutsG gM21.i gM21.S

sym_walk wGB21 := run code jt cutsG gB21.i gB21.S

sym_walk wGD9 := run code jt cutsG gD9.i gD9.S

sym_walk wGMC2 := run code jt cutsG gMC2.i gMC2.S

sym_walk wGM22 := run code jt cutsG gM22.i gM22.S

sym_walk wGB22 := run code jt cutsG gB22.i gB22.S

sym_walk wGM23 := run code jt cutsG gM23.i gM23.S

sym_walk wGB23 := run code jt cutsG gB23.i gB23.S

sym_walk wGD10 := run code jt cutsG gD10.i gD10.S

/-- A two-column key's larger column as `cmovbe` computes it: `y` when `x ≤ y`, else `x`. -/
def maxV' (x y : Nat) : Sym :=
  .ite (.or (.cmp .ult .W64 (.var x) (.var y)) (.cmp .eq .W64 (.var x) (.var y))) (.var y) (.var x)

/-- The frame's records from `gBC` on: the tables, JUMP's columns and its `Flushes`. -/
def recsBC : List (Nat × Nat) := recsS

/-! ## `memory_cols(prod(fp, o_c, 0), …)` -/

theorem gBC_regs : wGBC.S0.reg .rsp = some (.ptr 0 0) ∧ wGBC.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `gBC` to `gM18`. -/
theorem gBC_call : callOk2 [] [(.rax, 48)] [] gBC gM18 10 wGBC.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gBC_writes : (recsBC.all fun q => untouched wGBC.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM18` to `gB18`: region 10. -/
theorem gM18_edge : edgeOk2 [] gM18 gB18 10 wGM18.S1 [] = true := by decide +kernel

theorem gM18_within : writesWithin wGM18.S1 [] = true := by decide +kernel

theorem gB18_regs : wGB18.S0.reg .rsp = some (.ptr 0 0) ∧ wGB18.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB18` to `gM19`: the key's words the ghosts 50, 51. -/
theorem gB18_call : callOk2 [(50, minV 33 32), (51, maxV' 33 32)] [(.rax, 49)] [] gB18 gM19 11 wGB18.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB18_writes : (recsBC.all fun q => untouched wGB18.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM19` to `gB19`: region 11. -/
theorem gM19_edge : edgeOk2 [] gM19 gB19 11 wGM19.S1 [] = true := by decide +kernel

theorem gM19_within : writesWithin wGM19.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB19` to `gD8`, which drops regions 10 and 11. -/
theorem gB19_edge : edgeOk2 [] gB19 gD8 10 wGB19.S0 limF = true := by decide +kernel

theorem gB19_within : writesWithin wGB19.S0 limF = true := by decide +kernel

theorem gB19_cov : (gB19.dirty ++ limF).all (coveredP [] [] gB19 gD8 10) = true := by decide +kernel

theorem gB19_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB19 wGB19.S0) = true := by
  decide +kernel

theorem gB19_len : wroteLen wGB19.S0 11 = true := by decide +kernel

theorem gB19_writes : (recsBC.all fun q => untouched wGB19.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI JUMP's `Flushes` (the frame's 280), RSI the address (the frame's 408), RDX the
counter, RCX the columns (the frame's 200, the column `v`), R8 their number `1`. -/
theorem gD8_regs : wGD8.S0.reg .rsp = some (.ptr 0 0) ∧ wGD8.S0.reg .rdi = some (.ptr 0 280) ∧
    wGD8.S0.reg .rsi = some (.ptr 0 408) ∧ wGD8.S0.reg .rdx = some (.var 40) ∧
    wGD8.S0.reg .rcx = some (.ptr 0 200) ∧ wGD8.S0.reg .r8 = some (.lit 1) ∧
    wrote wGD8.S0 0 200 (.var 36) = true := by
  decide +kernel

/-- **`memory_cols`**, from `gD8` to `gMC1`. -/
theorem gD8_call : callOk2 [] [] [] gD8 gMC1 10 wGD8.S0 [(0, 0, 2064)]
    ([(280, 48), (408, 24), (200, 8)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`. -/
theorem gD8_ht : hasWord gD8 wGD8.S0 ⟨0, 416, 8, .lit 0⟩ = true := by decide +kernel

theorem gD8_writes : ((recsBC ++ [(408, 24)]).all fun q => untouched wGD8.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `memory_cols(prod(fp, o_d, 0), …)` -/

theorem gMC1_regs : wGMC1.S0.reg .rsp = some (.ptr 0 0) ∧ wGMC1.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `gMC1` to `gM20`. -/
theorem gMC1_call : callOk2 [] [(.rax, 48)] [] gMC1 gM20 10 wGMC1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gMC1_writes : (recsBC.all fun q => untouched wGMC1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM20` to `gB20`: region 10. -/
theorem gM20_edge : edgeOk2 [] gM20 gB20 10 wGM20.S1 [] = true := by decide +kernel

theorem gM20_within : writesWithin wGM20.S1 [] = true := by decide +kernel

theorem gB20_regs : wGB20.S0.reg .rsp = some (.ptr 0 0) ∧ wGB20.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB20` to `gM21`: the key's words the ghosts 50, 51. -/
theorem gB20_call : callOk2 [(50, minV 34 32), (51, maxV' 34 32)] [(.rax, 49)] [] gB20 gM21 11 wGB20.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB20_writes : (recsBC.all fun q => untouched wGB20.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM21` to `gB21`: region 11. -/
theorem gM21_edge : edgeOk2 [] gM21 gB21 11 wGM21.S1 [] = true := by decide +kernel

theorem gM21_within : writesWithin wGM21.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB21` to `gD9`, which drops regions 10 and 11. -/
theorem gB21_edge : edgeOk2 [] gB21 gD9 10 wGB21.S0 limF = true := by decide +kernel

theorem gB21_within : writesWithin wGB21.S0 limF = true := by decide +kernel

theorem gB21_cov : (gB21.dirty ++ limF).all (coveredP [] [] gB21 gD9 10) = true := by decide +kernel

theorem gB21_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB21 wGB21.S0) = true := by
  decide +kernel

theorem gB21_len : wroteLen wGB21.S0 11 = true := by decide +kernel

theorem gB21_writes : (recsBC.all fun q => untouched wGB21.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI JUMP's `Flushes` (the frame's 280), RSI the address (the frame's 408), RDX the
counter, RCX the columns (the frame's 200, the column `v`), R8 their number `1`. -/
theorem gD9_regs : wGD9.S0.reg .rsp = some (.ptr 0 0) ∧ wGD9.S0.reg .rdi = some (.ptr 0 280) ∧
    wGD9.S0.reg .rsi = some (.ptr 0 408) ∧ wGD9.S0.reg .rdx = some (.var 41) ∧
    wGD9.S0.reg .rcx = some (.ptr 0 200) ∧ wGD9.S0.reg .r8 = some (.lit 1) ∧
    wrote wGD9.S0 0 200 (.var 37) = true := by
  decide +kernel

/-- **`memory_cols`**, from `gD9` to `gMC2`. -/
theorem gD9_call : callOk2 [] [] [] gD9 gMC2 10 wGD9.S0 [(0, 0, 2064)]
    ([(280, 48), (408, 24), (200, 8)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`. -/
theorem gD9_ht : hasWord gD9 wGD9.S0 ⟨0, 416, 8, .lit 0⟩ = true := by decide +kernel

theorem gD9_writes : ((recsBC ++ [(408, 24)]).all fun q => untouched wGD9.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `memory_cols(prod(fp, o_f, 0), …)` -/

theorem gMC2_regs : wGMC2.S0.reg .rsp = some (.ptr 0 0) ∧ wGMC2.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `gMC2` to `gM22`. -/
theorem gMC2_call : callOk2 [] [(.rax, 48)] [] gMC2 gM22 10 wGMC2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gMC2_writes : (recsBC.all fun q => untouched wGMC2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM22` to `gB22`: region 10. -/
theorem gM22_edge : edgeOk2 [] gM22 gB22 10 wGM22.S1 [] = true := by decide +kernel

theorem gM22_within : writesWithin wGM22.S1 [] = true := by decide +kernel

theorem gB22_regs : wGB22.S0.reg .rsp = some (.ptr 0 0) ∧ wGB22.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB22` to `gM23`: the key's words the ghosts 50, 51. -/
theorem gB22_call : callOk2 [(50, minV 35 32), (51, maxV 35 32)] [(.rax, 49)] [] gB22 gM23 11 wGB22.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB22_writes : (recsBC.all fun q => untouched wGB22.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM23` to `gB23`: region 11. -/
theorem gM23_edge : edgeOk2 [] gM23 gB23 11 wGM23.S1 [] = true := by decide +kernel

theorem gM23_within : writesWithin wGM23.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB23` to `gD10`, which drops regions 10 and 11. -/
theorem gB23_edge : edgeOk2 [] gB23 gD10 10 wGB23.S0 limF = true := by decide +kernel

theorem gB23_within : writesWithin wGB23.S0 limF = true := by decide +kernel

theorem gB23_cov : (gB23.dirty ++ limF).all (coveredP [] [] gB23 gD10 10) = true := by decide +kernel

theorem gB23_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB23 wGB23.S0) = true := by
  decide +kernel

theorem gB23_len : wroteLen wGB23.S0 11 = true := by decide +kernel

theorem gB23_writes : (recsBC.all fun q => untouched wGB23.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI JUMP's `Flushes` (the frame's 280), RSI the address (the frame's 408), RDX the
counter, RCX the columns (the frame's 200, the column `v`), R8 their number `1`. -/
theorem gD10_regs : wGD10.S0.reg .rsp = some (.ptr 0 0) ∧ wGD10.S0.reg .rdi = some (.ptr 0 280) ∧
    wGD10.S0.reg .rsi = some (.ptr 0 408) ∧ wGD10.S0.reg .rdx = some (.var 42) ∧
    wGD10.S0.reg .rcx = some (.ptr 0 200) ∧ wGD10.S0.reg .r8 = some (.lit 1) ∧
    wrote wGD10.S0 0 200 (.var 38) = true := by
  decide +kernel

/-- **`memory_cols`**, from `gD10` to `gMC3`. -/
theorem gD10_call : callOk2 [] [] [] gD10 gMC3 10 wGD10.S0 [(0, 0, 2064)]
    ([(280, 48), (408, 24), (200, 8)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`. -/
theorem gD10_ht : hasWord gD10 wGD10.S0 ⟨0, 416, 8, .lit 0⟩ = true := by decide +kernel

theorem gD10_writes : ((recsBC ++ [(408, 24)]).all fun q => untouched wGD10.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
