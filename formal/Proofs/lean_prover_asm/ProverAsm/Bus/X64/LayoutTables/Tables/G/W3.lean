module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W2
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gA2`

`prod(b, v_fp, 0)` and `prod(b, fp, 0)` built inline (a key's buffer and a leaf from `malloc` each, the edge after
each form dropping its two regions), then `<Form as Add>::add` of the two: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGA2 := run code jt cutsG gA2.i gA2.S

sym_walk wGM3 := run code jt cutsG gM3.i gM3.S

sym_walk wGB3 := run code jt cutsG gB3.i gB3.S

sym_walk wGM4 := run code jt cutsG gM4.i gM4.S

sym_walk wGB4 := run code jt cutsG gB4.i gB4.S

sym_walk wGD1 := run code jt cutsG gD1.i gD1.S

sym_walk wGM5 := run code jt cutsG gM5.i gM5.S

sym_walk wGB5 := run code jt cutsG gB5.i gB5.S

sym_walk wGM6 := run code jt cutsG gM6.i gM6.S

sym_walk wGB6 := run code jt cutsG gB6.i gB6.S

sym_walk wGD2 := run code jt cutsG gD2.i gD2.S

/-- The frame's records from `gA2` on: the five `Table`s, JUMP's columns and `Flushes`, the next `pc`. -/
def recsA2 : List (Nat × Nat) := recsT ++ [(872, 24), (280, 48), (56, 24)]

/-! ## `prod(b, v_fp, 0)`, inline -/

theorem gA2_regs : wGA2.S0.reg .rsp = some (.ptr 0 0) ∧ wGA2.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `gA2` to `gM3`. -/
theorem gA2_call : callOk2 [] [(.rax, 48)] [] gA2 gM3 10 wGA2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gA2_writes : (recsA2.all fun q => untouched wGA2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM3` to `gB3`: region 10. -/
theorem gM3_edge : edgeOk2 [] gM3 gB3 10 wGM3.S1 [] = true := by decide +kernel

theorem gM3_within : writesWithin wGM3.S1 [] = true := by decide +kernel

theorem gB3_regs : wGB3.S0.reg .rsp = some (.ptr 0 0) ∧ wGB3.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB3` to `gM4`: the key's words the ghosts 50, 51. -/
theorem gB3_call : callOk2 [(50, minV 38 39), (51, maxV 38 39)] [(.rax, 49)] [] gB3 gM4 11 wGB3.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB3_writes : (recsA2.all fun q => untouched wGB3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM4` to `gB4`: region 11. -/
theorem gM4_edge : edgeOk2 [] gM4 gB4 11 wGM4.S1 [] = true := by decide +kernel

theorem gM4_within : writesWithin wGM4.S1 [] = true := by decide +kernel

/-- The ranges an inline form's last leaf writes: the frame, the key's buffer and the leaf. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 16), (11, 0, 544)]

/-- **The form at the frame's 200**, from `gB4` to `gD1`, which drops regions 10 and 11. -/
theorem gB4_edge : edgeOk2 [] gB4 gD1 10 wGB4.S0 limF = true := by decide +kernel

theorem gB4_within : writesWithin wGB4.S0 limF = true := by decide +kernel

theorem gB4_cov : (gB4.dirty ++ limF).all (coveredP [] [] gB4 gD1 10) = true := by decide +kernel

theorem gB4_inline :
    (formW 200 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB4 wGB4.S0) = true := by
  decide +kernel

theorem gB4_len : wroteLen wGB4.S0 11 = true := by decide +kernel

theorem gB4_writes : (recsA2.all fun q => untouched wGB4.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `prod(b, fp, 0)`, inline -/

theorem gD1_regs : wGD1.S0.reg .rsp = some (.ptr 0 0) ∧ wGD1.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `gD1` to `gM5`. -/
theorem gD1_call : callOk2 [] [(.rax, 48)] [] gD1 gM5 10 wGD1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD1_writes : ((recsA2 ++ [(200, 24)]).all fun q => untouched wGD1.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM5_edge : edgeOk2 [] gM5 gB5 10 wGM5.S1 [] = true := by decide +kernel

theorem gM5_within : writesWithin wGM5.S1 [] = true := by decide +kernel

theorem gB5_regs : wGB5.S0.reg .rsp = some (.ptr 0 0) ∧ wGB5.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB5` to `gM6`: the key's words the ghosts 50, 51. -/
theorem gB5_call : callOk2 [(50, minV 32 39), (51, maxV 32 39)] [(.rax, 49)] [] gB5 gM6 11 wGB5.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB5_writes : ((recsA2 ++ [(200, 24)]).all fun q => untouched wGB5.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM6_edge : edgeOk2 [] gM6 gB6 11 wGM6.S1 [] = true := by decide +kernel

theorem gM6_within : writesWithin wGM6.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB6` to `gD2`, which drops regions 10 and 11; `pc` at the frame's 336. -/
theorem gB6_edge : edgeOk2 [] gB6 gD2 10 wGB6.S0 limF = true := by decide +kernel

theorem gB6_within : writesWithin wGB6.S0 limF = true := by decide +kernel

theorem gB6_cov : (gB6.dirty ++ limF).all (coveredP [] [] gB6 gD2 10) = true := by decide +kernel

theorem gB6_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB6 wGB6.S0) = true := by
  decide +kernel

theorem gB6_len : wroteLen wGB6.S0 11 = true := by decide +kernel

theorem gB6_writes : ((recsA2 ++ [(200, 24)]).all fun q => untouched wGB6.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0)` -/

theorem gD2_regs : wGD2.S0.reg .rsp = some (.ptr 0 0) ∧ wGD2.S0.reg .rdi = some (.ptr 0 24) ∧
    wGD2.S0.reg .rsi = some (.ptr 0 200) ∧ wGD2.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gD2` to `gA3`. -/
theorem gD2_call : callOk2 [] [] [] gD2 gA3 10 wGD2.S0 [(0, 0, 2064)]
    ([(24, 24), (200, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gD2_writes : ((recsA2 ++ [(200, 24), (408, 24)]).all fun q => untouched wGD2.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
