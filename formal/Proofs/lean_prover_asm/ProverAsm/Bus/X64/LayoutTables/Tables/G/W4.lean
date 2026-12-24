module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W3
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gA3`

`col(fp, 0)` built inline (a key's buffer and a leaf from `malloc`, the edge after the form dropping its two
regions), then `<Form as Add>::add` of it to `prod(b, v_fp, 0) + prod(b, fp, 0)`: each walk's leaves and their
checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGA3 := run code jt cutsG gA3.i gA3.S

sym_walk wGM7 := run code jt cutsG gM7.i gM7.S

sym_walk wGB7 := run code jt cutsG gB7.i gB7.S

sym_walk wGM8 := run code jt cutsG gM8.i gM8.S

sym_walk wGB8 := run code jt cutsG gB8.i gB8.S

sym_walk wGD3 := run code jt cutsG gD3.i gD3.S

sym_walk wGA4 := run code jt cutsG gA4.i gA4.S

/-- The frame's records from `gA3` on: those from `gA2` on, `prod(b, v_fp, 0) + prod(b, fp, 0)`. -/
def recsA3 : List (Nat × Nat) := recsA2 ++ [(24, 24)]

/-! ## `col(fp, 0)`, inline -/

theorem gA3_regs : wGA3.S0.reg .rsp = some (.ptr 0 0) ∧ wGA3.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `gA3` to `gM7`. -/
theorem gA3_call : callOk2 [] [(.rax, 48)] [] gA3 gM7 10 wGA3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gA3_writes : (recsA3.all fun q => untouched wGA3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM7` to `gB7`: region 10. -/
theorem gM7_edge : edgeOk2 [] gM7 gB7 10 wGM7.S1 [] = true := by decide +kernel

theorem gM7_within : writesWithin wGM7.S1 [] = true := by decide +kernel

theorem gB7_regs : wGB7.S0.reg .rsp = some (.ptr 0 0) ∧ wGB7.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB7` to `gM8`: the key `[fp]` in region 10. -/
theorem gB7_call : callOk2 [] [(.rax, 49)] [] gB7 gM8 11 wGB7.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB7_writes : (recsA3.all fun q => untouched wGB7.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM8` to `gB8`: region 11. -/
theorem gM8_edge : edgeOk2 [] gM8 gB8 11 wGM8.S1 [] = true := by decide +kernel

theorem gM8_within : writesWithin wGM8.S1 [] = true := by decide +kernel

/-- The ranges a one-column inline form's last leaf writes: the frame, the key's buffer and the leaf. -/
def limF1 : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 8), (11, 0, 544)]

/-- **The form at the frame's 408**, from `gB8` to `gD3`, which drops regions 10 and 11. -/
theorem gB8_edge : edgeOk2 [] gB8 gD3 10 wGB8.S0 limF1 = true := by decide +kernel

theorem gB8_within : writesWithin wGB8.S0 limF1 = true := by decide +kernel

theorem gB8_cov : (gB8.dirty ++ limF1).all (coveredP [] [] gB8 gD3 10) = true := by decide +kernel

theorem gB8_inline :
    (formW 408 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 32]).all (hasWord gB8 wGB8.S0) = true := by
  decide +kernel

theorem gB8_len : wroteLen wGB8.S0 11 = true := by decide +kernel

theorem gB8_writes : (recsA3.all fun q => untouched wGB8.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)` -/

theorem gD3_regs : wGD3.S0.reg .rsp = some (.ptr 0 0) ∧ wGD3.S0.reg .rdi = some (.ptr 0 200) ∧
    wGD3.S0.reg .rsi = some (.ptr 0 24) ∧ wGD3.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gD3` to `gA4`. -/
theorem gD3_call : callOk2 [] [] [] gD3 gA4 10 wGD3.S0 [(0, 0, 2064)]
    ([(200, 24), (24, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gD3_writes : ((recsA3 ++ [(408, 24)]).all fun q => untouched wGD3.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `state_derived` -/

/-- `state_derived`'s arguments: RDI JUMP's `Flushes` (the frame's 280), RSI `pc`, RDX `fp`, RCX and R8 the next
`pc` and `fp` (the frame's 56 and 200). -/
theorem gA4_regs : wGA4.S0.reg .rsp = some (.ptr 0 0) ∧ wGA4.S0.reg .rdi = some (.ptr 0 280) ∧
    wGA4.S0.reg .rsi = some (.var 31) ∧ wGA4.S0.reg .rdx = some (.var 32) ∧ wGA4.S0.reg .rcx = some (.ptr 0 56) ∧
    wGA4.S0.reg .r8 = some (.ptr 0 200) := by
  decide +kernel

/-- **`state_derived`**, from `gA4` to `gS`. -/
theorem gA4_call : callOk2 [] [] [] gA4 gS 10 wGA4.S0 [(0, 0, 2064)]
    ([(280, 48), (56, 24), (200, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gA4_writes : ((recsA2 ++ [(200, 24)]).all fun q => untouched wGA4.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
