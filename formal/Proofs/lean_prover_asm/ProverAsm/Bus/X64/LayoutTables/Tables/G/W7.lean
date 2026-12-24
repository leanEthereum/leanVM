module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W6
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gMC3`

`constraints`' two forms: their buffer from `malloc(48)`, `col(b, 0)`, `prod(cond, w, 0)`, `prod(cond, b, 0)` and
`col(cond, 0)` built inline (a key's buffer and a leaf each, the edge after each form dropping their two regions),
and the two `<Form as Add>::add`s: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGMC3 := run code jt cutsG gMC3.i gMC3.S

sym_walk wGM24 := run code jt cutsG gM24.i gM24.S

sym_walk wGB24 := run code jt cutsG gB24.i gB24.S

sym_walk wGM25 := run code jt cutsG gM25.i gM25.S

sym_walk wGB25 := run code jt cutsG gB25.i gB25.S

sym_walk wGM26 := run code jt cutsG gM26.i gM26.S

sym_walk wGB26 := run code jt cutsG gB26.i gB26.S

sym_walk wGD11 := run code jt cutsG gD11.i gD11.S

sym_walk wGM27 := run code jt cutsG gM27.i gM27.S

sym_walk wGB27 := run code jt cutsG gB27.i gB27.S

sym_walk wGM28 := run code jt cutsG gM28.i gM28.S

sym_walk wGB28 := run code jt cutsG gB28.i gB28.S

sym_walk wGD12 := run code jt cutsG gD12.i gD12.S

sym_walk wGA5 := run code jt cutsG gA5.i gA5.S

sym_walk wGM29 := run code jt cutsG gM29.i gM29.S

sym_walk wGB29 := run code jt cutsG gB29.i gB29.S

sym_walk wGM30 := run code jt cutsG gM30.i gM30.S

sym_walk wGB30 := run code jt cutsG gB30.i gB30.S

sym_walk wGD13 := run code jt cutsG gD13.i gD13.S

sym_walk wGM31 := run code jt cutsG gM31.i gM31.S

sym_walk wGB31 := run code jt cutsG gB31.i gB31.S

sym_walk wGM32 := run code jt cutsG gM32.i gM32.S

sym_walk wGB32 := run code jt cutsG gB32.i gB32.S

sym_walk wGD14 := run code jt cutsG gD14.i gD14.S

sym_walk wGA6 := run code jt cutsG gA6.i gA6.S

/-- The ranges a two-column inline form's last leaf writes with the constraints' buffer: the frame, the key's buffer
and the leaf. -/
def limF3 : List (Nat × Nat × Nat) := [(0, 0, 2064), (11, 0, 16), (12, 0, 544)]

/-! ## The buffer -/

theorem gMC3_regs : wGMC3.S0.reg .rsp = some (.ptr 0 0) ∧ wGMC3.S0.reg .rdi = some (.lit 48) := by decide +kernel

/-- **`malloc(48)`**, from `gMC3` to `gM24`. -/
theorem gMC3_call : callOk2 [] [(.rax, 52)] [] gMC3 gM24 10 wGMC3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gMC3_writes : (recsBC.all fun q => untouched wGMC3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM24` to `gB24`: region 10. -/
theorem gM24_edge : edgeOk2 [] gM24 gB24 10 wGM24.S1 [] = true := by decide +kernel

theorem gM24_within : writesWithin wGM24.S1 [] = true := by decide +kernel

/-! ## `col(b, 0)`, inline -/

theorem gB24_regs : wGB24.S0.reg .rsp = some (.ptr 0 0) ∧ wGB24.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem gB24_call : callOk2 [] [(.rax, 48)] [] gB24 gM25 11 wGB24.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gB24_writes : (recsBC.all fun q => untouched wGB24.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM25_edge : edgeOk2 [] gM25 gB25 11 wGM25.S1 [] = true := by decide +kernel

theorem gM25_within : writesWithin wGM25.S1 [] = true := by decide +kernel

theorem gB25_regs : wGB25.S0.reg .rsp = some (.ptr 0 0) ∧ wGB25.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB25_call : callOk2 [] [(.rax, 49)] [] gB25 gM26 12 wGB25.S0
    [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB25_writes : (recsBC.all fun q => untouched wGB25.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM26_edge : edgeOk2 [] gM26 gB26 12 wGM26.S1 [] = true := by decide +kernel

theorem gM26_within : writesWithin wGM26.S1 [] = true := by decide +kernel

/-- **The form at the frame's 200**, from `gB26` to `gD11`, which drops regions 11 and 12. -/
theorem gB26_edge : edgeOk2 [] gB26 gD11 11 wGB26.S0 limF2 = true := by decide +kernel

theorem gB26_within : writesWithin wGB26.S0 limF2 = true := by decide +kernel

theorem gB26_cov : (gB26.dirty ++ limF2).all (coveredP [] [] gB26 gD11 11) = true := by decide +kernel

theorem gB26_inline :
    (formW 200 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 39]).all (hasWord gB26 wGB26.S0) = true := by
  decide +kernel

theorem gB26_len : wroteLen wGB26.S0 12 = true := by decide +kernel

theorem gB26_writes : (recsBC.all fun q => untouched wGB26.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `prod(cond, w, 0)`, inline -/

theorem gD11_regs : wGD11.S0.reg .rsp = some (.ptr 0 0) ∧ wGD11.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem gD11_call : callOk2 [] [(.rax, 48)] [] gD11 gM27 11 wGD11.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD11_writes : ((recsBC ++ [(200, 24)]).all fun q => untouched wGD11.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM27_edge : edgeOk2 [] gM27 gB27 11 wGM27.S1 [] = true := by decide +kernel

theorem gM27_within : writesWithin wGM27.S1 [] = true := by decide +kernel

theorem gB27_regs : wGB27.S0.reg .rsp = some (.ptr 0 0) ∧ wGB27.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB27` to `gM28`: the key's words the ghosts 50, 51. -/
theorem gB27_call : callOk2 [(50, minV 44 36), (51, maxV' 44 36)] [(.rax, 49)] [] gB27 gM28 12 wGB27.S0
    [(0, 0, 2064), (11, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB27_writes : ((recsBC ++ [(200, 24)]).all fun q => untouched wGB27.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM28_edge : edgeOk2 [] gM28 gB28 12 wGM28.S1 [] = true := by decide +kernel

theorem gM28_within : writesWithin wGM28.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB28` to `gD12`, which drops regions 11 and 12. -/
theorem gB28_edge : edgeOk2 [] gB28 gD12 11 wGB28.S0 limF3 = true := by decide +kernel

theorem gB28_within : writesWithin wGB28.S0 limF3 = true := by decide +kernel

theorem gB28_cov : (gB28.dirty ++ limF3).all (coveredP [] [] gB28 gD12 11) = true := by decide +kernel

theorem gB28_inline :
    (formW 408 12 ++ (leafW 12 11 2).take 7 ++ keyW 11 [.var 50, .var 51]).all (hasWord gB28 wGB28.S0) = true := by
  decide +kernel

theorem gB28_len : wroteLen wGB28.S0 12 = true := by decide +kernel

theorem gB28_writes : ((recsBC ++ [(200, 24)]).all fun q => untouched wGB28.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `col(b, 0) + prod(cond, w, 0)` -/

theorem gD12_regs : wGD12.S0.reg .rsp = some (.ptr 0 0) ∧ wGD12.S0.reg .rdi = some (.ptr 0 56) ∧
    wGD12.S0.reg .rsi = some (.ptr 0 200) ∧ wGD12.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gD12` to `gA5`, the buffer kept. -/
theorem gD12_call : callOk2 [] [] [] gD12 gA5 11 wGD12.S0 [(0, 0, 2064)]
    ([(56, 24), (200, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gD12_writes : ((recsBC ++ [(200, 24), (408, 24)]).all fun q => untouched wGD12.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(cond, b, 0)`, inline -/

theorem gA5_regs : wGA5.S0.reg .rsp = some (.ptr 0 0) ∧ wGA5.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem gA5_call : callOk2 [] [(.rax, 48)] [] gA5 gM29 11 wGA5.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gA5_writes : ((recsBC ++ [(56, 24)]).all fun q => untouched wGA5.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM29_edge : edgeOk2 [] gM29 gB29 11 wGM29.S1 [] = true := by decide +kernel

theorem gM29_within : writesWithin wGM29.S1 [] = true := by decide +kernel

theorem gB29_regs : wGB29.S0.reg .rsp = some (.ptr 0 0) ∧ wGB29.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB29` to `gM30`: the key's words the ghosts 50, 51. -/
theorem gB29_call : callOk2 [(50, minV 39 36), (51, maxV' 39 36)] [(.rax, 49)] [] gB29 gM30 12 wGB29.S0
    [(0, 0, 2064), (11, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB29_writes : ((recsBC ++ [(56, 24)]).all fun q => untouched wGB29.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM30_edge : edgeOk2 [] gM30 gB30 12 wGM30.S1 [] = true := by decide +kernel

theorem gM30_within : writesWithin wGM30.S1 [] = true := by decide +kernel

/-- **The form at the frame's 200**, from `gB30` to `gD13`, which drops regions 11 and 12. -/
theorem gB30_edge : edgeOk2 [] gB30 gD13 11 wGB30.S0 limF3 = true := by decide +kernel

theorem gB30_within : writesWithin wGB30.S0 limF3 = true := by decide +kernel

theorem gB30_cov : (gB30.dirty ++ limF3).all (coveredP [] [] gB30 gD13 11) = true := by decide +kernel

theorem gB30_inline :
    (formW 200 12 ++ (leafW 12 11 2).take 7 ++ keyW 11 [.var 50, .var 51]).all (hasWord gB30 wGB30.S0) = true := by
  decide +kernel

theorem gB30_len : wroteLen wGB30.S0 12 = true := by decide +kernel

theorem gB30_writes : ((recsBC ++ [(56, 24)]).all fun q => untouched wGB30.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `col(cond, 0)`, inline -/

theorem gD13_regs : wGD13.S0.reg .rsp = some (.ptr 0 0) ∧ wGD13.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem gD13_call : callOk2 [] [(.rax, 48)] [] gD13 gM31 11 wGD13.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD13_writes : ((recsBC ++ [(56, 24), (200, 24)]).all fun q => untouched wGD13.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM31_edge : edgeOk2 [] gM31 gB31 11 wGM31.S1 [] = true := by decide +kernel

theorem gM31_within : writesWithin wGM31.S1 [] = true := by decide +kernel

theorem gB31_regs : wGB31.S0.reg .rsp = some (.ptr 0 0) ∧ wGB31.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB31_call : callOk2 [] [(.rax, 49)] [] gB31 gM32 12 wGB31.S0
    [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB31_writes : ((recsBC ++ [(56, 24), (200, 24)]).all fun q => untouched wGB31.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM32_edge : edgeOk2 [] gM32 gB32 12 wGM32.S1 [] = true := by decide +kernel

theorem gM32_within : writesWithin wGM32.S1 [] = true := by decide +kernel

/-- **The form at the frame's 408**, from `gB32` to `gD14`, which drops regions 11 and 12. -/
theorem gB32_edge : edgeOk2 [] gB32 gD14 11 wGB32.S0 limF2 = true := by decide +kernel

theorem gB32_within : writesWithin wGB32.S0 limF2 = true := by decide +kernel

theorem gB32_cov : (gB32.dirty ++ limF2).all (coveredP [] [] gB32 gD14 11) = true := by decide +kernel

theorem gB32_inline :
    (formW 408 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 36]).all (hasWord gB32 wGB32.S0) = true := by
  decide +kernel

theorem gB32_len : wroteLen wGB32.S0 12 = true := by decide +kernel

theorem gB32_writes : ((recsBC ++ [(56, 24), (200, 24)]).all fun q => untouched wGB32.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(cond, b, 0) + col(cond, 0)` -/

theorem gD14_regs : wGD14.S0.reg .rsp = some (.ptr 0 0) ∧ wGD14.S0.reg .rdi = some (.ptr 0 24) ∧
    wGD14.S0.reg .rsi = some (.ptr 0 200) ∧ wGD14.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gD14` to `gA6`, the buffer kept. -/
theorem gD14_call : callOk2 [] [] [] gD14 gA6 11 wGD14.S0 [(0, 0, 2064)]
    ([(24, 24), (200, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gD14_writes :
    ((recsBC ++ [(56, 24), (200, 24), (408, 24)]).all fun q => untouched wGD14.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The two forms' vector -/

/-- The ranges the leaf from `gA6` writes: the frame and the buffer. -/
def limV2 : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 48)]

/-- The two sums' offsets on the frame, in the vector's order. -/
def csO : List Nat := [56, 24]

/-- **The vector a record at the frame's 848**, from `gA6` to `gV2`, which drops region 10. -/
theorem gA6_edge : edgeOk2 [] gA6 gV2 10 wGA6.S0 limV2 = true := by decide +kernel

theorem gA6_within : writesWithin wGA6.S0 limV2 = true := by decide +kernel

theorem gA6_cov : (gA6.dirty ++ limV2).all (coveredP [] [] gA6 gV2 10) = true := by decide +kernel

/-- The vector's header at the frame's 848: capacity `2`, the buffer, length `2`. -/
theorem gA6_words :
    ([(⟨0, 848, 8, .lit 2⟩ : Write), ⟨0, 856, 8, .ptr 10 0⟩, ⟨0, 864, 8, .lit 2⟩]).all (hasWord gA6 wGA6.S0) =
      true := by
  decide +kernel

/-- The two forms' 24 bytes copied into the buffer. -/
theorem gA6_copies : (List.range 2).all (fun i => copied wGA6.S0 10 (24 * i) 0 (csO.getD i 0) 3) = true := by
  decide +kernel

theorem gA6_writes : ((recsBC ++ csO.map fun o => (o, 24)).all fun q => untouched wGA6.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
