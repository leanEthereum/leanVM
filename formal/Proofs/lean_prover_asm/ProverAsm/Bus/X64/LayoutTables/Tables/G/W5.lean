module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W4
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gS`

`bytecode`'s operands: their buffer from `malloc(120)`, `col(o_c, 0)`, `col(o_d, 0)` and `col(o_f, 0)` built inline
(a key's buffer and a leaf each, the edge after each form dropping its two regions), the first `constant(E::ZERO)`
built inline (a leaf), then the leaf from `gB17` that builds the second constant in the buffer, copies the four forms
into it and writes the vector's header, and the call `bytecode`: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGS := run code jt cutsG gS.i gS.S

sym_walk wGM9 := run code jt cutsG gM9.i gM9.S

sym_walk wGB9 := run code jt cutsG gB9.i gB9.S

sym_walk wGM10 := run code jt cutsG gM10.i gM10.S

sym_walk wGB10 := run code jt cutsG gB10.i gB10.S

sym_walk wGM11 := run code jt cutsG gM11.i gM11.S

sym_walk wGB11 := run code jt cutsG gB11.i gB11.S

sym_walk wGD4 := run code jt cutsG gD4.i gD4.S

sym_walk wGM12 := run code jt cutsG gM12.i gM12.S

sym_walk wGB12 := run code jt cutsG gB12.i gB12.S

sym_walk wGM13 := run code jt cutsG gM13.i gM13.S

sym_walk wGB13 := run code jt cutsG gB13.i gB13.S

sym_walk wGD5 := run code jt cutsG gD5.i gD5.S

sym_walk wGM14 := run code jt cutsG gM14.i gM14.S

sym_walk wGB14 := run code jt cutsG gB14.i gB14.S

sym_walk wGM15 := run code jt cutsG gM15.i gM15.S

sym_walk wGB15 := run code jt cutsG gB15.i gB15.S

sym_walk wGD6 := run code jt cutsG gD6.i gD6.S

sym_walk wGM16 := run code jt cutsG gM16.i gM16.S

sym_walk wGB16 := run code jt cutsG gB16.i gB16.S

sym_walk wGD7 := run code jt cutsG gD7.i gD7.S

sym_walk wGM17 := run code jt cutsG gM17.i gM17.S

sym_walk wGB17 := run code jt cutsG gB17.i gB17.S

sym_walk wGV := run code jt cutsG gV.i gV.S

/-- The frame's records from `gS` on: the tables, JUMP's columns and its `Flushes`. -/
def recsS : List (Nat × Nat) := recsT ++ [(872, 24), (280, 48)]

/-- The ranges a one-column inline form's last leaf writes with the operands' buffer: the frame, the key's buffer
and the leaf. -/
def limF2 : List (Nat × Nat × Nat) := [(0, 0, 2064), (11, 0, 8), (12, 0, 544)]

/-! ## The buffer -/

theorem gS_regs : wGS.S0.reg .rsp = some (.ptr 0 0) ∧ wGS.S0.reg .rdi = some (.lit 120) := by decide +kernel

/-- **`malloc(120)`**, from `gS` to `gM9`. -/
theorem gS_call : callOk2 [] [(.rax, 52)] [] gS gM9 10 wGS.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gS_writes : (recsS.all fun q => untouched wGS.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `gM9` to `gB9`: region 10. -/
theorem gM9_edge : edgeOk2 [] gM9 gB9 10 wGM9.S1 [] = true := by decide +kernel

theorem gM9_within : writesWithin wGM9.S1 [] = true := by decide +kernel

/-! ## `col(o_c, 0)`, inline -/

theorem gB9_regs : wGB9.S0.reg .rsp = some (.ptr 0 0) ∧ wGB9.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem gB9_call : callOk2 [] [(.rax, 48)] [] gB9 gM10 11 wGB9.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gB9_writes : (recsS.all fun q => untouched wGB9.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM10_edge : edgeOk2 [] gM10 gB10 11 wGM10.S1 [] = true := by decide +kernel

theorem gM10_within : writesWithin wGM10.S1 [] = true := by decide +kernel

theorem gB10_regs : wGB10.S0.reg .rsp = some (.ptr 0 0) ∧ wGB10.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB10_call : callOk2 [] [(.rax, 49)] [] gB10 gM11 12 wGB10.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB10_writes : (recsS.all fun q => untouched wGB10.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM11_edge : edgeOk2 [] gM11 gB11 12 wGM11.S1 [] = true := by decide +kernel

theorem gM11_within : writesWithin wGM11.S1 [] = true := by decide +kernel

/-- **The form at the frame's 56**, from `gB11` to `gD4`, which drops regions 11 and 12. -/
theorem gB11_edge : edgeOk2 [] gB11 gD4 11 wGB11.S0 limF2 = true := by decide +kernel

theorem gB11_within : writesWithin wGB11.S0 limF2 = true := by decide +kernel

theorem gB11_cov : (gB11.dirty ++ limF2).all (coveredP [] [] gB11 gD4 11) = true := by decide +kernel

theorem gB11_inline :
    (formW 56 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 33]).all (hasWord gB11 wGB11.S0) = true := by
  decide +kernel

theorem gB11_len : wroteLen wGB11.S0 12 = true := by decide +kernel

theorem gB11_writes : (recsS.all fun q => untouched wGB11.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `col(o_d, 0)`, inline -/

theorem gD4_regs : wGD4.S0.reg .rsp = some (.ptr 0 0) ∧ wGD4.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem gD4_call : callOk2 [] [(.rax, 48)] [] gD4 gM12 11 wGD4.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD4_writes : ((recsS ++ [(56, 24)]).all fun q => untouched wGD4.S0 0 q.1 q.2) = true := by decide +kernel

theorem gM12_edge : edgeOk2 [] gM12 gB12 11 wGM12.S1 [] = true := by decide +kernel

theorem gM12_within : writesWithin wGM12.S1 [] = true := by decide +kernel

theorem gB12_regs : wGB12.S0.reg .rsp = some (.ptr 0 0) ∧ wGB12.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB12_call : callOk2 [] [(.rax, 49)] [] gB12 gM13 12 wGB12.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB12_writes : ((recsS ++ [(56, 24)]).all fun q => untouched wGB12.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM13_edge : edgeOk2 [] gM13 gB13 12 wGM13.S1 [] = true := by decide +kernel

theorem gM13_within : writesWithin wGM13.S1 [] = true := by decide +kernel

theorem gB13_edge : edgeOk2 [] gB13 gD5 11 wGB13.S0 limF2 = true := by decide +kernel

theorem gB13_within : writesWithin wGB13.S0 limF2 = true := by decide +kernel

theorem gB13_cov : (gB13.dirty ++ limF2).all (coveredP [] [] gB13 gD5 11) = true := by decide +kernel

theorem gB13_inline :
    (formW 24 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 34]).all (hasWord gB13 wGB13.S0) = true := by
  decide +kernel

theorem gB13_len : wroteLen wGB13.S0 12 = true := by decide +kernel

theorem gB13_writes : ((recsS ++ [(56, 24)]).all fun q => untouched wGB13.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `col(o_f, 0)`, inline -/

theorem gD5_regs : wGD5.S0.reg .rsp = some (.ptr 0 0) ∧ wGD5.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem gD5_call : callOk2 [] [(.rax, 48)] [] gD5 gM14 11 wGD5.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD5_writes : ((recsS ++ [(56, 24), (24, 24)]).all fun q => untouched wGD5.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM14_edge : edgeOk2 [] gM14 gB14 11 wGM14.S1 [] = true := by decide +kernel

theorem gM14_within : writesWithin wGM14.S1 [] = true := by decide +kernel

theorem gB14_regs : wGB14.S0.reg .rsp = some (.ptr 0 0) ∧ wGB14.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB14_call : callOk2 [] [(.rax, 49)] [] gB14 gM15 12 wGB14.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem gB14_writes : ((recsS ++ [(56, 24), (24, 24)]).all fun q => untouched wGB14.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM15_edge : edgeOk2 [] gM15 gB15 12 wGM15.S1 [] = true := by decide +kernel

theorem gM15_within : writesWithin wGM15.S1 [] = true := by decide +kernel

theorem gB15_edge : edgeOk2 [] gB15 gD6 11 wGB15.S0 limF2 = true := by decide +kernel

theorem gB15_within : writesWithin wGB15.S0 limF2 = true := by decide +kernel

theorem gB15_cov : (gB15.dirty ++ limF2).all (coveredP [] [] gB15 gD6 11) = true := by decide +kernel

theorem gB15_inline :
    (formW 200 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 35]).all (hasWord gB15 wGB15.S0) = true := by
  decide +kernel

theorem gB15_len : wroteLen wGB15.S0 12 = true := by decide +kernel

theorem gB15_writes : ((recsS ++ [(56, 24), (24, 24)]).all fun q => untouched wGB15.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The first `constant(E::ZERO)`, inline -/

theorem gD6_regs : wGD6.S0.reg .rsp = some (.ptr 0 0) ∧ wGD6.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gD6_call : callOk2 [] [(.rax, 49)] [] gD6 gM16 11 wGD6.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD6_writes :
    ((recsS ++ [(56, 24), (24, 24), (200, 24)]).all fun q => untouched wGD6.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM16_edge : edgeOk2 [] gM16 gB16 11 wGM16.S1 [] = true := by decide +kernel

theorem gM16_within : writesWithin wGM16.S1 [] = true := by decide +kernel

/-- The ranges an inline constant's leaf writes: the frame and the leaf. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 2064), (11, 0, 544)]

/-- **The constant at the frame's 408**, from `gB16` to `gD7`, which drops region 11. -/
theorem gB16_edge : edgeOk2 [] gB16 gD7 11 wGB16.S0 limC = true := by decide +kernel

theorem gB16_within : writesWithin wGB16.S0 limC = true := by decide +kernel

theorem gB16_cov : (gB16.dirty ++ limC).all (coveredP [] [] gB16 gD7 11) = true := by decide +kernel

theorem gB16_inline : (formWr 0 408 11 ++ constW 11).all (hasWord gB16 wGB16.S0) = true := by decide +kernel

theorem gB16_len : wroteLen wGB16.S0 11 = true := by decide +kernel

theorem gB16_writes :
    ((recsS ++ [(56, 24), (24, 24), (200, 24)]).all fun q => untouched wGB16.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The second constant, the operands' vector -/

/-- The four forms' offsets on the frame, in the operands' order. -/
def opsO : List Nat := [56, 24, 200, 408]

theorem gD7_regs : wGD7.S0.reg .rsp = some (.ptr 0 0) ∧ wGD7.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gD7_call : callOk2 [] [(.rax, 49)] [] gD7 gM17 11 wGD7.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gD7_writes : ((recsS ++ opsO.map fun o => (o, 24)).all fun q => untouched wGD7.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM17_edge : edgeOk2 [] gM17 gB17 11 wGM17.S1 [] = true := by decide +kernel

theorem gM17_within : writesWithin wGM17.S1 [] = true := by decide +kernel

/-- The ranges the leaf from `gB17` writes: the frame, the buffer and the second constant's leaf. -/
def limV : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 120), (11, 0, 544)]

/-- **The operands a record at the frame's 1144**, from `gB17` to `gV`, which drops regions 10 and 11. -/
theorem gB17_edge : edgeOk2 [] gB17 gV 10 wGB17.S0 limV = true := by decide +kernel

theorem gB17_within : writesWithin wGB17.S0 limV = true := by decide +kernel

theorem gB17_cov : (gB17.dirty ++ limV).all (coveredP [] [] gB17 gV 10) = true := by decide +kernel

/-- The second constant's leaf (region 11), its `Form` the buffer's fifth (at 96), the vector's header. -/
theorem gB17_words :
    (formWr 10 96 11 ++ constW 11 ++
      [(⟨0, 1144, 8, .lit 5⟩ : Write), ⟨0, 1152, 8, .ptr 10 0⟩, ⟨0, 1160, 8, .lit 5⟩]).all
      (hasWord gB17 wGB17.S0) = true := by
  decide +kernel

theorem gB17_len : wroteLen wGB17.S0 11 = true := by decide +kernel

/-- The four forms copied into the buffer: each one's root and length, its height `0` (a word the cut knows). -/
theorem gB17_copies : (List.range 4).all (fun i => copied wGB17.S0 10 (24 * i) 0 (opsO.getD i 0) 1 &&
    copied wGB17.S0 10 (24 * i + 16) 0 (opsO.getD i 0 + 16) 1 && wrote wGB17.S0 10 (24 * i + 8) (.lit 0)) = true := by
  decide +kernel

/-- The four forms' height words on the frame, `0`, which the leaf leaves alone. -/
theorem gB17_hts : (opsO.all fun o => hasWord gB17 wGB17.S0 ⟨0, o + 8, 8, .lit 0⟩) = true := by decide +kernel

theorem gB17_writes : ((recsS ++ opsO.map fun o => (o, 24)).all fun q => untouched wGB17.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `bytecode` -/

/-- `bytecode`'s arguments: RDI JUMP's `Flushes` (the frame's 280), RSI `pc`, RDX `cnt_bc`, RCX `OP_JUMP`, R8 the
operands (the frame's 1144). -/
theorem gV_regs : wGV.S0.reg .rsp = some (.ptr 0 0) ∧ wGV.S0.reg .rdi = some (.ptr 0 280) ∧
    wGV.S0.reg .rsi = some (.var 31) ∧ wGV.S0.reg .rdx = some (.var 43) ∧ wGV.S0.reg .rcx = some (.lit 4) ∧
    wGV.S0.reg .r8 = some (.ptr 0 1144) := by
  decide +kernel

/-- **`bytecode`**, from `gV` to `gBC`. -/
theorem gV_call : callOk2 [] [] [] gV gBC 10 wGV.S0 [(0, 0, 2064)]
    ([(280, 48), (1144, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gV_writes : ((recsS ++ [(1144, 24)]).all fun q => untouched wGV.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
