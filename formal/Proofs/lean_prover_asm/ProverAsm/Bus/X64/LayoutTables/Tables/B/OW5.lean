module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, operands 8 and 9

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wOK8 := run code jt cutsBO (oK 8).i (oK 8).S

theorem oK8_edge : edgeOk2 [] (oK 8) (oKB 8) (oK 8).rs.length wOK8.S1 [] = true := by decide +kernel

theorem oK8_within : writesWithin wOK8.S1 [] = true := by decide +kernel

sym_walk wOKB8 := run code jt cutsBO (oKB 8).i (oKB 8).S

theorem oKB8_regs : wOKB8.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB8.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB8_call : callOk2 [] [(.rax, 120)] [] (oKB 8) (oL 8) (oKB 8).rs.length wOKB8.S0 [(0, 0, 2064), (69, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB8_cov : ((oKB 8).dirty ++ [(0, 0, 2064), (69, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 120)] []) (oKB 8) (oL 8) (oKB 8).rs.length) = true := by
  decide +kernel

theorem oKB8_writes : (recsBL.all fun q => untouched wOKB8.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB8_lim : limG (opBl 8 ++ [(119, 8)]) [(0, 0, 2064), (69, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL8 := run code jt cutsBO (oL 8).i (oL 8).S

theorem oL8_edge : edgeOk2 [] (oL 8) (oLB 8) (oL 8).rs.length wOL8.S1 [] = true := by decide +kernel

theorem oL8_within : writesWithin wOL8.S1 [] = true := by decide +kernel

sym_walk wOLB8 := run code jt cutsBO (oLB 8).i (oLB 8).S

theorem oLB8_regs : wOLB8.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB8.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB8_call : callOk2 [] [(.rax, 121)] [] (oLB 8) (oK 9) (oLB 8).rs.length wOLB8.S0
    [(0, 0, 2064), (52, 0, 264), (70, 0, 544)] [] [] = true := by decide +kernel

theorem oLB8_cov : ((oLB 8).dirty ++ [(0, 0, 2064), (52, 0, 264), (70, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 121)] []) (oLB 8) (oK 9) (oLB 8).rs.length) = true := by
  decide +kernel

theorem oLB8_writes : (recsBL.all fun q => untouched wOLB8.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB8_lim : limG (opBl 9) [(0, 0, 2064), (52, 0, 264), (70, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wOK9 := run code jt cutsBO (oK 9).i (oK 9).S

theorem oK9_edge : edgeOk2 [] (oK 9) (oKB 9) (oK 9).rs.length wOK9.S1 [] = true := by decide +kernel

theorem oK9_within : writesWithin wOK9.S1 [] = true := by decide +kernel

sym_walk wOKB9 := run code jt cutsBO (oKB 9).i (oKB 9).S

theorem oKB9_regs : wOKB9.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB9.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB9_call : callOk2 [] [(.rax, 122)] [] (oKB 9) (oL 9) (oKB 9).rs.length wOKB9.S0 [(0, 0, 2064), (71, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB9_cov : ((oKB 9).dirty ++ [(0, 0, 2064), (71, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 122)] []) (oKB 9) (oL 9) (oKB 9).rs.length) = true := by
  decide +kernel

theorem oKB9_writes : (recsBL.all fun q => untouched wOKB9.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB9_lim : limG (opBl 9 ++ [(121, 8)]) [(0, 0, 2064), (71, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL9 := run code jt cutsBO (oL 9).i (oL 9).S

theorem oL9_edge : edgeOk2 [] (oL 9) (oLB 9) (oL 9).rs.length wOL9.S1 [] = true := by decide +kernel

theorem oL9_within : writesWithin wOL9.S1 [] = true := by decide +kernel

sym_walk wOLB9 := run code jt cutsBO (oLB 9).i (oLB 9).S

/-- The ranges the leaf from `oLB 9` writes: the frame, the buffer, the last operand's leaf. -/
def limOV : List (Nat × Nat × Nat) := [(0, 0, 2064), (52, 0, 264), (72, 0, 544)]

theorem oLB9_edge : edgeOk2 [] (oLB 9) bV 50 wOLB9.S0 limOV = true := by decide +kernel

theorem oLB9_within : writesWithin wOLB9.S0 limOV = true := by decide +kernel

theorem oLB9_cov : ((oLB 9).dirty ++ limOV).all (coveredP [] [] (oLB 9) bV 50) = true := by decide +kernel

/-- The forms in the buffer's slots 0 to 10: operand `i`'s for `i < 10`, `col(F, 0)` copied into slot 10. -/
def slotK (i : Nat) : Nat := if i < 10 then 53 + 2 * i else 50

theorem oLB9_forms : (List.range 11).all (fun i => (formWr 52 (24 * i) (slotK i + 1) ++
    (leafW (slotK i + 1) (slotK i) 1).take 7 ++ keyW (slotK i) [if i < 10 then opV i else .var 33]).all
      (hasWord (oLB 9) wOLB9.S0) && hasLen (oLB 9) wOLB9.S0 (slotK i + 1)) = true := by
  decide +kernel

/-- The vector's header at the frame's 1416: capacity 11, the buffer, length 11. -/
theorem oLB9_hdr : ([⟨0, 1416, 8, .lit 11⟩, ⟨0, 1416 + 8, 8, .ptr 52 0⟩, ⟨0, 1416 + 16, 8, .lit 11⟩] : List Write).all
    (hasWord (oLB 9) wOLB9.S0) = true := by
  decide +kernel

theorem oLB9_lim : limG (opBl 10) limOV labsB.length = true := by decide +kernel

theorem oLB9_writes : (recsBL.all fun q => untouched wOLB9.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `bytecode` -/

sym_walk wBV := run code jt cutsBO bV.i bV.S

/-- `bytecode`'s arguments: RDI the `Flushes` (the frame's 1176), RSI `pc` (ghost 31), RDX 136, RCX `OP_KECCAK`, R8 the
operands (1416). -/
theorem bV_regs : wBV.S0.reg .rsp = some (.ptr 0 0) ∧ wBV.S0.reg .rdi = some (.ptr 0 1176) ∧
    wBV.S0.reg .rsi = some (.var 31) ∧ wBV.S0.reg .rdx = some (.lit 136) ∧ wBV.S0.reg .rcx = some (.lit 5) ∧
    wBV.S0.reg .r8 = some (.ptr 0 1416) := by
  decide +kernel

theorem bV_call : callOk2 [] [] [] bV bBC 50 wBV.S0 [(0, 0, 2064)]
    ([(1176, 48), (1416, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem bV_cov : (bV.dirty ++ [(0, 0, 2064)] ++ [(1176, 48), (1416, 24)].map fun w :
    Nat × Nat => (0, w.1, w.1 + w.2)).all
    (coveredP [] (exOf [] []) bV bBC 50) = true := by
  decide +kernel

theorem bV_writes : ((recsBL ++ [(1416, 24)]).all fun q => untouched wBV.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
