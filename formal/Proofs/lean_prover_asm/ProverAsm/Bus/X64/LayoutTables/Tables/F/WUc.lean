module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUb

/-!
# `tables`' phase F: the walks of `bytecode`'s operands (`u4D` to `fBC`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wU4D := run code jt cutsU u4D.i u4D.S

sym_walk wU4M := run code jt cutsU u4M.i u4M.S

sym_walk wU4B := run code jt cutsU u4B.i u4B.S

sym_walk wU4Mk := run code jt cutsU u4Mk.i u4Mk.S

sym_walk wU4Bk := run code jt cutsU u4Bk.i u4Bk.S

sym_walk wU5D := run code jt cutsU u5D.i u5D.S

sym_walk wU5M := run code jt cutsU u5M.i u5M.S

sym_walk wU5B := run code jt cutsU u5B.i u5B.S

sym_walk wU5Mk := run code jt cutsU u5Mk.i u5Mk.S

sym_walk wU5Bk := run code jt cutsU u5Bk.i u5Bk.S

sym_walk wUV := run code jt cutsU fV.i fV.S

/-! ## `col(5, 0)` -/

theorem u4D_regs : wU4D.S0.reg .rsp = some (.ptr 0 0) ∧ wU4D.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem u4D_call : callOk2 [] [(.rax, 48)] [] u4D u4M 11 wU4D.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem u4D_writes : (recsFL.all fun q => untouched wU4D.S0 0 q.1 q.2) = true := by decide +kernel

theorem u4D_moved : (([88, 112, 136] ++ opsF.take 3).all fun o => movedOk wU4D.S0 o o) = true := by decide +kernel

theorem u4M_edge : edgeOk2 [] u4M u4B 11 wU4M.S1 [] = true := by decide +kernel

theorem u4M_within : writesWithin wU4M.S1 [] = true := by decide +kernel

theorem u4B_regs : wU4B.S0.reg .rsp = some (.ptr 0 0) ∧ wU4B.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem u4B_call : callOk2 [] [(.rax, 49)] [] u4B u4Mk 12 wU4B.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem u4B_writes : (recsFL.all fun q => untouched wU4B.S0 0 q.1 q.2) = true := by decide +kernel

theorem u4B_moved : (([88, 112, 136] ++ opsF.take 3).all fun o => movedOk wU4B.S0 o o) = true := by decide +kernel

theorem u4Mk_edge : edgeOk2 [] u4Mk u4Bk 12 wU4Mk.S1 [] = true := by decide +kernel

theorem u4Mk_within : writesWithin wU4Mk.S1 [] = true := by decide +kernel

/-- `col(5, 0)` a record at the frame's 200. -/
theorem u4Bk_edge : edgeOk2 [] u4Bk u5D 11 wU4Bk.S0 limU = true := by decide +kernel

theorem u4Bk_within : writesWithin wU4Bk.S0 limU = true := by decide +kernel

theorem u4Bk_cov : (u4Bk.dirty ++ limU).all (coveredP [] [] u4Bk u5D 11) = true := by decide +kernel

theorem u4Bk_inline :
    (formW 200 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.lit 5]).all (hasWord u4Bk wU4Bk.S0) = true := by
  decide +kernel

theorem u4Bk_len : wroteLen wU4Bk.S0 12 = true := by decide +kernel

theorem u4Bk_writes : ((recsU ++ (opsF.take 3).map fun o => (o, 24)).all fun q => untouched wU4Bk.S0 0 q.1 q.2) =
    true := by
  decide +kernel

/-! ## `col(6, 0)` -/

theorem u5D_regs : wU5D.S0.reg .rsp = some (.ptr 0 0) ∧ wU5D.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem u5D_call : callOk2 [] [(.rax, 48)] [] u5D u5M 11 wU5D.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem u5D_writes : (recsFL.all fun q => untouched wU5D.S0 0 q.1 q.2) = true := by decide +kernel

theorem u5D_moved : (([88, 112, 136] ++ opsF.take 4).all fun o => movedOk wU5D.S0 o o) = true := by decide +kernel

theorem u5M_edge : edgeOk2 [] u5M u5B 11 wU5M.S1 [] = true := by decide +kernel

theorem u5M_within : writesWithin wU5M.S1 [] = true := by decide +kernel

theorem u5B_regs : wU5B.S0.reg .rsp = some (.ptr 0 0) ∧ wU5B.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem u5B_call : callOk2 [] [(.rax, 49)] [] u5B u5Mk 12 wU5B.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem u5B_writes : (recsFL.all fun q => untouched wU5B.S0 0 q.1 q.2) = true := by decide +kernel

theorem u5B_moved : (([88, 112, 136] ++ opsF.take 4).all fun o => movedOk wU5B.S0 o o) = true := by decide +kernel

theorem u5Mk_edge : edgeOk2 [] u5Mk u5Bk 12 wU5Mk.S1 [] = true := by decide +kernel

theorem u5Mk_within : writesWithin wU5Mk.S1 [] = true := by decide +kernel

/-! ## The operands' vector -/

/-- The ranges the leaf from `u5Bk` writes: the frame, the buffer and `col(6, 0)`'s leaf. -/
def limUV : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 120), (12, 0, 544)]

/-- **The operands a record at the frame's 280**, from `u5Bk` to `fV`, which drops regions 10 to 12. -/
theorem u5Bk_edge : edgeOk2 [] u5Bk fV 10 wU5Bk.S0 limUV = true := by decide +kernel

theorem u5Bk_within : writesWithin wU5Bk.S0 limUV = true := by decide +kernel

theorem u5Bk_cov : (u5Bk.dirty ++ limUV).all (coveredP [] [] u5Bk fV 10) = true := by decide +kernel

/-- `col(6, 0)` the buffer's fifth form (at 96), its leaf region 12, its key region 11; the vector's header. -/
theorem u5Bk_words :
    (formWr 10 96 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.lit 6] ++
      [(⟨0, 280, 8, .lit 5⟩ : Write), ⟨0, 288, 8, .ptr 10 0⟩, ⟨0, 296, 8, .lit 5⟩]).all
      (hasWord u5Bk wU5Bk.S0) = true := by
  decide +kernel

theorem u5Bk_len : wroteLen wU5Bk.S0 12 = true := by decide +kernel

/-- The four forms copied into the buffer: each one's root and length, its height `0`. -/
theorem u5Bk_copies : (List.range 4).all (fun i => copied wU5Bk.S0 10 (24 * i) 0 (opsF.getD i 0) 1 &&
    copied wU5Bk.S0 10 (24 * i + 16) 0 (opsF.getD i 0 + 16) 1 && wrote wU5Bk.S0 10 (24 * i + 8) (.lit 0)) = true := by
  decide +kernel

/-- The four forms' height words on the frame, `0`, as the cut knows them. -/
theorem u5Bk_known : (opsF.all fun o => u5Bk.words.contains ⟨0, o + 8, 8, .lit 0⟩) = true := by decide +kernel

theorem u5Bk_writes : (recsU.all fun q => untouched wU5Bk.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `bytecode` -/

/-- `bytecode`'s arguments: RDI the `Flushes` (the frame's 408), RSI `pc` (`0`), RDX `cnt_bc` (ghost 34), RCX
`OP_DEREF` (`3`), R8 the operands (the frame's 280). -/
theorem fV_regs : wUV.S0.reg .rsp = some (.ptr 0 0) ∧ wUV.S0.reg .rdi = some (.ptr 0 408) ∧
    wUV.S0.reg .rsi = some (.lit 0) ∧ wUV.S0.reg .rdx = some (.var 34) ∧ wUV.S0.reg .rcx = some (.lit 3) ∧
    wUV.S0.reg .r8 = some (.ptr 0 280) := by
  decide +kernel

/-- **`bytecode`**, from `fV` to `fBC`. -/
theorem fV_call : callOk2 [] [] [] fV fBC 10 wUV.S0 [(0, 0, 2064)]
    ([(408, 48), (280, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem fV_writes : ((recsU ++ [(280, 24)]).all fun q => untouched wUV.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
