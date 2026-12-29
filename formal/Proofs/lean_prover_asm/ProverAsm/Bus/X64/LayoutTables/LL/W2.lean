module

public import ProverAsm.Bus.X64.LayoutTables.LL.W1
public meta import ProverAsm.Bus.X64.LayoutTables.LL.W1

/-!
# `layout_limb`'s walks: `b`'s form and the array

After `a`'s forms, `b` set or not (`aP2`); `prod(flag, b, 0)` from two `malloc`s, inline (`bP` to `bN2`, after `a`'s
forms or alone); the array of the three `Option<Form>`s moved to the frame's 48 (`cR`), the records moved with it.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-! ## After `a`'s two forms -/

sym_walk wAP2 := run code jt cuts aP2.i aP2.S

theorem ap2_b : edgeOk2 [] aP2 (bP true) 7 wAP2.S0 [(0, 0, 544)] = true := by decide +kernel
theorem ap2_un : untouched wAP2.S0 0 168 24 = true ∧ untouched wAP2.S0 0 48 24 = true := by decide +kernel
theorem ap2_r : edgeOk2 [] aP2 (cR [true, true, false]) 7 wAP2.S1 [(0, 0, 544)] = true := by decide +kernel
theorem ap2_mv : movedOk wAP2.S1 168 64 = true ∧ movedOk wAP2.S1 48 96 = true := by decide +kernel

/-! ## `prod(flag, b, 0)` -/

sym_walk wBPt := run code jt cuts (bP true).i (bP true).S

theorem bpt_regs : wBPt.S0.reg .rsp = some (.ptr 0 0) ∧ wBPt.S0.reg .rdi = some (.lit 16) := by decide +kernel
theorem bpt_call : callOk2 [] [(.rax, 54)] [] (bP true) (bM1 true) 7 wBPt.S0 [(0, 0, 544)] [] [] = true := by
  decide +kernel

sym_walk wBM1t := run code jt cuts (bM1 true).i (bM1 true).S

theorem bm1t_edge : edgeOk2 [] (bM1 true) (bN1 true) 7 wBM1t.S1 [] = true := by decide +kernel
theorem bm1t_within : writesWithin wBM1t.S1 [] = true := by decide +kernel

sym_walk wBN1t := run code jt cuts (bN1 true).i (bN1 true).S

theorem bn1t_regs : wBN1t.S0.reg .rsp = some (.ptr 0 0) ∧ wBN1t.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem bn1t_call : callOk2 [(58, minS (.var 26) (.var 9)), (59, maxS (.var 26) (.var 9))] [(.rax, 57)] []
    (bN1 true) (bM2 true) 8 wBN1t.S0 [(0, 0, 544), (7, 0, 16)] [] [] = true := by
  decide +kernel

sym_walk wBM2t := run code jt cuts (bM2 true).i (bM2 true).S

theorem bm2t_edge : edgeOk2 [] (bM2 true) (bN2 true) 8 wBM2t.S1 [] = true := by decide +kernel
theorem bm2t_within : writesWithin wBM2t.S1 [] = true := by decide +kernel

sym_walk wBN2t := run code jt cuts (bN2 true).i (bN2 true).S

theorem bn2t_edge : edgeOk2 [] (bN2 true) (cR [true, true, true]) 7 wBN2t.S0 [(0, 0, 544), (8, 0, 544)] = true := by
  decide +kernel
theorem bn2t_inline : (formW 128 8 ++ (leafW 8 7 2).take 7 ++ keyW 7 [.var 58, .var 59]).all
    (hasWord (bN2 true) wBN2t.S0) = true := by
  decide +kernel
theorem bn2t_len : wroteLen wBN2t.S0 8 = true := by decide +kernel

sym_walk wBPf := run code jt cuts (bP false).i (bP false).S

theorem bpf_regs : wBPf.S0.reg .rsp = some (.ptr 0 0) ∧ wBPf.S0.reg .rdi = some (.lit 16) := by decide +kernel
theorem bpf_call : callOk2 [] [(.rax, 54)] [] (bP false) (bM1 false) 7 wBPf.S0 [(0, 0, 544)] [] [] = true := by
  decide +kernel

sym_walk wBM1f := run code jt cuts (bM1 false).i (bM1 false).S

theorem bm1f_edge : edgeOk2 [] (bM1 false) (bN1 false) 7 wBM1f.S1 [] = true := by decide +kernel
theorem bm1f_within : writesWithin wBM1f.S1 [] = true := by decide +kernel

sym_walk wBN1f := run code jt cuts (bN1 false).i (bN1 false).S

theorem bn1f_regs : wBN1f.S0.reg .rsp = some (.ptr 0 0) ∧ wBN1f.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem bn1f_call : callOk2 [(58, minS (.var 26) (.var 9)), (59, maxS (.var 26) (.var 9))] [(.rax, 57)] []
    (bN1 false) (bM2 false) 8 wBN1f.S0 [(0, 0, 544), (7, 0, 16)] [] [] = true := by
  decide +kernel

sym_walk wBM2f := run code jt cuts (bM2 false).i (bM2 false).S

theorem bm2f_edge : edgeOk2 [] (bM2 false) (bN2 false) 8 wBM2f.S1 [] = true := by decide +kernel
theorem bm2f_within : writesWithin wBM2f.S1 [] = true := by decide +kernel

sym_walk wBN2f := run code jt cuts (bN2 false).i (bN2 false).S

theorem bn2f_edge : edgeOk2 [] (bN2 false) (cR [false, false, true]) 7 wBN2f.S0 [(0, 0, 544), (8, 0, 544)] = true := by
  decide +kernel
theorem bn2f_inline : (formW 128 8 ++ (leafW 8 7 2).take 7 ++ keyW 7 [.var 58, .var 59]).all
    (hasWord (bN2 false) wBN2f.S0) = true := by
  decide +kernel
theorem bn2f_len : wroteLen wBN2f.S0 8 = true := by decide +kernel

theorem bpt_un : untouched wBPt.S0 0 168 24 = true ∧ untouched wBPt.S0 0 48 24 = true := by decide +kernel
theorem bn1t_un : untouched wBN1t.S0 0 168 24 = true ∧ untouched wBN1t.S0 0 48 24 = true := by decide +kernel
theorem bn2t_mv : movedOk wBN2t.S0 168 64 = true ∧ movedOk wBN2t.S0 48 96 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.LL
