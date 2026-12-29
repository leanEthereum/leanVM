module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `limb`'s walks after `value_column`

The walks from `value_column`'s return (`cV`: no column, or `malloc(16)`), the key's buffer and `malloc(544)` (`cM1`,
`cN1`), the leaf (`cM2`, `cN2`: the term `prod(val, column, 0)` built inline at the frame's 64), `layout_limb`'s call
(`cT t`), the two `add`s (`cL t`, `cA`) and the return (`cX`), with their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-- The smaller and the larger of `x` and `y`, as the code's `cmov`s compute them. -/
def minS (x y : Sym) : Sym := .ite (.cmp .ult .W64 x y) x y
def maxS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y

/-! ## After `value_column` -/

sym_walk wV := run code jt cuts cV.i cV.S

theorem v_edge : edgeOk2 [] cV (cT false) 21 wV.S0 [] = true := by decide +kernel
theorem v_within : writesWithin wV.S0 [] = true := by decide +kernel
theorem v_cov : (cV.dirty ++ []).all (coveredP [] [] cV (cT false) 21) = true := by decide +kernel
theorem v_regs : wV.S1.reg .rsp = some (.ptr 0 16) ∧ wV.S1.reg .rdi = some (.lit 16) := by decide +kernel
theorem v_call : callOk2 [] [(.rax, 50)] [] cV cM1 21 wV.S1 [(0, 0, 640)] [(0, 0, 16)] [] = true := by
  decide +kernel
theorem v_cov1 : (cV.dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all (coveredP [] (exOf [(.rax, 50)] []) cV cM1 21) =
    true := by
  decide +kernel

/-! ## The key and `malloc(544)` -/

sym_walk wM1 := run code jt cuts cM1.i cM1.S

theorem m1_edge : edgeOk2 [] cM1 cN1 21 wM1.S1 [] = true := by decide +kernel
theorem m1_within : writesWithin wM1.S1 [] = true := by decide +kernel

sym_walk wN1 := run code jt cuts cN1.i cN1.S

theorem n1_regs : wN1.S0.reg .rsp = some (.ptr 0 16) ∧ wN1.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem n1_call : callOk2 [(55, minS (.var 47) (.var 42)), (56, maxS (.var 47) (.var 42))] [(.rax, 51)] [] cN1 cM2
    22 wN1.S0 [(0, 0, 640), (21, 0, 16)] [(0, 0, 16)] [] = true := by
  decide +kernel
theorem n1_cov : (cN1.dirty ++ [(0, 0, 640), (21, 0, 16)] ++ [(0, 0, 16)]).all
    (coveredP [(55, minS (.var 47) (.var 42)), (56, maxS (.var 47) (.var 42))] (exOf [(.rax, 51)] []) cN1 cM2 21) =
    true := by
  decide +kernel

/-! ## The leaf -/

sym_walk wM2 := run code jt cuts cM2.i cM2.S

theorem m2_edge : edgeOk2 [] cM2 cN2 22 wM2.S1 [] = true := by decide +kernel
theorem m2_within : writesWithin wM2.S1 [] = true := by decide +kernel

sym_walk wN2 := run code jt cuts cN2.i cN2.S

theorem n2_edge : edgeOk2 [] cN2 (cT true) 21 wN2.S0 [(0, 0, 640), (22, 0, 544)] = true := by decide +kernel
theorem n2_cov : (cN2.dirty ++ [(0, 0, 640), (22, 0, 544)]).all (coveredP [] [] cN2 (cT true) 21) = true := by
  decide +kernel
theorem n2_inline : (formW 64 22 ++ (leafW 22 21 2).take 7 ++ keyW 21 [.var 55, .var 56]).all
    (hasWord cN2 wN2.S0) = true := by
  decide +kernel
theorem n2_len : wroteLen wN2.S0 22 = true := by decide +kernel

/-! ## `layout_limb` -/

sym_walk wTf := run code jt cuts (cT false).i (cT false).S
sym_walk wTt := run code jt cuts (cT true).i (cT true).S

theorem t_regs (t : Bool) :
    let S := if t then wTt.S0 else wTf.S0
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 128) ∧ S.reg .rsi = some (.var 3) ∧
      S.reg .rdx = some (.bin .add .W64 (.lit 18) (.var 2)) ∧ S.reg .rcx = some (.var 8) ∧
      S.reg .r8 = some (.bin .add .W64 (.lit 18) (.var 9)) ∧ S.reg .r9 = some (.var 43) ∧
      hasWord (cT t) S ⟨0, 8, 8, .lit 1⟩ = true ∧ hasWord (cT t) S ⟨0, 16, 8, .var 44⟩ = true ∧
      untouched S 0 64 24 = true := by
  cases t <;> decide +kernel
theorem t_call (t : Bool) : callOk2 [] [] [] (cT t) (cL t) 21 (if t then wTt.S0 else wTf.S0) [(0, 0, 640)]
    [(0, 0, 0), (0, 128, 152)] [] = true := by
  cases t <;> decide +kernel
theorem t_cov (t : Bool) : ((cT t).dirty ++ [(0, 0, 640)] ++ [(0, 0, 0), (0, 128, 152)]).all
    (coveredP [] (exOf [] []) (cT t) (cL t) 21) = true := by
  cases t <;> decide +kernel

/-! ## The `add`s -/

sym_walk wLf := run code jt cuts (cL false).i (cL false).S

theorem lf_regs : wLf.S0.reg .rsp = some (.ptr 0 16) ∧ wLf.S0.reg .rdi = some (.var 5) ∧
    wLf.S0.reg .rsi = some (.ptr 0 128) ∧ wLf.S0.reg .rdx = some (.ptr 0 176) ∧
    hasWord (cL false) wLf.S0 ⟨0, 176, 8, .lit 0⟩ = true ∧ hasWord (cL false) wLf.S0 ⟨0, 192, 8, .lit 0⟩ = true ∧
    untouched wLf.S0 0 128 24 = true := by
  decide +kernel
theorem lf_call : callOk2 [] [] [] (cL false) cX 21 wLf.S0 [(0, 0, 640)] [(0, 0, 16), (0, 128, 152), (0, 176, 200)] [] =
    true := by
  decide +kernel
theorem lf_cov : ((cL false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16), (0, 128, 152), (0, 176, 200)]).all
    (coveredP [] (exOf [] []) (cL false) cX 21) = true := by
  decide +kernel

sym_walk wLt := run code jt cuts (cL true).i (cL true).S

theorem lt_regs : wLt.S0.reg .rsp = some (.ptr 0 16) ∧ wLt.S0.reg .rdi = some (.ptr 0 152) ∧
    wLt.S0.reg .rsi = some (.ptr 0 176) ∧ wLt.S0.reg .rdx = some (.ptr 0 200) ∧
    hasWord (cL true) wLt.S0 ⟨0, 176, 8, .lit 0⟩ = true ∧ hasWord (cL true) wLt.S0 ⟨0, 192, 8, .lit 0⟩ = true ∧
    untouched wLt.S0 0 128 24 = true ∧ movedOk wLt.S0 64 200 = true := by
  decide +kernel
theorem lt_call : callOk2 [] [] [] (cL true) cA 21 wLt.S0 [(0, 0, 640)]
    [(0, 0, 16), (0, 152, 176), (0, 176, 200), (0, 200, 224)] [] = true := by
  decide +kernel
theorem lt_cov : ((cL true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16), (0, 152, 176), (0, 176, 200), (0, 200, 224)]).all
    (coveredP [] (exOf [] []) (cL true) cA 21) = true := by
  decide +kernel

sym_walk wA := run code jt cuts cA.i cA.S

theorem a_regs : wA.S0.reg .rsp = some (.ptr 0 16) ∧ wA.S0.reg .rdi = some (.var 5) ∧
    wA.S0.reg .rsi = some (.ptr 0 128) ∧ wA.S0.reg .rdx = some (.ptr 0 176) ∧
    untouched wA.S0 0 128 24 = true ∧ movedOk wA.S0 152 176 = true := by
  decide +kernel
theorem a_call : callOk2 [] [] [] cA cX 21 wA.S0 [(0, 0, 640)] [(0, 0, 16), (0, 128, 152), (0, 176, 200)] [] = true :=
    by
  decide +kernel
theorem a_cov : (cA.dirty ++ [(0, 0, 640)] ++ [(0, 0, 16), (0, 128, 152), (0, 176, 200)]).all
    (coveredP [] (exOf [] []) cA cX 21) = true := by
  decide +kernel

/-! ## The return -/

sym_walk wX := run code jt cuts cX.i cX.S

theorem x_exit : exitOk 640 cX.toCut wX.S0 (.var 16) [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Limb
