module

public import ProverAsm.Bus.X64.LayoutTables.LL.W3
public meta import ProverAsm.Bus.X64.LayoutTables.LL.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec

/-!
# `layout_limb`'s walks: `a = b`

`constant(E::ZERO)` from `malloc(544)`, inline, a record at the frame's 8 (`kN1`); `a` unset, its copy to the result
(`kC`); `a` set, `col(a, 0)` written to the result (`kQ` to `kN3`), then the constant dropped as `BTreeMap`'s
`IntoIter` drops it: two `dying_next`s (`kD`, `kE`), the key's capacity read at its handle (`kF`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-! ## `a = b`: `constant(E::ZERO)` -/

sym_walk wKP := run code jt cuts kP.i kP.S

theorem kp_regs : wKP.S0.reg .rsp = some (.ptr 0 0) ∧ wKP.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem kp_call : callOk2 [] [(.rax, 51)] [] kP kM1 7 wKP.S0 [(0, 0, 544)] [] [] = true := by decide +kernel

sym_walk wKM1 := run code jt cuts kM1.i kM1.S

theorem km1_edge : edgeOk2 [] kM1 kN1 7 wKM1.S1 [] = true := by decide +kernel
theorem km1_within : writesWithin wKM1.S1 [] = true := by decide +kernel

sym_walk wKN1 := run code jt cuts kN1.i kN1.S

theorem kn1_c : edgeOk2 [] kN1 kC 7 wKN1.S0 [(0, 0, 544), (7, 0, 544)] = true := by decide +kernel
theorem kn1_q : edgeOk2 [] kN1 kQ 8 wKN1.S0 [(0, 0, 544), (7, 0, 544)] = true := by decide +kernel
theorem kn1_inline : (Tables.formWr 0 8 7 ++ Tables.constW 7).all (hasWord kN1 wKN1.S0) = true := by
  decide +kernel
theorem kn1_len : wroteLen wKN1.S0 7 = true := by decide +kernel

sym_walk wKC := run code jt cuts kC.i kC.S

theorem kc_exit : exitOk 544 kC.toCut wKC.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel
theorem kc_copy : copied wKC.S0 1 0 0 8 3 = true ∧ untouched wKC.S0 0 8 24 = true := by decide +kernel

/-! ## `col(a, 0)` -/

sym_walk wKQ := run code jt cuts kQ.i kQ.S

theorem kq_regs : wKQ.S0.reg .rsp = some (.ptr 0 0) ∧ wKQ.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem kq_call : callOk2 [] [(.rax, 52)] [] kQ kM2 8 wKQ.S0 [(0, 0, 544)] [] [] = true := by decide +kernel
theorem kq_un : untouched wKQ.S0 0 8 24 = true := by decide +kernel

sym_walk wKM2 := run code jt cuts kM2.i kM2.S

theorem km2_edge : edgeOk2 [] kM2 kN2 8 wKM2.S1 [] = true := by decide +kernel
theorem km2_within : writesWithin wKM2.S1 [] = true := by decide +kernel

sym_walk wKN2 := run code jt cuts kN2.i kN2.S

theorem kn2_regs : wKN2.S0.reg .rsp = some (.ptr 0 0) ∧ wKN2.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem kn2_call : callOk2 [] [(.rax, 53)] [] kN2 kM3 9 wKN2.S0 [(0, 0, 544), (8, 0, 8)] [] [] = true := by
  decide +kernel
theorem kn2_un : untouched wKN2.S0 0 8 24 = true := by decide +kernel

sym_walk wKM3 := run code jt cuts kM3.i kM3.S

theorem km3_edge : edgeOk2 [] kM3 kN3 9 wKM3.S1 [] = true := by decide +kernel
theorem km3_within : writesWithin wKM3.S1 [] = true := by decide +kernel

sym_walk wKN3 := run code jt cuts kN3.i kN3.S

theorem kn3_edge : edgeOk2 [] kN3 kD1 10 wKN3.S0 [(0, 0, 544), (9, 0, 544), (1, 0, 24)] = true := by
  decide +kernel
theorem kn3_inline : (Tables.formWr 1 0 9 ++ (leafW 9 8 1).take 7 ++ keyW 8 [.var 25]).all
    (hasWord kN3 wKN3.S0) = true := by
  decide +kernel
theorem kn3_len : wroteLen wKN3.S0 9 = true := by decide +kernel
theorem kn3_un : untouched wKN3.S0 0 8 24 = true := by decide +kernel

/-! ## The constant's drop -/

/-- The frame's ranges `dying_next` writes, after the callee's empty frame range: the front handle (the frame's 40,
32 bytes), the length (104) and the result's handle (160, 24 bytes). -/
def dnW : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 40, 72), (0, 104, 112), (0, 160, 184)]

/-- The handle's words, ghosts 60 to 62. -/
def dnRes : List (Nat × Nat × Nat) := [(0, 160, 60), (0, 168, 61), (0, 176, 62)]

sym_walk wKD1 := run code jt cuts kD1.i kD1.S

theorem kd1_regs : wKD1.S0.reg .rsp = some (.ptr 0 0) ∧ wKD1.S0.reg .rdi = some (.ptr 0 160) ∧
    wKD1.S0.reg .rsi = some (.ptr 0 40) := by
  decide +kernel
theorem kd1_call : callOk2 [] [] dnRes kD1 kE1 10 wKD1.S0 [(0, 0, 544)] dnW [] = true := by decide +kernel
theorem kd1_un : untouched wKD1.S0 0 40 8 = true ∧ untouched wKD1.S0 0 48 8 = true ∧
    untouched wKD1.S0 0 56 8 = true ∧ untouched wKD1.S0 0 64 8 = true ∧ untouched wKD1.S0 0 104 8 = true := by
  decide +kernel

sym_walk wKE1 := run code jt cuts kE1.i kE1.S

theorem ke1_edge : edgeOk2 [] kE1 kF1 10 wKE1.S1 [] = true := by decide +kernel
theorem ke1_within : writesWithin wKE1.S1 [] = true := by decide +kernel

sym_walk wKF1 := run code jt cuts kF1.i kF1.S

theorem kf1_edge : edgeOk2 [] kF1 kD2 7 wKF1.S0 [] = true := by decide +kernel
theorem kf1_within : writesWithin wKF1.S0 [] = true := by decide +kernel
theorem kf1_col : (Tables.formWr 1 0 9 ++ (leafW 9 8 1).take 7 ++ keyW 8 [.var 25]).all (hasWord kF1 wKF1.S0) = true ∧
    Tables.hasLen kF1 wKF1.S0 9 = true ∧ hasWord kF1 wKF1.S0 ⟨7, 8, 8, .lit 0⟩ = true := by
  decide +kernel

sym_walk wKD2 := run code jt cuts kD2.i kD2.S

theorem kd2_regs : wKD2.S0.reg .rsp = some (.ptr 0 0) ∧ wKD2.S0.reg .rdi = some (.ptr 0 160) ∧
    wKD2.S0.reg .rsi = some (.ptr 0 40) := by
  decide +kernel
theorem kd2_un : untouched wKD2.S0 0 40 8 = true ∧ untouched wKD2.S0 0 48 8 = true ∧
    untouched wKD2.S0 0 56 8 = true ∧ untouched wKD2.S0 0 64 8 = true ∧ untouched wKD2.S0 0 104 8 = true := by
  decide +kernel
theorem kd2_call : callOk2 [] [] dnRes kD2 kE2 7 wKD2.S0 [(0, 0, 544)] dnW [] = true := by decide +kernel

sym_walk wKE2 := run code jt cuts kE2.i kE2.S

theorem ke2_exit : exitOk 544 kE2.toCut wKE2.S0 (.var 16) [] = true := by decide +kernel

/-! ## The constant's record kept -/

theorem k_kept : keptK kQ wKQ.S0 8 = true ∧ keptK kM2 wKM2.S1 8 = true ∧ keptK kN2 wKN2.S0 8 = true ∧
    keptK kM3 wKM3.S1 8 = true ∧ keptK kN3 wKN3.S0 8 = true ∧ keptK kD1 wKD1.S0 8 = true ∧
    keptK kE1 wKE1.S1 8 = true ∧ keptK kF1 wKF1.S0 8 = true ∧ keptK kD2 wKD2.S0 8 = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.LL
