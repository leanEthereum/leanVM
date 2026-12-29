module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W5
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W5
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `flushes_arith`'s walks: the branch without `multiply`

From `b0`: for each lane, `col(va[i], 0)` and `col(vb[i], 0)` built inline at the frame's 40 and 144 (a key's
buffer, region 9, and a leaf, region 10, each), `<Form as Add>::add` into the frame's 400, and the leaf after it,
which moves the sum to the frame's 216, 240, or, with the other two, the three sums to the frame's 40, 64 and 88
(`s3` to `t0`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen movedOk)

set_option Elab.async false

@[expose] public section

sym_walk wB0 := run code jt cutsA b0.i b0.S
sym_walk wQ1 := run code jt cutsA q1.i q1.S
sym_walk wK1 := run code jt cutsA k1.i k1.S
sym_walk wQ2 := run code jt cutsA q2.i q2.S
sym_walk wL2 := run code jt cutsA l2.i l2.S
sym_walk wF1 := run code jt cutsA f1.i f1.S
sym_walk wQ3 := run code jt cutsA q3.i q3.S
sym_walk wK3 := run code jt cutsA k3.i k3.S
sym_walk wQ4 := run code jt cutsA q4.i q4.S
sym_walk wL4 := run code jt cutsA l4.i l4.S
sym_walk wF2 := run code jt cutsA f2.i f2.S
sym_walk wS1 := run code jt cutsA s1.i s1.S
sym_walk wA1 := run code jt cutsA a1.i a1.S
sym_walk wQ5 := run code jt cutsA q5.i q5.S
sym_walk wK5 := run code jt cutsA k5.i k5.S
sym_walk wQ6 := run code jt cutsA q6.i q6.S
sym_walk wL6 := run code jt cutsA l6.i l6.S
sym_walk wF3 := run code jt cutsA f3.i f3.S
sym_walk wQ7 := run code jt cutsA q7.i q7.S
sym_walk wK7 := run code jt cutsA k7.i k7.S
sym_walk wQ8 := run code jt cutsA q8.i q8.S
sym_walk wL8 := run code jt cutsA l8.i l8.S
sym_walk wF4 := run code jt cutsA f4.i f4.S
sym_walk wS2 := run code jt cutsA s2.i s2.S
sym_walk wA2 := run code jt cutsA a2.i a2.S
sym_walk wQ9 := run code jt cutsA q9.i q9.S
sym_walk wK9 := run code jt cutsA k9.i k9.S
sym_walk wQ10 := run code jt cutsA q10.i q10.S
sym_walk wL10 := run code jt cutsA l10.i l10.S
sym_walk wF5 := run code jt cutsA f5.i f5.S
sym_walk wQ11 := run code jt cutsA q11.i q11.S
sym_walk wK11 := run code jt cutsA k11.i k11.S
sym_walk wQ12 := run code jt cutsA q12.i q12.S
sym_walk wL12 := run code jt cutsA l12.i l12.S
sym_walk wF6 := run code jt cutsA f6.i f6.S
sym_walk wS3 := run code jt cutsA s3.i s3.S

/-- The ranges a one-column inline form's last leaf writes: the frame, the key's buffer and the leaf. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, 688), (9, 0, 8), (10, 0, 544)]

/-! ## Lane 0 -/

theorem b0_regs : wB0.S0.reg .rsp = some (.ptr 0 0) ∧ wB0.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem b0_call : callOk2 [] [(.rax, 50)] [] b0 q1 9 wB0.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem b0_writes : ([(424, 48)].all fun q => untouched wB0.S0 0 q.1 q.2) = true := by decide +kernel

theorem q1_edge : edgeOk2 [] q1 k1 9 wQ1.S1 [] = true := by decide +kernel

theorem q1_within : writesWithin wQ1.S1 [] = true := by decide +kernel

theorem k1_regs : wK1.S0.reg .rsp = some (.ptr 0 0) ∧ wK1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k1_call : callOk2 [] [(.rax, 51)] [] k1 q2 10 wK1.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k1_writes : ([(424, 48)].all fun q => untouched wK1.S0 0 q.1 q.2) = true := by decide +kernel

theorem q2_edge : edgeOk2 [] q2 l2 10 wQ2.S1 [] = true := by decide +kernel

theorem q2_within : writesWithin wQ2.S1 [] = true := by decide +kernel

/-- **The form at the frame's 40**, from `l2` to `f1`, which drops regions 9 and 10. -/
theorem l2_edge : edgeOk2 [] l2 f1 9 wL2.S0 limB = true := by decide +kernel

theorem l2_within : writesWithin wL2.S0 limB = true := by decide +kernel

theorem l2_inline :
    (formW 40 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 40]).all (hasWord l2 wL2.S0) = true := by
  decide +kernel

theorem l2_len : wroteLen wL2.S0 10 = true := by decide +kernel

theorem l2_writes : ([(424, 48)].all fun q => untouched wL2.S0 0 q.1 q.2) = true := by decide +kernel

theorem f1_regs : wF1.S0.reg .rsp = some (.ptr 0 0) ∧ wF1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem f1_call : callOk2 [] [(.rax, 50)] [] f1 q3 9 wF1.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem f1_writes : ([(424, 48), (40, 24)].all fun q => untouched wF1.S0 0 q.1 q.2) = true := by decide +kernel

theorem q3_edge : edgeOk2 [] q3 k3 9 wQ3.S1 [] = true := by decide +kernel

theorem q3_within : writesWithin wQ3.S1 [] = true := by decide +kernel

theorem k3_regs : wK3.S0.reg .rsp = some (.ptr 0 0) ∧ wK3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k3_call : callOk2 [] [(.rax, 51)] [] k3 q4 10 wK3.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k3_writes : ([(424, 48), (40, 24)].all fun q => untouched wK3.S0 0 q.1 q.2) = true := by decide +kernel

theorem q4_edge : edgeOk2 [] q4 l4 10 wQ4.S1 [] = true := by decide +kernel

theorem q4_within : writesWithin wQ4.S1 [] = true := by decide +kernel

/-- **The form at the frame's 144**, from `l4` to `f2`, which drops regions 9 and 10. -/
theorem l4_edge : edgeOk2 [] l4 f2 9 wL4.S0 limB = true := by decide +kernel

theorem l4_within : writesWithin wL4.S0 limB = true := by decide +kernel

theorem l4_inline :
    (formW 144 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 43]).all (hasWord l4 wL4.S0) = true := by
  decide +kernel

theorem l4_len : wroteLen wL4.S0 10 = true := by decide +kernel

theorem l4_writes : ([(424, 48), (40, 24)].all fun q => untouched wL4.S0 0 q.1 q.2) = true := by decide +kernel

/-- `add`'s arguments: RDI the frame's 400, RSI 40, RDX 144. -/
theorem f2_regs : wF2.S0.reg .rsp = some (.ptr 0 0) ∧ wF2.S0.reg .rdi = some (.ptr 0 400) ∧
    wF2.S0.reg .rsi = some (.ptr 0 40) ∧ wF2.S0.reg .rdx = some (.ptr 0 144) := by
  decide +kernel

/-- **`add`**, from `f2` to `s1`. -/
theorem f2_call : callOk2 [] [] [] f2 s1 9 wF2.S0 [(0, 0, 688)]
    ([(400, 24), (40, 24), (144, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem f2_writes : ([(424, 48), (40, 24), (144, 24)].all fun q => untouched wF2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **The sums moved**, from `s1` to `a1`. -/
theorem s1_edge : edgeOk2 [] s1 a1 9 wS1.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s1_within : writesWithin wS1.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s1_moved : (movedOk wS1.S0 400 216) = true := by decide +kernel

theorem s1_writes : ([(424, 48)].all fun q => untouched wS1.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## Lane 1 -/

theorem a1_regs : wA1.S0.reg .rsp = some (.ptr 0 0) ∧ wA1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem a1_call : callOk2 [] [(.rax, 50)] [] a1 q5 9 wA1.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem a1_writes : ([(424, 48), (216, 24)].all fun q => untouched wA1.S0 0 q.1 q.2) = true := by decide +kernel

theorem q5_edge : edgeOk2 [] q5 k5 9 wQ5.S1 [] = true := by decide +kernel

theorem q5_within : writesWithin wQ5.S1 [] = true := by decide +kernel

theorem k5_regs : wK5.S0.reg .rsp = some (.ptr 0 0) ∧ wK5.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k5_call : callOk2 [] [(.rax, 51)] [] k5 q6 10 wK5.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k5_writes : ([(424, 48), (216, 24)].all fun q => untouched wK5.S0 0 q.1 q.2) = true := by decide +kernel

theorem q6_edge : edgeOk2 [] q6 l6 10 wQ6.S1 [] = true := by decide +kernel

theorem q6_within : writesWithin wQ6.S1 [] = true := by decide +kernel

/-- **The form at the frame's 40**, from `l6` to `f3`, which drops regions 9 and 10. -/
theorem l6_edge : edgeOk2 [] l6 f3 9 wL6.S0 limB = true := by decide +kernel

theorem l6_within : writesWithin wL6.S0 limB = true := by decide +kernel

theorem l6_inline :
    (formW 40 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 41]).all (hasWord l6 wL6.S0) = true := by
  decide +kernel

theorem l6_len : wroteLen wL6.S0 10 = true := by decide +kernel

theorem l6_writes : ([(424, 48), (216, 24)].all fun q => untouched wL6.S0 0 q.1 q.2) = true := by decide +kernel

theorem f3_regs : wF3.S0.reg .rsp = some (.ptr 0 0) ∧ wF3.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem f3_call : callOk2 [] [(.rax, 50)] [] f3 q7 9 wF3.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem f3_writes : ([(424, 48), (216, 24), (40, 24)].all fun q => untouched wF3.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q7_edge : edgeOk2 [] q7 k7 9 wQ7.S1 [] = true := by decide +kernel

theorem q7_within : writesWithin wQ7.S1 [] = true := by decide +kernel

theorem k7_regs : wK7.S0.reg .rsp = some (.ptr 0 0) ∧ wK7.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k7_call : callOk2 [] [(.rax, 51)] [] k7 q8 10 wK7.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k7_writes : ([(424, 48), (216, 24), (40, 24)].all fun q => untouched wK7.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q8_edge : edgeOk2 [] q8 l8 10 wQ8.S1 [] = true := by decide +kernel

theorem q8_within : writesWithin wQ8.S1 [] = true := by decide +kernel

/-- **The form at the frame's 144**, from `l8` to `f4`, which drops regions 9 and 10. -/
theorem l8_edge : edgeOk2 [] l8 f4 9 wL8.S0 limB = true := by decide +kernel

theorem l8_within : writesWithin wL8.S0 limB = true := by decide +kernel

theorem l8_inline :
    (formW 144 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 44]).all (hasWord l8 wL8.S0) = true := by
  decide +kernel

theorem l8_len : wroteLen wL8.S0 10 = true := by decide +kernel

theorem l8_writes : ([(424, 48), (216, 24), (40, 24)].all fun q => untouched wL8.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-- `add`'s arguments: RDI the frame's 400, RSI 40, RDX 144. -/
theorem f4_regs : wF4.S0.reg .rsp = some (.ptr 0 0) ∧ wF4.S0.reg .rdi = some (.ptr 0 400) ∧
    wF4.S0.reg .rsi = some (.ptr 0 40) ∧ wF4.S0.reg .rdx = some (.ptr 0 144) := by
  decide +kernel

/-- **`add`**, from `f4` to `s2`. -/
theorem f4_call : callOk2 [] [] [] f4 s2 9 wF4.S0 [(0, 0, 688)]
    ([(400, 24), (40, 24), (144, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem f4_writes : ([(424, 48), (216, 24), (40, 24), (144, 24)].all fun q => untouched wF4.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **The sums moved**, from `s2` to `a2`. -/
theorem s2_edge : edgeOk2 [] s2 a2 9 wS2.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s2_within : writesWithin wS2.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s2_moved : (movedOk wS2.S0 216 216 && movedOk wS2.S0 400 240) = true := by decide +kernel

theorem s2_writes : ([(424, 48)].all fun q => untouched wS2.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## Lane 2 -/

theorem a2_regs : wA2.S0.reg .rsp = some (.ptr 0 0) ∧ wA2.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem a2_call : callOk2 [] [(.rax, 50)] [] a2 q9 9 wA2.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem a2_writes : ([(424, 48), (216, 24), (240, 24)].all fun q => untouched wA2.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q9_edge : edgeOk2 [] q9 k9 9 wQ9.S1 [] = true := by decide +kernel

theorem q9_within : writesWithin wQ9.S1 [] = true := by decide +kernel

theorem k9_regs : wK9.S0.reg .rsp = some (.ptr 0 0) ∧ wK9.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k9_call : callOk2 [] [(.rax, 51)] [] k9 q10 10 wK9.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k9_writes : ([(424, 48), (216, 24), (240, 24)].all fun q => untouched wK9.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q10_edge : edgeOk2 [] q10 l10 10 wQ10.S1 [] = true := by decide +kernel

theorem q10_within : writesWithin wQ10.S1 [] = true := by decide +kernel

/-- **The form at the frame's 40**, from `l10` to `f5`, which drops regions 9 and 10. -/
theorem l10_edge : edgeOk2 [] l10 f5 9 wL10.S0 limB = true := by decide +kernel

theorem l10_within : writesWithin wL10.S0 limB = true := by decide +kernel

theorem l10_inline :
    (formW 40 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 42]).all (hasWord l10 wL10.S0) = true := by
  decide +kernel

theorem l10_len : wroteLen wL10.S0 10 = true := by decide +kernel

theorem l10_writes : ([(424, 48), (216, 24), (240, 24)].all fun q => untouched wL10.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem f5_regs : wF5.S0.reg .rsp = some (.ptr 0 0) ∧ wF5.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem f5_call : callOk2 [] [(.rax, 50)] [] f5 q11 9 wF5.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem f5_writes : ([(424, 48), (216, 24), (240, 24), (40, 24)].all fun q => untouched wF5.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q11_edge : edgeOk2 [] q11 k11 9 wQ11.S1 [] = true := by decide +kernel

theorem q11_within : writesWithin wQ11.S1 [] = true := by decide +kernel

theorem k11_regs : wK11.S0.reg .rsp = some (.ptr 0 0) ∧ wK11.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem k11_call : callOk2 [] [(.rax, 51)] [] k11 q12 10 wK11.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem k11_writes : ([(424, 48), (216, 24), (240, 24), (40, 24)].all fun q => untouched wK11.S0 0 q.1 q.2) = true :=
    by decide +kernel

theorem q12_edge : edgeOk2 [] q12 l12 10 wQ12.S1 [] = true := by decide +kernel

theorem q12_within : writesWithin wQ12.S1 [] = true := by decide +kernel

/-- **The form at the frame's 144**, from `l12` to `f6`, which drops regions 9 and 10. -/
theorem l12_edge : edgeOk2 [] l12 f6 9 wL12.S0 limB = true := by decide +kernel

theorem l12_within : writesWithin wL12.S0 limB = true := by decide +kernel

theorem l12_inline :
    (formW 144 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 45]).all (hasWord l12 wL12.S0) = true := by
  decide +kernel

theorem l12_len : wroteLen wL12.S0 10 = true := by decide +kernel

theorem l12_writes : ([(424, 48), (216, 24), (240, 24), (40, 24)].all fun q => untouched wL12.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-- `add`'s arguments: RDI the frame's 400, RSI 40, RDX 144. -/
theorem f6_regs : wF6.S0.reg .rsp = some (.ptr 0 0) ∧ wF6.S0.reg .rdi = some (.ptr 0 400) ∧
    wF6.S0.reg .rsi = some (.ptr 0 40) ∧ wF6.S0.reg .rdx = some (.ptr 0 144) := by
  decide +kernel

/-- **`add`**, from `f6` to `s3`. -/
theorem f6_call : callOk2 [] [] [] f6 s3 9 wF6.S0 [(0, 0, 688)]
    ([(400, 24), (40, 24), (144, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem f6_writes : ([(424, 48), (216, 24), (240, 24), (40, 24),
    (144, 24)].all fun q => untouched wF6.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **The sums moved**, from `s3` to `t0`. -/
theorem s3_edge : edgeOk2 [] s3 t0 9 wS3.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s3_within : writesWithin wS3.S0 [(0, 0, 688)] = true := by decide +kernel

theorem s3_moved : (movedOk wS3.S0 216 40 && movedOk wS3.S0 240 64 && movedOk wS3.S0 400 88) = true := by decide +kernel

theorem s3_writes : ([(424, 48)].all fun q => untouched wS3.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
