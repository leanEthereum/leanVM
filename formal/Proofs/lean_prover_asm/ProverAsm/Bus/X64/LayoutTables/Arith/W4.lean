module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W3
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `flushes_arith`'s walks: the operands and `bytecode`

From `c5`: the operands' buffer from `malloc(120)` (region 9), `col(o_a, 0)`, `col(o_b, 0)` and `col(o_c, 0)` built
inline (a key's buffer, region 10, and a leaf, region 11, each; the edge after each form dropping its two regions),
the first `constant(E::ZERO)` built inline (a leaf, region 10), then the leaf from `n11` that builds the second
constant in the buffer, copies the four forms into it and writes the vector's header at the frame's 560, and the
call `bytecode` (`d11` to `c6`): each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW formWr leafW keyW hasWord wroteLen constW)

set_option Elab.async false

@[expose] public section

sym_walk wC5 := run code jt cutsA c5.i c5.S

sym_walk wP3 := run code jt cutsA p3.i p3.S

sym_walk wN3 := run code jt cutsA n3.i n3.S

sym_walk wP4 := run code jt cutsA p4.i p4.S

sym_walk wN4 := run code jt cutsA n4.i n4.S

sym_walk wP5 := run code jt cutsA p5.i p5.S

sym_walk wN5 := run code jt cutsA n5.i n5.S

sym_walk wO1 := run code jt cutsA o1.i o1.S

sym_walk wP6 := run code jt cutsA p6.i p6.S

sym_walk wN6 := run code jt cutsA n6.i n6.S

sym_walk wP7 := run code jt cutsA p7.i p7.S

sym_walk wN7 := run code jt cutsA n7.i n7.S

sym_walk wO2 := run code jt cutsA o2.i o2.S

sym_walk wP8 := run code jt cutsA p8.i p8.S

sym_walk wN8 := run code jt cutsA n8.i n8.S

sym_walk wP9 := run code jt cutsA p9.i p9.S

sym_walk wN9 := run code jt cutsA n9.i n9.S

sym_walk wO3 := run code jt cutsA o3.i o3.S

sym_walk wP10 := run code jt cutsA p10.i p10.S

sym_walk wN10 := run code jt cutsA n10.i n10.S

sym_walk wO4 := run code jt cutsA o4.i o4.S

sym_walk wP11 := run code jt cutsA p11.i p11.S

sym_walk wN11 := run code jt cutsA n11.i n11.S

sym_walk wD11 := run code jt cutsA d11.i d11.S

/-- The frame's records from `c5` on, and the operands' first `i` forms. -/
def recsO (i : Nat) : List (Nat × Nat) := (424, 48) :: (opsO.take i).map fun o => (o, 24)

/-- The ranges a one-column inline form's last leaf writes with the operands' buffer: the frame, the key's buffer
and the leaf. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 688), (10, 0, 8), (11, 0, 544)]

/-- The ranges an inline constant's leaf writes: the frame and the leaf. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 688), (10, 0, 544)]

/-! ## The buffer -/

theorem c5_regs : wC5.S0.reg .rsp = some (.ptr 0 0) ∧ wC5.S0.reg .rdi = some (.lit 120) := by decide +kernel

/-- **`malloc(120)`**, from `c5` to `p3`. -/
theorem c5_call : callOk2 [] [(.rax, 52)] [] c5 p3 9 wC5.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem c5_writes : (recsO 0 |>.all fun q => untouched wC5.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `p3` to `n3`: region 9. -/
theorem p3_edge : edgeOk2 [] p3 n3 9 wP3.S1 [] = true := by decide +kernel

theorem p3_within : writesWithin wP3.S1 [] = true := by decide +kernel

/-! ## `col(o_a, 0)`, inline -/

theorem n3_regs : wN3.S0.reg .rsp = some (.ptr 0 0) ∧ wN3.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem n3_call : callOk2 [] [(.rax, 50)] [] n3 p4 10 wN3.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem n3_writes : (recsO 0 |>.all fun q => untouched wN3.S0 0 q.1 q.2) = true := by decide +kernel

theorem p4_edge : edgeOk2 [] p4 n4 10 wP4.S1 [] = true := by decide +kernel

theorem p4_within : writesWithin wP4.S1 [] = true := by decide +kernel

theorem n4_regs : wN4.S0.reg .rsp = some (.ptr 0 0) ∧ wN4.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem n4_call : callOk2 [] [(.rax, 51)] [] n4 p5 11 wN4.S0 [(0, 0, 688), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem n4_writes : (recsO 0 |>.all fun q => untouched wN4.S0 0 q.1 q.2) = true := by decide +kernel

theorem p5_edge : edgeOk2 [] p5 n5 11 wP5.S1 [] = true := by decide +kernel

theorem p5_within : writesWithin wP5.S1 [] = true := by decide +kernel

/-- **The form at the frame's 120**, from `n5` to `o1`, which drops regions 10 and 11. -/
theorem n5_edge : edgeOk2 [] n5 o1 10 wN5.S0 limF = true := by decide +kernel

theorem n5_within : writesWithin wN5.S0 limF = true := by decide +kernel

theorem n5_inline :
    (formW 120 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 33]).all (hasWord n5 wN5.S0) = true := by
  decide +kernel

theorem n5_len : wroteLen wN5.S0 11 = true := by decide +kernel

theorem n5_writes : (recsO 0 |>.all fun q => untouched wN5.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `col(o_b, 0)`, inline -/

theorem o1_regs : wO1.S0.reg .rsp = some (.ptr 0 0) ∧ wO1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem o1_call : callOk2 [] [(.rax, 50)] [] o1 p6 10 wO1.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem o1_writes : (recsO 1 |>.all fun q => untouched wO1.S0 0 q.1 q.2) = true := by decide +kernel

theorem p6_edge : edgeOk2 [] p6 n6 10 wP6.S1 [] = true := by decide +kernel

theorem p6_within : writesWithin wP6.S1 [] = true := by decide +kernel

theorem n6_regs : wN6.S0.reg .rsp = some (.ptr 0 0) ∧ wN6.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem n6_call : callOk2 [] [(.rax, 51)] [] n6 p7 11 wN6.S0 [(0, 0, 688), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem n6_writes : (recsO 1 |>.all fun q => untouched wN6.S0 0 q.1 q.2) = true := by decide +kernel

theorem p7_edge : edgeOk2 [] p7 n7 11 wP7.S1 [] = true := by decide +kernel

theorem p7_within : writesWithin wP7.S1 [] = true := by decide +kernel

/-- **The form at the frame's 40**, from `n7` to `o2`. -/
theorem n7_edge : edgeOk2 [] n7 o2 10 wN7.S0 limF = true := by decide +kernel

theorem n7_within : writesWithin wN7.S0 limF = true := by decide +kernel

theorem n7_inline :
    (formW 40 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 34]).all (hasWord n7 wN7.S0) = true := by
  decide +kernel

theorem n7_len : wroteLen wN7.S0 11 = true := by decide +kernel

theorem n7_writes : (recsO 1 |>.all fun q => untouched wN7.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `col(o_c, 0)`, inline -/

theorem o2_regs : wO2.S0.reg .rsp = some (.ptr 0 0) ∧ wO2.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem o2_call : callOk2 [] [(.rax, 50)] [] o2 p8 10 wO2.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem o2_writes : (recsO 2 |>.all fun q => untouched wO2.S0 0 q.1 q.2) = true := by decide +kernel

theorem p8_edge : edgeOk2 [] p8 n8 10 wP8.S1 [] = true := by decide +kernel

theorem p8_within : writesWithin wP8.S1 [] = true := by decide +kernel

theorem n8_regs : wN8.S0.reg .rsp = some (.ptr 0 0) ∧ wN8.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem n8_call : callOk2 [] [(.rax, 51)] [] n8 p9 11 wN8.S0 [(0, 0, 688), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem n8_writes : (recsO 2 |>.all fun q => untouched wN8.S0 0 q.1 q.2) = true := by decide +kernel

theorem p9_edge : edgeOk2 [] p9 n9 11 wP9.S1 [] = true := by decide +kernel

theorem p9_within : writesWithin wP9.S1 [] = true := by decide +kernel

/-- **The form at the frame's 144**, from `n9` to `o3`. -/
theorem n9_edge : edgeOk2 [] n9 o3 10 wN9.S0 limF = true := by decide +kernel

theorem n9_within : writesWithin wN9.S0 limF = true := by decide +kernel

theorem n9_inline :
    (formW 144 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 35]).all (hasWord n9 wN9.S0) = true := by
  decide +kernel

theorem n9_len : wroteLen wN9.S0 11 = true := by decide +kernel

theorem n9_writes : (recsO 2 |>.all fun q => untouched wN9.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The first `constant(E::ZERO)`, inline -/

theorem o3_regs : wO3.S0.reg .rsp = some (.ptr 0 0) ∧ wO3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem o3_call : callOk2 [] [(.rax, 53)] [] o3 p10 10 wO3.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem o3_writes : (recsO 3 |>.all fun q => untouched wO3.S0 0 q.1 q.2) = true := by decide +kernel

theorem p10_edge : edgeOk2 [] p10 n10 10 wP10.S1 [] = true := by decide +kernel

theorem p10_within : writesWithin wP10.S1 [] = true := by decide +kernel

/-- **The constant at the frame's 216**, from `n10` to `o4`, which drops region 10. -/
theorem n10_edge : edgeOk2 [] n10 o4 10 wN10.S0 limC = true := by decide +kernel

theorem n10_within : writesWithin wN10.S0 limC = true := by decide +kernel

theorem n10_inline : (formWr 0 216 10 ++ constW 10).all (hasWord n10 wN10.S0) = true := by decide +kernel

theorem n10_len : wroteLen wN10.S0 10 = true := by decide +kernel

theorem n10_writes : (recsO 3 |>.all fun q => untouched wN10.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The second constant, the operands' vector -/

theorem o4_regs : wO4.S0.reg .rsp = some (.ptr 0 0) ∧ wO4.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem o4_call : callOk2 [] [(.rax, 54)] [] o4 p11 10 wO4.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem o4_writes : (recsO 4 |>.all fun q => untouched wO4.S0 0 q.1 q.2) = true := by decide +kernel

theorem p11_edge : edgeOk2 [] p11 n11 10 wP11.S1 [] = true := by decide +kernel

theorem p11_within : writesWithin wP11.S1 [] = true := by decide +kernel

/-- The ranges the leaf from `n11` writes: the frame, the buffer and the second constant's leaf. -/
def limV : List (Nat × Nat × Nat) := [(0, 0, 688), (9, 0, 120), (10, 0, 544)]

/-- **The operands a record at the frame's 560**, from `n11` to `d11`, which drops regions 9 and 10. -/
theorem n11_edge : edgeOk2 [] n11 d11 9 wN11.S0 limV = true := by decide +kernel

theorem n11_within : writesWithin wN11.S0 limV = true := by decide +kernel

/-- The second constant's leaf (region 10), its `Form` the buffer's fifth (at 96), the vector's header. -/
theorem n11_words :
    (formWr 9 96 10 ++ constW 10 ++
      [(⟨0, 560, 8, .lit 5⟩ : Write), ⟨0, 568, 8, .ptr 9 0⟩, ⟨0, 576, 8, .lit 5⟩]).all
      (hasWord n11 wN11.S0) = true := by
  decide +kernel

theorem n11_len : wroteLen wN11.S0 10 = true := by decide +kernel

/-- The four forms copied into the buffer: each one's root and length, its height `0` (a word the cut knows). -/
theorem n11_copies : (List.range 4).all (fun i => copied wN11.S0 9 (24 * i) 0 (opsO.getD i 0) 1 &&
    copied wN11.S0 9 (24 * i + 16) 0 (opsO.getD i 0 + 16) 1 && wrote wN11.S0 9 (24 * i + 8) (.lit 0)) = true := by
  decide +kernel

/-- The four forms' height words on the frame, `0`, as the cut knows them. -/
theorem n11_known : (opsO.all fun o => n11.words.contains ⟨0, o + 8, 8, .lit 0⟩) = true := by decide +kernel

theorem n11_writes : (recsO 0 |>.all fun q => untouched wN11.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `bytecode` -/

/-- `bytecode`'s arguments: RDI the `Flushes` (the frame's 424), RSI `pc`, RDX `cnt_bc`, RCX `opcode` (the entry's
RSI), R8 the operands (the frame's 560). -/
theorem d11_regs : wD11.S0.reg .rsp = some (.ptr 0 0) ∧ wD11.S0.reg .rdi = some (.ptr 0 424) ∧
    wD11.S0.reg .rsi = some (.var 31) ∧ wD11.S0.reg .rdx = some (.var 39) ∧ wD11.S0.reg .rcx = some (.var 4) ∧
    wD11.S0.reg .r8 = some (.ptr 0 560) := by
  decide +kernel

/-- **`bytecode`**, from `d11` to `c6`. -/
theorem d11_call : callOk2 [] [] [] d11 c6 9 wD11.S0 [(0, 0, 688)]
    ([(424, 48), (560, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem d11_writes : (((424, 48) :: [(560, 24)]).all fun q => untouched wD11.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
