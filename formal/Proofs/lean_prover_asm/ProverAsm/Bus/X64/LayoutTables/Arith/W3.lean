module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W2
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W2

/-!
# `flushes_arith`'s walks: `col(fp, 0)` inline and `state_derived`

From `c4`: `malloc(8)` for the key's buffer (`c4` to `p1`), its null test (`p1` to `n1`), the key `[fp]` and
`malloc(544)` (`n1` to `p2`), the null test (`p2` to `n2`), the leaf and the form at the frame's 216 (`n2` to `d5`),
`state_derived` (`d5` to `c5`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen)

set_option Elab.async false

@[expose] public section

sym_walk wC4 := run code jt cutsA c4.i c4.S

sym_walk wP1 := run code jt cutsA p1.i p1.S

sym_walk wN1 := run code jt cutsA n1.i n1.S

sym_walk wP2 := run code jt cutsA p2.i p2.S

sym_walk wN2 := run code jt cutsA n2.i n2.S

sym_walk wD5 := run code jt cutsA d5.i d5.S

theorem c4_regs : wC4.S0.reg .rsp = some (.ptr 0 0) ∧ wC4.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `c4` to `p1`. -/
theorem c4_call : callOk2 [] [(.rax, 50)] [] c4 p1 9 wC4.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem c4_writes : ([(424, 48), (144, 24)].all fun q => untouched wC4.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `p1` to `n1`: region 9. -/
theorem p1_edge : edgeOk2 [] p1 n1 9 wP1.S1 [] = true := by decide +kernel

theorem p1_within : writesWithin wP1.S1 [] = true := by decide +kernel

theorem n1_regs : wN1.S0.reg .rsp = some (.ptr 0 0) ∧ wN1.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `n1` to `p2`: the key `[fp]` in region 9. -/
theorem n1_call : callOk2 [] [(.rax, 51)] [] n1 p2 10 wN1.S0 [(0, 0, 688), (9, 0, 8)] [] [] = true := by
  decide +kernel

theorem n1_writes : ([(424, 48), (144, 24)].all fun q => untouched wN1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `p2` to `n2`: region 10. -/
theorem p2_edge : edgeOk2 [] p2 n2 10 wP2.S1 [] = true := by decide +kernel

theorem p2_within : writesWithin wP2.S1 [] = true := by decide +kernel

/-- **`col(fp, 0)` a record**, from `n2` to `d5`: the leaf writes it at the frame's 216, the edge drops regions 9
and 10. -/
theorem n2_edge : edgeOk2 [] n2 d5 9 wN2.S0 [(0, 0, 688), (10, 0, 544)] = true := by decide +kernel

theorem n2_within : writesWithin wN2.S0 [(0, 0, 688), (10, 0, 544)] = true := by decide +kernel

theorem n2_inline : (formW 216 10 ++ (leafW 10 9 1).take 7 ++ keyW 9 [.var 32]).all (hasWord n2 wN2.S0) = true := by
  decide +kernel

theorem n2_len : wroteLen wN2.S0 10 = true := by decide +kernel

theorem n2_writes : ([(424, 48), (144, 24)].all fun q => untouched wN2.S0 0 q.1 q.2) = true := by decide +kernel

/-- `state_derived`'s arguments: RDI the `Flushes` (the frame's 424), RSI `pc`, RDX `fp`, RCX and R8 the two forms
at the frame's 144 and 216. -/
theorem d5_regs : wD5.S0.reg .rsp = some (.ptr 0 0) ∧ wD5.S0.reg .rdi = some (.ptr 0 424) ∧
    wD5.S0.reg .rsi = some (.var 31) ∧ wD5.S0.reg .rdx = some (.var 32) ∧ wD5.S0.reg .rcx = some (.ptr 0 144) ∧
    wD5.S0.reg .r8 = some (.ptr 0 216) := by
  decide +kernel

theorem d5_writes : ([(424, 48), (144, 24), (216, 24)].all fun q => untouched wD5.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **`state_derived`**, from `d5` to `c5`. -/
theorem d5_call : callOk2 [] [] [] d5 c5 9 wD5.S0 [(0, 0, 688)] [(0, 424, 472), (0, 144, 168), (0, 216, 240)] [] =
    true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
