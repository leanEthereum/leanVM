module

public import ProverAsm.Bus.X64.LayoutTables.Arith.CutsT
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.CutsT
public import ProverAsm.Bus.X64.LayoutTables.Arith.W5
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W5
public import ProverAsm.Bus.X64.LayoutTables.Term.Leaf

/-!
# `flushes_arith`'s walks: the tail

From `t0`: the address `prod(fp, o_c, 0)` inline (`p16` to `d17`), the edge that brings in the result (`d17` to
`m17`), `memory` (`m17`), the `Flushes` copied to the result and `drop_glue::<[Form]>` of the values (`c9`), the return
(`c10`). The values' records at the frame's 40, 64 and 88 stay untouched until `drop_glue`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen minV maxV)
open ProverAsm.Bus.X64.LayoutTables.Term (ExOk)

set_option Elab.async false

@[expose] public section

/-- The records the tail keeps until `memory`: the `Flushes` and the three values. -/
def recsT : List (Nat × Nat) := [(424, 48), (40, 24), (64, 24), (88, 24)]

sym_walk wT0 := run code jt cutsT t0.i t0.S
sym_walk wP16 := run code jt cutsT p16.i p16.S
sym_walk wN16 := run code jt cutsT n16.i n16.S
sym_walk wP17 := run code jt cutsT p17.i p17.S
sym_walk wN17 := run code jt cutsT n17.i n17.S
sym_walk wD17 := run code jt cutsT d17.i d17.S
sym_walk wM17 := run code jt cutsT m17.i m17.S
sym_walk wC9 := run code jt cutsT c9.i c9.S
sym_walk wC10 := run code jt cutsT c10.i c10.S

/-! ## The address `prod(fp, o_c, 0)` -/

theorem t0_regs : wT0.S0.reg .rsp = some (.ptr 0 0) ∧ wT0.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem t0_call : callOk2 [] [(.rax, 50)] [] t0 p16 9 wT0.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem t0_writes : (recsT.all fun q => untouched wT0.S0 0 q.1 q.2) = true := by decide +kernel

theorem p16_edge : edgeOk2 [] p16 n16 9 wP16.S1 [] = true := by decide +kernel

theorem p16_within : writesWithin wP16.S1 [] = true := by decide +kernel

theorem n16_regs : wN16.S0.reg .rsp = some (.ptr 0 0) ∧ wN16.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `n16` to `p17`: the key's words the ghosts 55, 56. -/
theorem n16_call : callOk2 [(55, minV 35 32), (56, maxV 35 32)] [(.rax, 51)] [] n16 p17 10 wN16.S0
    [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel

theorem n16_writes : (recsT.all fun q => untouched wN16.S0 0 q.1 q.2) = true := by decide +kernel

theorem p17_edge : edgeOk2 [] p17 n17 10 wP17.S1 [] = true := by decide +kernel

theorem p17_within : writesWithin wP17.S1 [] = true := by decide +kernel

/-- **The form at the frame's 216**, from `n17` to `d17`, which drops regions 9 and 10. -/
theorem n17_edge : edgeOk2 [] n17 d17 9 wN17.S0 limK = true := by decide +kernel

theorem n17_within : writesWithin wN17.S0 limK = true := by decide +kernel

theorem n17_inline :
    (formW 216 10 ++ (leafW 10 9 2).take 7 ++ keyW 9 [.var 55, .var 56]).all (hasWord n17 wN17.S0) = true := by
  decide +kernel

theorem n17_len : wroteLen wN17.S0 10 = true := by decide +kernel

theorem n17_writes : (recsT.all fun q => untouched wN17.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The result, `memory`, the copy, `drop_glue` and the return -/

/-- **The edge that brings in the result**, region 1 of `m17`, from `d17`, which keeps the frame alone. -/
theorem d17_edge : edgeOk2 [] d17 m17 1 wD17.S0 [] = true := by decide +kernel

theorem d17_within : writesWithin wD17.S0 [] = true := by decide +kernel

theorem d17_writes : ((recsT ++ [(216, 24)]).all fun q => untouched wD17.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory`'s arguments: RDI the `Flushes` (the frame's 424), RSI the address (216), RCX the values (40), RDX
`cnt_c`. -/
theorem m17_regs : wM17.S0.reg .rsp = some (.ptr 0 0) ∧ wM17.S0.reg .rdi = some (.ptr 0 424) ∧
    wM17.S0.reg .rsi = some (.ptr 0 216) ∧ wM17.S0.reg .rdx = some (.var 38) ∧
    wM17.S0.reg .rcx = some (.ptr 0 40) := by
  decide +kernel

/-- **`memory`**, from `m17` to `c9`: the `Flushes`' words after it the ghosts 70 to 75. -/
theorem m17_call : callOk2 [] [] resM6 m17 c9 2 wM17.S0 [(0, 0, 688)]
    ([(424, 48), (216, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem m17_cov : (m17.dirty ++ [(0, 0, 688)] ++ [(424, 48), (216, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (Tables.coveredP [] (exOf [] resM6) m17 c9 2) = true := by
  decide +kernel

theorem m17_words : htA.all (hasWord m17 wM17.S0) = true := by decide +kernel

theorem m17_writes : ((recsT ++ [(216, 24)]).all fun q => untouched wM17.S0 0 q.1 q.2) = true := by decide +kernel

/-- `drop_glue::<[Form]>`'s arguments: RDI the values (the frame's 40), RSI `3`. -/
theorem c9_regs : wC9.S0.reg .rsp = some (.ptr 0 0) ∧ wC9.S0.reg .rdi = some (.ptr 0 40) ∧
    wC9.S0.reg .rsi = some (.lit 3) := by
  decide +kernel

/-- **The copy and `drop_glue::<[Form]>`**, from `c9` to `c10`: the leaf writes the result alone. -/
theorem c9_call : callOk2 [] [] [] c9 c10 2 wC9.S0 [(0, 0, 688), (1, 0, 48)] [] [] = true := by decide +kernel

theorem c9_cov :
    (c9.dirty ++ [(0, 0, 688), (1, 0, 48)] ++ []).all (Tables.coveredP [] (exOf [] []) c9 c10 2) = true := by
  decide +kernel

theorem c9_writes : (recsT.all fun q => untouched wC9.S0 0 q.1 q.2) = true := by decide +kernel

/-- **The return**, from `c10`. -/
theorem c10_exit : exitOk 688 c10.toCut wC10.S0 (.var 16) [] = true := by decide +kernel

theorem c10_within : writesWithin wC10.S0 [] = true := by decide +kernel

/-- The return writes nothing. -/
theorem c10_mem : wC10.S0.mem = [] := by decide +kernel

theorem c10_ex : ExOk 688 [1] c10 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
