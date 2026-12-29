module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W4
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W4

/-!
# `flushes_arith`'s walks: the two `memory_cols`

From `c6`: each `memory_cols(prod(fp, o, 0), cnt, &v)` builds its address inline (a key's buffer from `malloc(16)`,
region 9, the key `[min(o, fp), max(o, fp)]` the ghosts 55 and 56, and a leaf, region 10), makes it a record at the
frame's 216 (`d13`, `d15`, its height word `0` known) and calls `memory_cols` on the columns `v` at the frame's 512
(`va`) or 536 (`vb`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen minV)

set_option Elab.async false

@[expose] public section

sym_walk wC6 := run code jt cutsA c6.i c6.S

sym_walk wP12 := run code jt cutsA p12.i p12.S

sym_walk wN12 := run code jt cutsA n12.i n12.S

sym_walk wP13 := run code jt cutsA p13.i p13.S

sym_walk wN13 := run code jt cutsA n13.i n13.S

sym_walk wD13 := run code jt cutsA d13.i d13.S

sym_walk wC7 := run code jt cutsA c7.i c7.S

sym_walk wP14 := run code jt cutsA p14.i p14.S

sym_walk wN14 := run code jt cutsA n14.i n14.S

sym_walk wP15 := run code jt cutsA p15.i p15.S

sym_walk wN15 := run code jt cutsA n15.i n15.S

sym_walk wD15 := run code jt cutsA d15.i d15.S

/-- A two-column key's larger column, as `cmp x, y; cmovbe y, x` computes it into `x`. -/
def maxA (x y : Nat) : Sym :=
  .ite (.or (.cmp .ult .W64 (.var x) (.var y)) (.cmp .eq .W64 (.var x) (.var y))) (.var y) (.var x)

/-- The ranges a two-column inline form's last leaf writes: the frame, the key's buffer and the leaf. -/
def limK : List (Nat × Nat × Nat) := [(0, 0, 688), (9, 0, 16), (10, 0, 544)]

/-- The address's and the columns' words `memory_cols` reads: the height word `0` at the frame's 224, the columns at
`o` (ghosts from `j`). -/
def mcW (o j : Nat) : List Write := htA ++ (List.range 3).map fun i => ⟨0, o + 8 * i, 8, .var (j + i)⟩

/-! ## `memory_cols(prod(fp, o_a, 0), cnt_a, &va)` -/

theorem c6_regs : wC6.S0.reg .rsp = some (.ptr 0 0) ∧ wC6.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem c6_call : callOk2 [] [(.rax, 50)] [] c6 p12 9 wC6.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem c6_writes : ([(424, 48)].all fun q => untouched wC6.S0 0 q.1 q.2) = true := by decide +kernel

theorem p12_edge : edgeOk2 [] p12 n12 9 wP12.S1 [] = true := by decide +kernel

theorem p12_within : writesWithin wP12.S1 [] = true := by decide +kernel

theorem n12_regs : wN12.S0.reg .rsp = some (.ptr 0 0) ∧ wN12.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `n12` to `p13`: the key's words the ghosts 55, 56. -/
theorem n12_call : callOk2 [(55, minV 33 32), (56, maxA 33 32)] [(.rax, 51)] [] n12 p13 10 wN12.S0
    [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel

theorem n12_writes : ([(424, 48)].all fun q => untouched wN12.S0 0 q.1 q.2) = true := by decide +kernel

theorem p13_edge : edgeOk2 [] p13 n13 10 wP13.S1 [] = true := by decide +kernel

theorem p13_within : writesWithin wP13.S1 [] = true := by decide +kernel

/-- **The form at the frame's 216**, from `n13` to `d13`, which drops regions 9 and 10. -/
theorem n13_edge : edgeOk2 [] n13 d13 9 wN13.S0 limK = true := by decide +kernel

theorem n13_within : writesWithin wN13.S0 limK = true := by decide +kernel

theorem n13_inline :
    (formW 216 10 ++ (leafW 10 9 2).take 7 ++ keyW 9 [.var 55, .var 56]).all (hasWord n13 wN13.S0) = true := by
  decide +kernel

theorem n13_len : wroteLen wN13.S0 10 = true := by decide +kernel

theorem n13_writes : ([(424, 48)].all fun q => untouched wN13.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI the `Flushes` (the frame's 424), RSI the address (216), RDX `cnt_a`, RCX `va` (512),
R8 `3`. -/
theorem d13_regs : wD13.S0.reg .rsp = some (.ptr 0 0) ∧ wD13.S0.reg .rdi = some (.ptr 0 424) ∧
    wD13.S0.reg .rsi = some (.ptr 0 216) ∧ wD13.S0.reg .rdx = some (.var 36) ∧
    wD13.S0.reg .rcx = some (.ptr 0 512) ∧ wD13.S0.reg .r8 = some (.lit 3) := by
  decide +kernel

/-- **`memory_cols`**, from `d13` to `c7`. -/
theorem d13_call : callOk2 [] [] [] d13 c7 9 wD13.S0 [(0, 0, 688)]
    ([(424, 48), (216, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem d13_cov : (d13.dirty ++ [(0, 0, 688)] ++ [(424, 48), (216, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (Tables.coveredP [] (exOf [] []) d13 c7 9) = true := by
  decide +kernel

theorem d13_words : (mcW 512 40).all (hasWord d13 wD13.S0) = true := by decide +kernel

theorem d13_writes : ([(424, 48), (216, 24)].all fun q => untouched wD13.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `memory_cols(prod(fp, o_b, 0), cnt_b, &vb)` -/

theorem c7_regs : wC7.S0.reg .rsp = some (.ptr 0 0) ∧ wC7.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem c7_call : callOk2 [] [(.rax, 50)] [] c7 p14 9 wC7.S0 [(0, 0, 688)] [] [] = true := by decide +kernel

theorem c7_writes : ([(424, 48)].all fun q => untouched wC7.S0 0 q.1 q.2) = true := by decide +kernel

theorem p14_edge : edgeOk2 [] p14 n14 9 wP14.S1 [] = true := by decide +kernel

theorem p14_within : writesWithin wP14.S1 [] = true := by decide +kernel

theorem n14_regs : wN14.S0.reg .rsp = some (.ptr 0 0) ∧ wN14.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `n14` to `p15`: the key's words the ghosts 55, 56. -/
theorem n14_call : callOk2 [(55, minV 34 32), (56, maxA 34 32)] [(.rax, 51)] [] n14 p15 10 wN14.S0
    [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel

theorem n14_writes : ([(424, 48)].all fun q => untouched wN14.S0 0 q.1 q.2) = true := by decide +kernel

theorem p15_edge : edgeOk2 [] p15 n15 10 wP15.S1 [] = true := by decide +kernel

theorem p15_within : writesWithin wP15.S1 [] = true := by decide +kernel

/-- **The form at the frame's 216**, from `n15` to `d15`, which drops regions 9 and 10. -/
theorem n15_edge : edgeOk2 [] n15 d15 9 wN15.S0 limK = true := by decide +kernel

theorem n15_within : writesWithin wN15.S0 limK = true := by decide +kernel

theorem n15_inline :
    (formW 216 10 ++ (leafW 10 9 2).take 7 ++ keyW 9 [.var 55, .var 56]).all (hasWord n15 wN15.S0) = true := by
  decide +kernel

theorem n15_len : wroteLen wN15.S0 10 = true := by decide +kernel

theorem n15_writes : ([(424, 48)].all fun q => untouched wN15.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDX `cnt_b`, RCX `vb` (536). -/
theorem d15_regs : wD15.S0.reg .rsp = some (.ptr 0 0) ∧ wD15.S0.reg .rdi = some (.ptr 0 424) ∧
    wD15.S0.reg .rsi = some (.ptr 0 216) ∧ wD15.S0.reg .rdx = some (.var 37) ∧
    wD15.S0.reg .rcx = some (.ptr 0 536) ∧ wD15.S0.reg .r8 = some (.lit 3) := by
  decide +kernel

/-- **`memory_cols`**, from `d15` to `c8`. -/
theorem d15_call : callOk2 [] [] [] d15 c8 9 wD15.S0 [(0, 0, 688)]
    ([(424, 48), (216, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem d15_cov : (d15.dirty ++ [(0, 0, 688)] ++ [(424, 48), (216, 24)].map fun w : Nat × Nat =>
    (0, w.1, w.1 + w.2)).all (Tables.coveredP [] (exOf [] []) d15 c8 9) = true := by
  decide +kernel

theorem d15_words : (mcW 536 43).all (hasWord d15 wD15.S0) = true := by decide +kernel

theorem d15_writes : ([(424, 48), (216, 24)].all fun q => untouched wD15.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
