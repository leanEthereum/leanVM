module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Placed.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `placed`'s walks: the entry, the loop's head and the first `add`

The walks from the entry, the loop's head `cL` (the exit at `c = 8`, a skipped write, the body), the body's head
`cB` to `malloc(16)`, the key's buffer and `malloc(544)` (`cM1`, `cN1`), the leaf (`cM2`, `cN2`), the product
`prod(f, out(k), 0)` built inline (`cN2` to `cP1`), and `add(form, product)` (`cP1`), with their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-- `place[c]`, as the body's head loads it. -/
def placeS : Sym := .loadx 1 0 (cMul 8) 8

/-- The smaller and the larger of `x` and `y`, as the code's `cmov`s compute them. -/
def minS (x y : Sym) : Sym := .ite (.cmp .ult .W64 x y) x y
def maxS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y

/-- `k + 43`, `out(k)`'s column. -/
abbrev outS : Sym := .bin .add .W64 (.var 2) (.lit 43)

/-! ## The entry -/

sym_walk wE := run code jt cuts entry.i entry.S

theorem e_edge : edgeOk2 [(22, .lit 0)] entry cL 8 wE.S0 [(0, 0, 384)] = true := by decide +kernel
theorem e_cov : ((entry.dirty ++ [(0, 0, 384)]).all (coveredP [(22, .lit 0)] [] entry cL 8)) = true := by
  decide +kernel
theorem e_copy : copied wE.S0 0 40 2 0 3 = true := by decide +kernel

/-! ## The loop's head -/

sym_walk wL := run code jt cuts cL.i cL.S

theorem l_exit : exitOk 384 cL.toCut wL.S0 (.var 16) [(3, 0, 24)] = true := by decide +kernel
theorem l_copy : copied wL.S0 3 0 0 40 3 = true := by decide +kernel
theorem l_skip : edgeOk2 [(22, .bin .add .W64 cV (.lit 1))] cL cL 8 wL.S1 [] = true := by decide +kernel
theorem l_body : edgeOk2 [] cL cB 8 wL.S1 [] = true := by decide +kernel
theorem l_un : untouched wL.S1 0 40 24 = true := by decide +kernel

/-! ## The body's head and `malloc(16)` -/

sym_walk wB := run code jt cuts cB.i cB.S

theorem b_regs : wB.S0.reg .rsp = some (.ptr 0 0) ∧ wB.S0.reg .rdi = some (.lit 16) := by decide +kernel
theorem b_call : callOk2 [(23, placeS)] [(.rax, 50)] [] cB cM1 8 wB.S0 [(0, 0, 384)] [] [] = true := by
  decide +kernel
theorem b_moved : movedOk wB.S0 40 72 = true := by decide +kernel

sym_walk wM1 := run code jt cuts cM1.i cM1.S

theorem m1_edge : edgeOk2 [] cM1 cN1 8 wM1.S1 [] = true := by decide +kernel
theorem m1_within : writesWithin wM1.S1 [] = true := by decide +kernel

/-! ## The key and `malloc(544)` -/

sym_walk wN1 := run code jt cuts cN1.i cN1.S

theorem n1_regs : wN1.S0.reg .rsp = some (.ptr 0 0) ∧ wN1.S0.reg .rdi = some (.lit 544) := by decide +kernel
theorem n1_call : callOk2 [(55, minS outS (.var 23)), (56, maxS outS (.var 23))] [(.rax, 51)] [] cN1 cM2 9
    wN1.S0 [(0, 0, 384), (8, 0, 16)] [] [] = true := by
  decide +kernel
theorem n1_un : untouched wN1.S0 0 72 24 = true := by decide +kernel

sym_walk wM2 := run code jt cuts cM2.i cM2.S

theorem m2_edge : edgeOk2 [] cM2 cN2 9 wM2.S1 [] = true := by decide +kernel
theorem m2_within : writesWithin wM2.S1 [] = true := by decide +kernel

/-! ## The product inline -/

sym_walk wN2 := run code jt cuts cN2.i cN2.S

theorem n2_edge : edgeOk2 [] cN2 cP1 8 wN2.S0 [(0, 0, 384), (9, 0, 544)] = true := by decide +kernel
theorem n2_inline : (formW 136 9 ++ (leafW 9 8 2).take 7 ++ keyW 8 [.var 55, .var 56]).all (hasWord cN2 wN2.S0) =
    true := by
  decide +kernel
theorem n2_len : wroteLen wN2.S0 9 = true := by decide +kernel
theorem n2_un : untouched wN2.S0 0 72 24 = true := by decide +kernel

/-! ## `add(form, product)` -/

sym_walk wP1 := run code jt cuts cP1.i cP1.S

theorem p1_regs : wP1.S0.reg .rsp = some (.ptr 0 0) ∧ wP1.S0.reg .rdi = some (.ptr 0 40) ∧
    wP1.S0.reg .rsi = some (.ptr 0 72) ∧ wP1.S0.reg .rdx = some (.ptr 0 136) := by
  decide +kernel
theorem p1_call : callOk2 [] [] [] cP1 cA1 8 wP1.S0 [(0, 0, 384)]
    ([(40, 24), (72, 24), (136, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel
theorem p1_un : untouched wP1.S0 0 72 24 = true ∧ untouched wP1.S0 0 136 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Placed
