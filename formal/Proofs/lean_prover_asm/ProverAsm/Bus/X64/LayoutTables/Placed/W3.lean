module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.Placed.W2
public meta import ProverAsm.Bus.X64.LayoutTables.Placed.W2
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move

/-!
# `placed`'s walks: a term

A term with a column: the key's buffer and `malloc(544)` (`cTM1`, `cTN1`), the leaf (`cTM2`, `cTN2`), the product
`prod(f, column, 0)` built inline at the frame's 96 and `add_scaled(&sum, &product)` (`cTN2`), each in the two
versions `s` (the sum not yet a record, at term 0, or a record at the frame's 72); `free` of the product's key
(`cTS`) and of its leaf (`cTF1`); the next term or the second `add` (`cTF2`); back to the loop's head (`cF`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk knownCp)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe freeOk)

set_option Elab.async false

@[expose] public section

/-- The larger of `x` and `y`, as the term's `cmov`s compute it. -/
def maxS2 (x y : Sym) : Sym := .ite (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) y x

/-- The ghosts of the key: `[min(column, f), max(column, f)]`. -/
def σKey : List (Nat × Sym) := [(55, minS (.var 57) (.var 23)), (56, maxS2 (.var 57) (.var 23))]

/-- `add_scaled`'s results: the sum's three words at the frame's 72, the ghosts 60 to 62. -/
def accM : List (Nat × Nat × Nat) := [(0, 72, 60), (0, 80, 61), (0, 88, 62)]

/-- The product's words the leaf before `add_scaled` writes or the cut knows. -/
def prodW1 : List Write := formW 96 9 ++ (leafW 9 8 2).take 7 ++ keyW 8 [.var 55, .var 56]

/-- The sum's root and length, `Form::default()`'s, at term 0. -/
def acc0W : List Write := [⟨0, 72, 8, .var 60⟩, ⟨0, 88, 8, .var 62⟩]

sym_walk wTM1f := run code jt cuts (cTM1 false).i (cTM1 false).S
sym_walk wTM1t := run code jt cuts (cTM1 true).i (cTM1 true).S

theorem tm1_edge : edgeOk2 [] (cTM1 false) (cTN1 false) 8 wTM1f.S1 [] = true ∧
    edgeOk2 [] (cTM1 true) (cTN1 true) 8 wTM1t.S1 [] = true := by
  decide +kernel
theorem tm1_within : writesWithin wTM1f.S1 [] = true ∧ writesWithin wTM1t.S1 [] = true := by decide +kernel

sym_walk wTN1f := run code jt cuts (cTN1 false).i (cTN1 false).S
sym_walk wTN1t := run code jt cuts (cTN1 true).i (cTN1 true).S

theorem tn1_regs : wTN1f.S0.reg .rsp = some (.ptr 0 0) ∧ wTN1f.S0.reg .rdi = some (.lit 544) ∧
    wTN1t.S0.reg .rsp = some (.ptr 0 0) ∧ wTN1t.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem tn1_call : callOk2 σKey [(.rax, 51)] [] (cTN1 false) (cTM2 false) 9 wTN1f.S0 [(0, 0, 384), (8, 0, 16)] [] []
      = true ∧
    callOk2 σKey [(.rax, 51)] [] (cTN1 true) (cTM2 true) 9 wTN1t.S0 [(0, 0, 384), (8, 0, 16)] [] [] = true := by
  decide +kernel
theorem tn1_un : untouched wTN1f.S0 0 280 24 = true ∧ untouched wTN1t.S0 0 280 24 = true ∧
    untouched wTN1t.S0 0 72 24 = true := by
  decide +kernel

sym_walk wTM2f := run code jt cuts (cTM2 false).i (cTM2 false).S
sym_walk wTM2t := run code jt cuts (cTM2 true).i (cTM2 true).S

theorem tm2_edge : edgeOk2 [] (cTM2 false) (cTN2 false) 9 wTM2f.S1 [] = true ∧
    edgeOk2 [] (cTM2 true) (cTN2 true) 9 wTM2t.S1 [] = true := by
  decide +kernel
theorem tm2_within : writesWithin wTM2f.S1 [] = true ∧ writesWithin wTM2t.S1 [] = true := by decide +kernel

sym_walk wTN2f := run code jt cuts (cTN2 false).i (cTN2 false).S
sym_walk wTN2t := run code jt cuts (cTN2 true).i (cTN2 true).S

theorem tn2_regs : wTN2f.S0.reg .rsp = some (.ptr 0 0) ∧ wTN2f.S0.reg .rdi = some (.ptr 0 72) ∧
    wTN2f.S0.reg .rsi = some (.ptr 0 96) ∧ wTN2t.S0.reg .rsp = some (.ptr 0 0) ∧
    wTN2t.S0.reg .rdi = some (.ptr 0 72) ∧ wTN2t.S0.reg .rsi = some (.ptr 0 96) := by
  decide +kernel
theorem tn2_call : callOk2 [] [] accM (cTN2 false) cTS 10 wTN2f.S0 [(0, 0, 384), (9, 0, 544)] [(0, 72, 96)] [] = true ∧
    callOk2 [] [] accM (cTN2 true) cTS 10 wTN2t.S0 [(0, 0, 384), (9, 0, 544)] [(0, 72, 96)] [] = true := by
  decide +kernel
theorem tn2_inline : prodW1.all (hasWord (cTN2 false) wTN2f.S0) = true ∧
    prodW1.all (hasWord (cTN2 true) wTN2t.S0) = true := by
  decide +kernel
theorem tn2_len : wroteLen wTN2f.S0 9 = true ∧ wroteLen wTN2t.S0 9 = true := by decide +kernel
theorem tn2_acc0 : acc0W.all (hasWord (cTN2 false) wTN2f.S0) = true := by decide +kernel
theorem tn2_mv : movedRe (cTN2 true) wTN2t.S0 72 72 = true := by decide +kernel
theorem tn2_un : untouched wTN2f.S0 0 280 24 = true ∧ untouched wTN2t.S0 0 280 24 = true := by decide +kernel

/-! ## The product freed -/

sym_walk wTS := run code jt cuts cTS.i cTS.S

theorem ts_regs : wTS.S1.reg .rsp = some (.ptr 0 0) ∧ wTS.S1.reg .rdi = some (.ptr 8 0) := by decide +kernel
theorem ts_call : callOk2 [] [] [] cTS cTF1 9 wTS.S1 [(0, 0, 384)] [(8, 0, 16)] [] = true := by decide +kernel
theorem ts_free : freeOk [] cTS cTF1 9 wTS.S1 [(0, 0, 384)] 8 = true := by decide +kernel
theorem ts_un : untouched wTS.S1 0 280 24 = true ∧ untouched wTS.S1 0 72 24 = true := by decide +kernel

sym_walk wTF1 := run code jt cuts cTF1.i cTF1.S

theorem tf1_regs : wTF1.S0.reg .rsp = some (.ptr 0 0) ∧ wTF1.S0.reg .rdi = some (.ptr 8 0) := by decide +kernel
theorem tf1_call : callOk2 [] [] [] cTF1 cTF2 8 wTF1.S0 [(0, 0, 384)] [(8, 0, 544)] [] = true := by decide +kernel
theorem tf1_free : freeOk [] cTF1 cTF2 8 wTF1.S0 [(0, 0, 384)] 8 = true := by decide +kernel
theorem tf1_un : untouched wTF1.S0 0 280 24 = true ∧ untouched wTF1.S0 0 72 24 = true := by decide +kernel

sym_walk wTF2 := run code jt cuts cTF2.i cTF2.S

theorem tf2_cadd : edgeOk2 [] cTF2 cAdd 8 wTF2.S0 [(0, 0, 384)] = true := by decide +kernel
theorem tf2_un : untouched wTF2.S0 0 280 24 = true ∧ untouched wTF2.S0 0 72 24 = true := by decide +kernel
theorem tf2_loop : edgeOk2 [(24, .bin .add .W64 (.var 24) (.lit 1))] cTF2 cT1 8 wTF2.S0 [(0, 0, 384)] = true := by
  decide +kernel

/-! ## The second `add` -/

sym_walk wAdd := run code jt cuts cAdd.i cAdd.S

theorem add_regs : wAdd.S0.reg .rsp = some (.ptr 0 0) ∧ wAdd.S0.reg .rdi = some (.ptr 0 40) ∧
    wAdd.S0.reg .rsi = some (.ptr 0 280) ∧ wAdd.S0.reg .rdx = some (.ptr 0 136) := by
  decide +kernel
theorem add_call : callOk2 [] [] [] cAdd cF 8 wAdd.S0 [(0, 0, 384)]
    ([(40, 24), (280, 24), (136, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel
theorem add_kn : knownCp cAdd wAdd.S0 72 136 = true := by decide +kernel
theorem add_un : untouched wAdd.S0 0 280 24 = true := by decide +kernel

/-! ## Back to the loop's head -/

sym_walk wF := run code jt cuts cF.i cF.S

theorem f_edge : edgeOk2 [(22, .bin .add .W64 cV (.lit 1))] cF cL 8 wF.S0 [] = true := by decide +kernel
theorem f_un : untouched wF.S0 0 40 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Placed
