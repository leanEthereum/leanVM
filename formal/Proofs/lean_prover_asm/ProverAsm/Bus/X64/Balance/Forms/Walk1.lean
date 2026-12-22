module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Forms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s forms: side 1's walks

Side 1's walks, from its `malloc`'s return to side 2's `malloc`, and their leaves' checks (`Forms.Edges`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wM1 := run code jumpTargets fcuts (cM 1).i (cM 1).S
sym_walk wB1 := run code jumpTargets fcuts (cB 1).i (cB 1).S
sym_walk wA10 := run code jumpTargets fcuts (cA 1 0).i (cA 1 0).S
sym_walk wZ10 := run code jumpTargets fcuts (cZ 1 0).i (cZ 1 0).S
sym_walk wA11 := run code jumpTargets fcuts (cA 1 1).i (cA 1 1).S
sym_walk wZ11 := run code jumpTargets fcuts (cZ 1 1).i (cZ 1 1).S
sym_walk wA12 := run code jumpTargets fcuts (cA 1 2).i (cA 1 2).S
sym_walk wZ12 := run code jumpTargets fcuts (cZ 1 2).i (cZ 1 2).S
sym_walk wA13 := run code jumpTargets fcuts (cA 1 3).i (cA 1 3).S
sym_walk wZ13 := run code jumpTargets fcuts (cZ 1 3).i (cZ 1 3).S
sym_walk wA14 := run code jumpTargets fcuts (cA 1 4).i (cA 1 4).S
sym_walk wZ14 := run code jumpTargets fcuts (cZ 1 4).i (cZ 1 4).S
sym_walk wA15 := run code jumpTargets fcuts (cA 1 5).i (cA 1 5).S
sym_walk wZ15 := run code jumpTargets fcuts (cZ 1 5).i (cZ 1 5).S

/-- Side 1's null test: the panic, the block. -/
theorem wM1_ok : stopChk wM1.S0 = true ∧
    edgeChk [(79, .var 201)] (cM 1) (cB 1) 8 wM1.S1 [] = true := by
  decide +kernel

theorem wB1_ok : callChk [] [(.rax, 200)] (cB 1) (cA 1 0) 9 wB1.S0 limB [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA10_ok : callChk [] [] (cA 1 0) (cZ 1 0) 9 wA10.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA10.S1 = true := by
  decide +kernel

theorem wZ10_ok : callChk [(210, .ptr 9 0)] [(.rax, 200)] (cZ 1 0) (cA 1 1) 9 wZ10.S0 (limZ 0)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA11_ok : callChk [] [] (cA 1 1) (cZ 1 1) 9 wA11.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA11.S1 = true := by
  decide +kernel

theorem wZ11_ok : callChk [(211, .ptr 9 0)] [(.rax, 200)] (cZ 1 1) (cA 1 2) 9 wZ11.S0 (limZ 1)
    [(.rdi, .lit 192), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA12_ok : callChk [] [] (cA 1 2) (cZ 1 2) 9 wA12.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 168)] = true ∧ stopChk wA12.S1 = true := by
  decide +kernel

theorem wZ12_ok : callChk [(212, .ptr 9 0)] [(.rax, 200)] (cZ 1 2) (cA 1 3) 9 wZ12.S0 (limZ 2)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA13_ok : callChk [] [] (cA 1 3) (cZ 1 3) 9 wA13.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA13.S1 = true := by
  decide +kernel

theorem wZ13_ok : callChk [(213, .ptr 9 0)] [(.rax, 200)] (cZ 1 3) (cA 1 4) 9 wZ13.S0 (limZ 3)
    [(.rdi, .lit 336), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA14_ok : callChk [] [] (cA 1 4) (cZ 1 4) 9 wA14.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 312)] = true ∧ stopChk wA14.S1 = true := by
  decide +kernel

theorem wZ14_ok : callChk [(214, .ptr 9 0)] [(.rax, 200)] (cZ 1 4) (cA 1 5) 9 wZ14.S0 (limZ 4)
    [(.rdi, .lit 3288), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA15_ok : callChk [] [] (cA 1 5) (cZ 1 5) 9 wA15.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 3264)] = true ∧ stopChk wA15.S1 = true := by
  decide +kernel

theorem wZ15_ok : callChk [(79, .ptr 8 0)] [(.rax, 201)] (cZ 1 5) (cM 2) 8 wZ15.S0 (limZ 5)
    [(.rdi, .lit 432)] = true := by
  decide +kernel

/-- The leaves after `memset`: the coefficients' last element zero, the rest kept; after the last table its form
written and the others kept. -/
theorem wZ10_z : zeroOrKeep wZ10.S0 9 (24 * wd 0) (24 * wd 0 - 24) = true := by
  decide +kernel

theorem wZ11_z : zeroOrKeep wZ11.S0 9 (24 * wd 1) (24 * wd 1 - 24) = true := by
  decide +kernel

theorem wZ12_z : zeroOrKeep wZ12.S0 9 (24 * wd 2) (24 * wd 2 - 24) = true := by
  decide +kernel

theorem wZ13_z : zeroOrKeep wZ13.S0 9 (24 * wd 3) (24 * wd 3 - 24) = true := by
  decide +kernel

theorem wZ14_z : zeroOrKeep wZ14.S0 9 (24 * wd 4) (24 * wd 4 - 24) = true := by
  decide +kernel

theorem wZ15_z : zeroOrKeep wZ15.S0 9 (24 * wd 5) (24 * wd 5 - 24) = true := by
  decide +kernel

theorem wZ15_f : wordsChk wZ15.S0 true (blockW 5) = true ∧
    wordsChk wZ15.S0 false (formW 5 (.ptr 9 0)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Balance.Forms
