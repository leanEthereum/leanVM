module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Forms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s forms: side 0's walks

From the start (`wS`, `malloc` of side 0's forms' block) through side 0's six tables: each cut's walk and its
leaves' checks (`Forms.Edges`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wS := run code jumpTargets fcuts cS.i cS.S
sym_walk wM0 := run code jumpTargets fcuts (cM 0).i (cM 0).S
sym_walk wB0 := run code jumpTargets fcuts (cB 0).i (cB 0).S
sym_walk wA00 := run code jumpTargets fcuts (cA 0 0).i (cA 0 0).S
sym_walk wZ00 := run code jumpTargets fcuts (cZ 0 0).i (cZ 0 0).S
sym_walk wA01 := run code jumpTargets fcuts (cA 0 1).i (cA 0 1).S
sym_walk wZ01 := run code jumpTargets fcuts (cZ 0 1).i (cZ 0 1).S
sym_walk wA02 := run code jumpTargets fcuts (cA 0 2).i (cA 0 2).S
sym_walk wZ02 := run code jumpTargets fcuts (cZ 0 2).i (cZ 0 2).S
sym_walk wA03 := run code jumpTargets fcuts (cA 0 3).i (cA 0 3).S
sym_walk wZ03 := run code jumpTargets fcuts (cZ 0 3).i (cZ 0 3).S
sym_walk wA04 := run code jumpTargets fcuts (cA 0 4).i (cA 0 4).S
sym_walk wZ04 := run code jumpTargets fcuts (cZ 0 4).i (cZ 0 4).S
sym_walk wA05 := run code jumpTargets fcuts (cA 0 5).i (cA 0 5).S
sym_walk wZ05 := run code jumpTargets fcuts (cZ 0 5).i (cZ 0 5).S

/-- The start's `malloc(432)`. -/
theorem wS_ok : callChk [] [(.rax, 201)] cS (cM 0) 7 wS.S0 [(0, 0, 2416)] [(.rdi, .lit 432)] = true := by
  decide +kernel

/-- Side 0's null test: the panic, the block (without the spans' words, `cB0n`). -/
theorem wM0_ok : stopChk wM0.S0 = true ∧
    edgeChk [(78, .var 201)] (cM 0) cB0n 7 wM0.S1 [] = true := by
  decide +kernel

theorem wB0_ok : callChk [] [(.rax, 200)] (cB 0) (cA 0 0) 9 wB0.S0 limB [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA00_ok : callChk [] [] (cA 0 0) (cZ 0 0) 9 wA00.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA00.S1 = true := by
  decide +kernel

theorem wZ00_ok : callChk [(210, .ptr 9 0)] [(.rax, 200)] (cZ 0 0) (cA 0 1) 9 wZ00.S0 (limZ 0)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA01_ok : callChk [] [] (cA 0 1) (cZ 0 1) 9 wA01.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA01.S1 = true := by
  decide +kernel

theorem wZ01_ok : callChk [(211, .ptr 9 0)] [(.rax, 200)] (cZ 0 1) (cA 0 2) 9 wZ01.S0 (limZ 1)
    [(.rdi, .lit 192), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA02_ok : callChk [] [] (cA 0 2) (cZ 0 2) 9 wA02.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 168)] = true ∧ stopChk wA02.S1 = true := by
  decide +kernel

theorem wZ02_ok : callChk [(212, .ptr 9 0)] [(.rax, 200)] (cZ 0 2) (cA 0 3) 9 wZ02.S0 (limZ 2)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA03_ok : callChk [] [] (cA 0 3) (cZ 0 3) 9 wA03.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA03.S1 = true := by
  decide +kernel

theorem wZ03_ok : callChk [(213, .ptr 9 0)] [(.rax, 200)] (cZ 0 3) (cA 0 4) 9 wZ03.S0 (limZ 3)
    [(.rdi, .lit 336), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA04_ok : callChk [] [] (cA 0 4) (cZ 0 4) 9 wA04.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 312)] = true ∧ stopChk wA04.S1 = true := by
  decide +kernel

theorem wZ04_ok : callChk [(214, .ptr 9 0)] [(.rax, 200)] (cZ 0 4) (cA 0 5) 9 wZ04.S0 (limZ 4)
    [(.rdi, .lit 3288), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA05_ok : callChk [] [] (cA 0 5) (cZ 0 5) 9 wA05.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 3264)] = true ∧ stopChk wA05.S1 = true := by
  decide +kernel

theorem wZ05_ok : callChk [(78, .ptr 8 0)] [(.rax, 201)] (cZ 0 5) (cM 1) 8 wZ05.S0 (limZ 5)
    [(.rdi, .lit 432)] = true := by
  decide +kernel

/-- The leaves after `memset`: the coefficients' last element zero, the rest kept; after the last table its form
written and the others kept. -/
theorem wZ00_z : zeroOrKeep wZ00.S0 9 (24 * wd 0) (24 * wd 0 - 24) = true := by
  decide +kernel

theorem wZ01_z : zeroOrKeep wZ01.S0 9 (24 * wd 1) (24 * wd 1 - 24) = true := by
  decide +kernel

theorem wZ02_z : zeroOrKeep wZ02.S0 9 (24 * wd 2) (24 * wd 2 - 24) = true := by
  decide +kernel

theorem wZ03_z : zeroOrKeep wZ03.S0 9 (24 * wd 3) (24 * wd 3 - 24) = true := by
  decide +kernel

theorem wZ04_z : zeroOrKeep wZ04.S0 9 (24 * wd 4) (24 * wd 4 - 24) = true := by
  decide +kernel

theorem wZ05_z : zeroOrKeep wZ05.S0 9 (24 * wd 5) (24 * wd 5 - 24) = true := by
  decide +kernel

theorem wZ05_f : wordsChk wZ05.S0 true (blockW 5) = true ∧
    wordsChk wZ05.S0 false (formW 5 (.ptr 9 0)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Balance.Forms
