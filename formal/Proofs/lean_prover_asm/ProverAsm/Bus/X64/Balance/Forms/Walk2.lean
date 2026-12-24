module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Forms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s forms: side 2's walks

Side 2's walks, from its `malloc`'s return to the sides loop's head (`cD 0`), and their leaves' checks
(`Forms.Edges`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wM2 := run code jumpTargets fcuts (cM 2).i (cM 2).S
sym_walk wB2 := run code jumpTargets fcuts (cB 2).i (cB 2).S
sym_walk wA20 := run code jumpTargets fcuts (cA 2 0).i (cA 2 0).S
sym_walk wZ20 := run code jumpTargets fcuts (cZ 2 0).i (cZ 2 0).S
sym_walk wA21 := run code jumpTargets fcuts (cA 2 1).i (cA 2 1).S
sym_walk wZ21 := run code jumpTargets fcuts (cZ 2 1).i (cZ 2 1).S
sym_walk wA22 := run code jumpTargets fcuts (cA 2 2).i (cA 2 2).S
sym_walk wZ22 := run code jumpTargets fcuts (cZ 2 2).i (cZ 2 2).S
sym_walk wA23 := run code jumpTargets fcuts (cA 2 3).i (cA 2 3).S
sym_walk wZ23 := run code jumpTargets fcuts (cZ 2 3).i (cZ 2 3).S
sym_walk wA24 := run code jumpTargets fcuts (cA 2 4).i (cA 2 4).S
sym_walk wZ24 := run code jumpTargets fcuts (cZ 2 4).i (cZ 2 4).S
sym_walk wA25 := run code jumpTargets fcuts (cA 2 5).i (cA 2 5).S
sym_walk wZ25 := run code jumpTargets fcuts (cZ 2 5).i (cZ 2 5).S

/-- Side 2's null test: the panic, the block. -/
theorem wM2_ok : stopChk wM2.S0 = true ∧
    edgeChk [(80, .var 201)] (cM 2) (cB 2) 8 wM2.S0 [] = true := by
  decide +kernel

theorem wB2_ok : callChk [] [(.rax, 200)] (cB 2) (cA 2 0) 9 wB2.S0 limB [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA20_ok : callChk [] [] (cA 2 0) (cZ 2 0) 9 wA20.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA20.S1 = true := by
  decide +kernel

theorem wZ20_ok : callChk [(210, .ptr 9 0)] [(.rax, 200)] (cZ 2 0) (cA 2 1) 9 wZ20.S0 (limZ 0)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA21_ok : callChk [] [] (cA 2 1) (cZ 2 1) 9 wA21.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA21.S1 = true := by
  decide +kernel

theorem wZ21_ok : callChk [(211, .ptr 9 0)] [(.rax, 200)] (cZ 2 1) (cA 2 2) 9 wZ21.S0 (limZ 1)
    [(.rdi, .lit 192), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA22_ok : callChk [] [] (cA 2 2) (cZ 2 2) 9 wA22.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 168)] = true ∧ stopChk wA22.S1 = true := by
  decide +kernel

theorem wZ22_ok : callChk [(212, .ptr 9 0)] [(.rax, 200)] (cZ 2 2) (cA 2 3) 9 wZ22.S0 (limZ 2)
    [(.rdi, .lit 360), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA23_ok : callChk [] [] (cA 2 3) (cZ 2 3) 9 wA23.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 336)] = true ∧ stopChk wA23.S1 = true := by
  decide +kernel

theorem wZ23_ok : callChk [(213, .ptr 9 0)] [(.rax, 200)] (cZ 2 3) (cA 2 4) 9 wZ23.S0 (limZ 3)
    [(.rdi, .lit 336), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA24_ok : callChk [] [] (cA 2 4) (cZ 2 4) 9 wA24.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 312)] = true ∧ stopChk wA24.S1 = true := by
  decide +kernel

theorem wZ24_ok : callChk [(214, .ptr 9 0)] [(.rax, 200)] (cZ 2 4) (cA 2 5) 9 wZ24.S0 (limZ 4)
    [(.rdi, .lit 3288), (.rsi, .lit 8)] = true := by
  decide +kernel

theorem wA25_ok : callChk [] [] (cA 2 5) (cZ 2 5) 9 wA25.S0 limB
    [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit 3264)] = true ∧ stopChk wA25.S1 = true := by
  decide +kernel

/-- The last table: to the sides loop's head. -/
theorem wZ25_ok : edgeChk [(34, .lit 0), (35, .lit 8), (36, .lit 0), (80, .ptr 8 0)] (cZ 2 5) (cD 0) 7 wZ25.S0
    (limZ 5) = true := by
  decide +kernel

/-- The leaves after `memset`: the coefficients' last element zero, the rest kept; after the last table its form
written and the others kept. -/
theorem wZ20_z : zeroOrKeep wZ20.S0 9 (24 * wd 0) (24 * wd 0 - 24) = true := by
  decide +kernel

theorem wZ21_z : zeroOrKeep wZ21.S0 9 (24 * wd 1) (24 * wd 1 - 24) = true := by
  decide +kernel

theorem wZ22_z : zeroOrKeep wZ22.S0 9 (24 * wd 2) (24 * wd 2 - 24) = true := by
  decide +kernel

theorem wZ23_z : zeroOrKeep wZ23.S0 9 (24 * wd 3) (24 * wd 3 - 24) = true := by
  decide +kernel

theorem wZ24_z : zeroOrKeep wZ24.S0 9 (24 * wd 4) (24 * wd 4 - 24) = true := by
  decide +kernel

theorem wZ25_z : zeroOrKeep wZ25.S0 9 (24 * wd 5) (24 * wd 5 - 24) = true := by
  decide +kernel

theorem wZ25_f : wordsChk wZ25.S0 true (blockW 5) = true ∧
    wordsChk wZ25.S0 false (formW 5 (.ptr 9 0)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Balance.Forms
