module

public import X86.Cfg.SimBoundaryWalks
public import X86.Cfg.Sim3Grow
public meta import X86.Code.F.Layout_boundary_blocks_9b0efd2c
public meta import X86.Sym
public meta import X86.Cfg.Sim3Grow
public meta import X86.Cfg.SimBoundaryWalks

/-!
# `boundary_blocks`' calls under phase 3: walks and decisions

The walks to `malloc(96)` (from the merge) and `grow_amortized` (back from it), again here so that the bridges' shape
checks decide on their states.
-/

namespace X86.Cfg.Boundary3

open X86 X86.Sym X86.Cfg X86.Cfg.Boundary X86.Code.F.Layout_boundary_blocks_9b0efd2c

@[expose] public section

sym_walk vC4 := run code jumps [28] 28 c4.S
sym_walk vM1 := run code jumps [28] 31 cM1.S

theorem okM : callOk2 [] [(.rax, 25)] [] c4 cM1 4 vC4.S0 fr [] [] [] = true := by decide +kernel
theorem okG : callOk2 [] [(.rax, 31)] [(0, 24, 27), (0, 24 + 8, 26)] cM1 cGA 4 vM1.S1 (fr ++ [(4, 0, 96)])
    [(0, 24, 24 + 16), (4, 0, 3 * 32)] [4] [(4, 4, 3 * 32)] = true := by decide +kernel
theorem infM :
    gs.all (fun j => sv (infer [] (exOf [(.rax, 25)] []) c4.toCut cM1.toCut vC4.S0) j == .var j) = true := by
  decide +kernel
theorem infG : gs.all (fun j => sv (infer [] (exOf [(.rax, 31)] [(0, 24, 27), (0, 24 + 8, 26)]) cM1.toCut cGA.toCut
    vM1.S1) j == .var j) = true := by decide +kernel
theorem shG : growShape cM1 cGA vM1.S1 128 0 24 4 3 32 4 26 (ncOf 32 3 3 13 * 32) = true := by decide +kernel
theorem argG : growArgs vM1.S1 3 3 13 8 32 = true := by decide +kernel
theorem eqG : bornEq (infer [] (exOf [(.rax, 31)] [(0, 24, 27), (0, 24 + 8, 26)]) cM1.toCut cGA.toCut vM1.S1)
    (exOf [(.rax, 31)] [(0, 24, 27), (0, 24 + 8, 26)]) cM1 cGA 4 = true := by decide +kernel
theorem eqM : bornEq (infer [] (exOf [(.rax, 25)] []) c4.toCut cM1.toCut vC4.S0) (exOf [(.rax, 25)] []) c4 cM1 4 =
    true := by decide +kernel
theorem shM : allocShape c4 cM1 vC4.S0 128 4 25 96 = true ∧ vC4.S0.reg .rdi = some (.lit 96) := by decide +kernel
theorem fitM : fits c4.toCut fr = true ∧ fits cM1.toCut (fr ++ [(4, 0, 96)]) = true := by decide +kernel

end

end X86.Cfg.Boundary3
