module

public import X86.Auto.ETabCuts
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.ETabCuts
public meta import X86.Sym

/-!
# `multilinear::eq_table`: the walks of the inferred cuts and their decided edges
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_eq_table_522dbc3e

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk wA := run code jumps sk.stops cA.i cA.toCut2.S
auto_walk wB := run code jumps sk.stops cB.i cB.toCut2.S
auto_walk wC := run code jumps sk.stops cC.i cC.toCut2.S
auto_walk wS := run code jumps sk.stops cS.i cS.toCut2.S
auto_walk wF := run code jumps sk.stops cF.i cF.toCut2.S

/-- The calls: `eq_table_serial` (`low`'s header at frame offset 8), the recursive call (`high`'s at 32),
`map_collect` (the caller's header), both frees. -/
theorem serOk : callOkO [] 96 [] [] cE cA wE.S1 [(0, 8, 32)] = true := by decide +kernel
theorem recOk : callOkO [] 96 [] [] cA cB wA.S0 [(0, 32, 56)] = true := by decide +kernel
theorem mcOk : callOkO [] 96 [] [] cB cC wB.S0 [(1, 0, 24)] = true := by decide +kernel
theorem frHOk : callOkO [] 96 [] [] cC cS wC.S1 [] = true := by decide +kernel
theorem frLOk : callOkO [] 96 [] [] cS cF wS.S1 [] = true := by decide +kernel
theorem retOk : retOkW 96 cF wF.S0 (.var 16) [1] = true := by decide +kernel

/-- `high`'s and `low`'s blocks as heap ranges, for their frees: pointer and bytes from their headers. -/
def eH : Sym × Sym := (.load 0 40 8, .bin .mul .W64 (.load 0 32 8) (.lit 16))
def eL : Sym × Sym := (.load 0 16 8, .lit 16384)

theorem frH2 : freeOk2H [] [] [] { cC with heap := cC.heap ++ [eH], hregs := [] } cS wC.S1 (limOf wC.S1) [] = true := by
  decide +kernel
theorem frL2 : freeOk2H [] [] [] { cS with heap := cS.heap ++ [eL], hregs := [] } cF wS.S1 (limOf wS.S1) [] = true := by
  decide +kernel
theorem fcH : frameCall cC.toCut wC.S1 96 = true := by decide +kernel
theorem fcL : frameCall cS.toCut wS.S1 96 = true := by decide +kernel

end

end X86.Auto.ETab
