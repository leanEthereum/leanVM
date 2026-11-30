module

public import X86.Auto.LMACuts
public import X86.Auto.Leaf
public import X86.Auto.CarveOff
public meta import X86.Auto.LMACuts
public meta import X86.Sym

/-!
# `Layer_mul_add_db2c0601`: the walks and every edge, decided
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601

@[expose] public section

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S
auto_walk wA := run code jumps (heads code jumps) cA.i cA.toCut2.S
auto_walk wB := run code jumps (heads code jumps) cB.i cB.toCut2.S
auto_walk wC := run code jumps (heads code jumps) cC.i cC.toCut2.S

/-- The inner head's values born at the outer head's carve: `a[i]`'s words, the row's length, `t = 0`. -/
def σI : List (Nat × Sym) := [(26, .load 1 0 8), (27, .load 1 8 8), (28, x16 minX), (29, .lit 0)] ++ keepσ 28
/-- The outer head's from the entry: `i = 0`, `acc.len() - i = acc.len()`. -/
def σO : List (Nat × Sym) := named ++ [(24, .lit 0), (34, .var 4)]

theorem entryOk : nextOk σO cE cO wE.S0 = true := by decide +kernel
theorem aiOk : carveOk cO cA 25 16 0 aiX = true := by decide +kernel
theorem innerOk : nextOk σI cA cI wA.S0 = true := by decide +kernel
theorem btOk : carveOk cI cB 30 16 1 btX = true := by decide +kernel
theorem mulOk : callOkS 96 0 [(.rax, 31), (.rdx, 32)] cB cK wB.S0 = true := by decide +kernel
theorem ctOk : carveOkO cK cC 33 16 2 ctX = true := by decide +kernel
theorem backIOk : nextOk (keepσ 28) cC cI wC.S0 = true := by decide +kernel
theorem backOOk : nextOk (keepσ 17) cC cO wC.S1 = true := by decide +kernel
theorem retOk2 : retOk 96 cC wC.S2 (.var 16) = true := by decide +kernel

end

end X86.Auto.LMA
