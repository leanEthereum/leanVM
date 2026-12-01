module

public import X86.Auto.GrindZCuts
public import X86.Auto.Leaf
public import X86.Auto.RulesCallW
public meta import X86.Auto.GrindZCuts
public meta import X86.Sym

/-!
# `grind`: the walks and every edge, decided
-/

namespace X86.Auto.GrindZ

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_ce796b59

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S

theorem okE1 : callOkSW [] 648 616 [] [(.rax, 18)] cE c1 wE.S0 = true := by decide +kernel

end

end X86.Auto.GrindZ
