module

public import X86.Auto.FindFirstCuts
public import X86.Auto.Leaf
public meta import X86.Auto.FindFirstCuts
public meta import X86.Sym

/-!
# `find_first`: the walks and every edge, decided
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Code.F.Find_first_c2cd4347

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S

theorem okE : nextOkHD named cE c1 wE.S0 = true := by decide +kernel
theorem whole1 : wholeOk c1 = true := by decide +kernel
theorem ok12 : callOkS 2928 2832 [(.rax, 25)] c1 c2 w1.S1 = true := by decide +kernel
theorem ok21 : nextOkHD (Skel.idσ [18, 19, 20, 21, 22, 23]) c2 c1 w2.S0 = true := by decide +kernel

end

end X86.Auto.FindFirst
