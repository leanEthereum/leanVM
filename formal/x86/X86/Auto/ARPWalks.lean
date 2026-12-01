module

public import X86.Auto.ARPCuts
public import X86.Auto.Leaf
public import X86.Auto.LinkCall
public import X86.Auto.RulesHD
public meta import X86.Auto.ARPCuts
public meta import X86.Sym

/-!
# `add_round_poly`: the walks and every edge, decided
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Code.F.Add_round_poly_7884dce4

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S

def elemX : Sym := .bin .add .W64 (.var 4) (.var 20)

theorem okE : nextOkHD named cE c1 wE.S0 = true := by decide +kernel
theorem okC : carveOk c1 c2 21 16 0 elemX = true := by decide +kernel
theorem okCall : callOkO [] 48 [] [] c2 c3 w2.S2 [(0, 0, 8)] = true := by decide +kernel
theorem ok21 : nextOkHD (Skel.idσ [18]) c2 c1 w2.S0 = true := by decide +kernel
theorem ok31 : nextOkHD (Skel.idσ [18]) c3 c1 w3.S0 = true := by decide +kernel

end

end X86.Auto.ARP
