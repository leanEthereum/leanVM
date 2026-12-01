module

public import X86.Auto.ApMCuts
public import X86.Auto.Leaf
public import X86.Auto.RulesCallW
public meta import X86.Auto.ApMCuts
public meta import X86.Sym

/-!
# `apply_map`: the walks and every edge, decided
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Code.F.Ring_switch_apply_map_4f483979

@[expose] public section

auto_walk wE := run code jumps sk.stops cE.i (alS 4 cE.toCut2.S)
auto_walk w1 := run code jumps sk.stops c1.i (alS 4 c1.toCut2.S)
auto_walk w2 := run code jumps sk.stops c2.i (alS 4 c2.toCut2.S)
auto_walk w3 := run code jumps sk.stops c3.i (alS 4 c3.toCut2.S)
auto_walk w4 := run code jumps sk.stops c4.i (alS 4 c4.toCut2.S)
auto_walk w5 := run code jumps sk.stops c5.i (alS 4 c5.toCut2.S)
auto_walk w6 := run code jumps sk.stops c6.i (alS 4 c6.toCut2.S)
auto_walk w7 := run code jumps sk.stops c7.i (alS 4 c7.toCut2.S)
auto_walk w8 := run code jumps sk.stops c8.i (alS 4 c8.toCut2.S)
auto_walk w9 := run code jumps sk.stops c9.i (alS 4 c9.toCut2.S)
auto_walk w10 := run code jumps sk.stops c10.i (alS 4 c10.toCut2.S)

def k0 : List (Nat × Sym) := Skel.idσ [18, 19, 20]
def k0' : List (Nat × Sym) := Skel.idσ [18, 19, 20, 32]
def k1 : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 24, 25]
def k2 : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 24, 25, 40, 41, 32]

theorem okE : nextOkH named cE c1 wE.S0 = true := by decide +kernel
theorem ok12 : nextOkH k0 c1 c2 w1.S1 = true := by decide +kernel
theorem ok23 : callOkSW k1 280 0 [] [(.rax, 40), (.rdx, 41)] c2 c3 w2.S0 = true := by decide +kernel
theorem ok34 : nextOkH k2 c3 c4 w3.S0 = true := by decide +kernel
theorem ok45 : callOkSW k2 280 16 [(0, 32, 48)] [] c4 c5 w4.S0 = true := by decide +kernel
theorem ok45' : callOkSW k2 280 16 [(0, 32, 48)] [] c4 c5 w4.S1 = true := by decide +kernel
theorem ok52 : nextOkH k0 c5 c2 w5.S1 = true := by decide +kernel
theorem ok56 : nextOkH k2 c5 c6 w5.S0 = true := by decide +kernel
theorem ok67 : nextOkH k0 c6 c7 w6.S1 = true := by decide +kernel
def k1f : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 24, 25, 32]
theorem ok78 : callOkSW k1f 280 0 [] [(.rax, 40), (.rdx, 41)] c7 c8 w7.S0 = true := by decide +kernel
def k5 : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 24, 25, 40, 41, 32]
def k9 : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 24, 25, 30, 40, 41, 32]
theorem ok9a : callOkSW k9 280 16 [(0, 32, 48)] [] c9 c10 w9.S0 = true := by decide +kernel
theorem ok9b : callOkSW k9 280 16 [(0, 32, 48)] [] c9 c10 w9.S1 = true := by decide +kernel
def k7 : List (Nat × Sym) := Skel.idσ [18, 19, 20, 21, 22, 23, 40, 41, 32]
theorem ok89 : nextOkH k5 c8 c9 w8.S0 = true := by decide +kernel
theorem ok109 : nextOkH k7 c10 c9 w10.S0 = true := by decide +kernel
theorem ok107 : nextOkH k0' c10 c7 w10.S3 = true := by decide +kernel

end

end X86.Auto.ApM
