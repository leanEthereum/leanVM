module

public import X86.Auto.PRoundCuts
public import X86.Auto.Leaf
public import X86.Auto.RulesCallW
public meta import X86.Auto.PRoundCuts
public meta import X86.Sym

/-!
# `position_round`: the walks and every edge, decided
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_position_round_e793e44d

@[expose] public section

auto_walk wH := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w7 := run code jumps sk.stops c7.i c7.toCut2.S
auto_walk w8 := run code jumps sk.stops c8.i c8.toCut2.S


/-- The born values of the first call: `t1` and `line(2)[1]` as loaded. -/
def bornσ : List (Nat × Sym) :=
  [(40, .load 2 32 8), (41, .bin .xor .W64 (.load 2 96 8) (.load 2 32 8)), (42, .load 2 40 8),
    (43, .bin .xor .W64 (.load 2 104 8) (.load 2 40 8))]

theorem okH2 : nextOkH named c1 c2 wH.S1 = true := by decide +kernel
theorem ok23 : carveOk c2 c3 23 128 0 eX = true := by decide +kernel
theorem ok34 : callOkSW bornσ 368 96 [(0, 200, 248)] [] c3 c4 w3.S0 = true := by decide +kernel
theorem ok45 : carveOk c4 c5 24 128 0 eX = true := by decide +kernel
theorem ok56 :
    callOkSW (Skel.idσ [18, 19, 20, 21, 22, 40, 41, 42, 43]) 368 96 [(0, 200, 248)] [] c5 c6 w5.S0 = true := by
  decide +kernel
theorem ok67 : carveOk c6 c7 25 128 0 eX = true := by decide +kernel
theorem ok78 : callOkSW (Skel.idσ [18, 19, 20, 21, 22, 41, 43]) 368 96 [(0, 248, 312)] [] c7 c8 w7.S0 = true := by
  decide +kernel
theorem ok82 : nextOkH (Skel.idσ [18, 19, 20, 21]) c8 c2 w8.S0 = true := by decide +kernel

end

end X86.Auto.PRound
