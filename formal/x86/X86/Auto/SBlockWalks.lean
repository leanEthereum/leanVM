module

public import X86.Auto.SBlockCuts
public import X86.Auto.Leaf
public import X86.Auto.RulesCallW
public meta import X86.Auto.SBlockCuts
public meta import X86.Sym

/-!
# `Sequences::block`: the walks
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Code.F.Block_6b0bc3d6

@[expose] public section

auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w6 := run code jumps sk.stops c6.i c6.toCut2.S
auto_walk w7 := run code jumps sk.stops c7.i c7.toCut2.S
auto_walk w8 := run code jumps sk.stops c8.i c8.toCut2.S
auto_walk w9 := run code jumps sk.stops c9.i c9.toCut2.S
auto_walk w11 := run code jumps sk.stops c11.i c11.toCut2.S
auto_walk w13 := run code jumps sk.stops c13.i c13.toCut2.S
auto_walk w14 := run code jumps sk.stops c14.i c14.toCut2.S
auto_walk w15 := run code jumps sk.stops c15.i c15.toCut2.S
auto_walk w16 := run code jumps sk.stops c16.i (c16.toCut2.S.withBound (.var 3) 2)
auto_walk w17 := run code jumps sk.stops c17.i (c17.toCut2.S.withBound (.var 3) 2)

/-! ## The edges -/

theorem ok1a : nextOkH named c1 c6 w1.S0 = true := by decide +kernel
theorem ok1c : nextOkH named c1 c8 w1.S1 = true := by decide +kernel
theorem ok12 : callOkSW named 200 0 [] [(.rax, 30), (.rdx, 31)] c1 c2 w1.S2 = true := by decide +kernel
theorem ok23 : nextOkH ((22, .lit 0) :: Skel.idσ [18, 30, 31]) c2 c3 w2.S0 = true := by decide +kernel
theorem ok34 : callOkSW (Skel.idσ [18, 22, 30, 31]) 200 0 [] [(.rax, 32)] c3 c4 w3.S0 = true := by decide +kernel
theorem ok45 : carveOk c4 c5 40 8 0 oX = true := by decide +kernel
theorem ok53 : nextOkH (Skel.idσ [18, 30, 31]) c5 c3 w5.S0 = true := by decide +kernel
theorem ok67 : callOkSW (Skel.idσ [18]) 200 0 [] [(.rax, 26), (.rdx, 27)] c6 c7 w6.S0 = true := by decide +kernel
theorem ok89 : nextOkH (Skel.idσ [18]) c8 c9 w8.S0 = true := by decide +kernel
theorem ok1011 : carveOk c10 c11 41 40 1 (.var 24) = true := by decide +kernel
theorem ok1112 : callOkSW (Skel.idσ [18, 24]) 200 0 [] [(.rax, 28), (.rdx, 29)] c11 c12 w11.S0 = true := by
  decide +kernel
theorem ok1314 : nextOkH ((22, .lit 0) :: Skel.idσ [18, 28, 29]) c13 c14 w13.S0 = true := by decide +kernel
theorem ok1415 : callOkSW (Skel.idσ [18, 22, 28, 29]) 200 120 [] [(.rax, 33), (.rdx, 34)] c14 c15 w14.S0 = true := by
  decide +kernel
theorem ok1516 : nextOkH (Skel.idσ [18, 22, 28, 29, 33, 34]) c15 c16 w15.S0 = true := by decide +kernel
theorem ok1617 : carveOk c16 c17 42 8 0 oX = true := by decide +kernel
theorem ok1714 : nextOkH (Skel.idσ [18, 28, 29]) c17 c14 w17.S0 = true := by decide +kernel

end

end X86.Auto.SBlock
