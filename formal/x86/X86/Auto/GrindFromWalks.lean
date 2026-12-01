module

public import X86.Auto.GrindFromCuts
public import X86.Auto.Leaf
public import X86.Auto.RulesCallW
public meta import X86.Auto.GrindFromCuts
public meta import X86.Sym

/-!
# `grind_from`: the walks and every edge, decided

Calls by `callOkSW` (`RulesCallW.lean`): the callee's window `K` below its RSP and the ranges it writes above it
(`memcpy`, `absorb` into the frame) or in `self` (`absorb`, `keccak_f`); the call edges keep the named values the
source locates (`Skel.callσ`), the find on window 0 names the window and the lane (`born`).
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_9406dc17

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk.stops c1.i c1.toCut2.S
auto_walk w2 := run code jumps sk.stops c2.i c2.toCut2.S
auto_walk w3 := run code jumps sk.stops c3.i c3.toCut2.S
auto_walk w4 := run code jumps sk.stops c4.i c4.toCut2.S
auto_walk w5 := run code jumps sk.stops c5.i c5.toCut2.S
auto_walk w6 := run code jumps sk.stops c6.i c6.toCut2.S
auto_walk w7 := run code jumps sk.stops c7.i c7.toCut2.S
auto_walk w8 := run code jumps sk.stops c8.i c8.toCut2.S
auto_walk w9 := run code jumps sk.stops c9.i c9.toCut2.S
auto_walk w10 := run code jumps sk.stops c10.i c10.toCut2.S
auto_walk w11 := run code jumps sk.stops c11.i c11.toCut2.S
auto_walk w12 := run code jumps sk.stops c12.i c12.toCut2.S
auto_walk w13 := run code jumps sk.stops c13.i c13.toCut2.S

/-! ## Calls -/

theorem okE1 : callOkSW named 3488 40 [(0, 3032, 3232)] [] cE c1 wE.S2 = true := by decide +kernel
theorem ok12 : callOkSW [] 3488 336 [(0, 3032, 3240)] [] c1 c2 w1.S0 = true := by decide +kernel
theorem ok23 : callOkSW [] 3488 40 [(0, 3240, 3440)] [] c2 c3 w2.S0 = true := by decide +kernel
theorem ok45 : callOkSW (Skel.idσ [22, 21]) 3488 2832 [] [(.rax, 23), (.rdx, 24)] c4 c5 w4.S0 = true := by
  decide +kernel
theorem ok36 : callOkSW [(20, winT), (21, laneT)] 3488 2928 [] [(.rax, 25), (.rdx, 26)] c3 c6
    w3.S1 = true := by decide +kernel
theorem ok67 : callOkSW (Skel.idσ [21, 25, 26, 20]) 3488 2832 [] [(.rax, 27), (.rdx, 28)] c6 c7 w6.S1 = true := by
  decide +kernel
theorem ok89 : callOkSW (Skel.idσ [21, 20, 29]) 3488 2928 [] [(.rax, 30), (.rdx, 31)] c8 c9 w8.S0 = true := by
  decide +kernel
theorem ok910 : callOkSW (Skel.idσ [21, 20, 29, 30, 31]) 3488 2832 [] [(.rax, 32), (.rdx, 33)] c9 c10 w9.S1 =
    true := by decide +kernel
theorem ok1112 : callOkSW (Skel.idσ [21, 34]) 3488 336 [(1, 24, 232)] [] c11 c12 w11.S0 = true := by decide +kernel
theorem ok1213 : callOkSW (Skel.idσ [21, 34]) 3488 288 [(1, 24, 224)] [] c12 c13 w12.S0 = true := by decide +kernel

/-! ## Cuts -/

theorem ok34 : nextOkH [(22, .lit 0), (21, laneT)] c3 c4 w3.S2 = true := by decide +kernel
theorem ok54 : nextOkH (Skel.idσ [21]) c5 c4 w5.S0 = true := by decide +kernel
theorem ok511 : nextOkH [(34, .var 24)] c5 c11 w5.S1 = true := by decide +kernel
theorem ok68 : nextOkH ((29, .var 20) :: Skel.idσ [20, 21]) c6 c8 w6.S0 = true := by decide +kernel
theorem ok78 : nextOkH ((29, .var 20) :: Skel.idσ [20, 21]) c7 c8 w7.S0 = true := by decide +kernel
theorem ok711 : nextOkH [(34, .var 28)] c7 c11 w7.S1 = true := by decide +kernel
theorem ok98 : nextOkH (Skel.idσ [20, 21]) c9 c8 w9.S0 = true := by decide +kernel
theorem ok1011 : nextOkH [(34, .var 33)] c10 c11 w10.S0 = true := by decide +kernel
theorem ok108 : nextOkH (Skel.idσ [20, 21]) c10 c8 w10.S1 = true := by decide +kernel

end

end X86.Auto.GrindFrom
