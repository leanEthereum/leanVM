module

public import X86.Auto.GrindFromCuts
public import X86.Auto.Leaf
public meta import X86.Auto.GrindFromCuts
public meta import X86.Sym

/-!
# `grind_from`: the walks

Every cut's walk runs to its stops (13 walks, each at most one call). The edge decisions are not written yet: the
calls of `memcpy` and `absorb` into the frame and of `absorb`/`keccak_f` on `self` have no rule (`callOkS` takes a
callee writing only its window), and the lane, the window and the mask, kept in callee-saved registers across
calls, are not yet named values of the call cuts (autoproof-design.md 14.19).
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

end

end X86.Auto.GrindFrom
