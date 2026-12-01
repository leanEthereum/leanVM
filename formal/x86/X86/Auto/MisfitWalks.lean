module

public import X86.Auto.MisfitCuts
public import X86.Auto.Leaf
public meta import X86.Auto.MisfitCuts
public meta import X86.Sym

/-!
# `Advice::misfit`: the walks and every edge decision

The walks from the entry, the `__rust_alloc` call (22), the `String`'s buffer given back to the outer bytes, back from
`memcpy`, the carved `witness[i]` (46), `next[i]` (48, `witness[i]` kept) and `E[n]` (54), the cut after the load of
`E[n]`'s field (55, the entries given back), and back from `fault` from each of its four sources (81).
-/

namespace X86.Auto.Misfit

open X86 X86.Sym X86.Cfg X86.Code.F.Misfit_51015c8e

@[expose] public section

auto_walk wE := run code jumps sk0.stops 0 cE.toCut2.S
auto_walk w1 := run code jumps sk0.stops c1.i c1.toCut2.S
auto_walk w3 := run code jumps sk0.stops c3.i c3.toCut2.S
auto_walk w4 := run code jumps sk0.stops c4.i c4.toCut2.S
auto_walk w6 := run code jumps sk0.stops c6.i c6.toCut2.S
auto_walk w8 := run code jumps sk0.stops c8.i c8.toCut2.S
auto_walk w11 := run code jumps sk0.stops c11.i c11.toCut2.S
auto_walk w13 := run code jumps sk0.stops c13.i c13.toCut2.S
auto_walk w14 := run code jumps sk0.stops c14.i c14.toCut2.S
auto_walk w15 := run code jumps sk0.stops c15.i c15.toCut2.S
auto_walk w16 := run code jumps sk0.stops c16.i c16.toCut2.S
auto_walk w17 := run code jumps sk0.stops c17.i c17.toCut2.S

end

end X86.Auto.Misfit
