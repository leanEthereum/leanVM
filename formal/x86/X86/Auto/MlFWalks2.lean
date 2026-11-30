module

public import X86.Auto.MlFWalks
public import X86.Auto.Leaf
public meta import X86.Auto.MlFWalks
public meta import X86.Sym

/-!
# `multilinear::fold`: the walks the steps take (their states exported)
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_fold_85cb3a14

@[expose] public section

auto_walk wT := run code jumps sk.stops cT.i cT.toCut2.S
auto_walk wA := run code jumps sk.stops cA.i cA.toCut2.S
auto_walk wJ := run code jumps sk2.stops c48.i c48.toCut2.S
auto_walk wP := run code jumps sk2.stops c65.i c65.toCut2.S
auto_walk wQ := run code jumps sk2.stops c72.i c72.toCut2.S
auto_walk wH := run code jumps sk2.stops cH.i cH.toCut2.S
auto_walk wO := run code jumps sk2.stops cO.i cO.toCut2.S

end

end X86.Auto.MlF
