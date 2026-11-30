module

public import X86.Auto.FInvCuts
public import X86.Auto.Leaf
public meta import X86.Auto.FInvCuts
public meta import X86.Sym

/-!
# `F128::inv`: the walks of the inferred cuts

From the entry (to `mul`), back from `mul` (to `F64::inv`), back from `F64::inv` (to the return; no loop head stops
it, so both two-turn loops unroll).
-/

namespace X86.Auto.FInv

open X86 X86.Sym X86.Cfg X86.Code.F.Inv_26c87f07

@[expose] public section

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S
auto_walk wN := run code jumps (heads code jumps) cN.i cN.toCut2.S
auto_walk wI := run code jumps [] cI.i (cI.toCut2.S.withAlign 0 4)

end

end X86.Auto.FInv
