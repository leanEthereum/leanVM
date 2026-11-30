module

public import X86.Auto.PECuts
public import X86.Auto.Leaf
public meta import X86.Auto.PECuts
public meta import X86.Sym

/-!
# `poly_eval`: the walks of the inferred cuts

From the entry (to the loop's head), from coefficient `j - 1` carved (to `mul`), back from `mul` (the back edge and
the return).
-/

namespace X86.Auto.PE

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_poly_eval_b6010970

@[expose] public section

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S
auto_walk wS := run code jumps (heads code jumps) cS.i cS.toCut2.S
auto_walk wC := run code jumps (heads code jumps) cC.i cC.toCut2.S

end

end X86.Auto.PE
