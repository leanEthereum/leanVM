module

public import X86.Auto.PfxCuts
public import X86.Auto.Leaf
public meta import X86.Auto.PfxCuts
public meta import X86.Sym

/-!
# `path_fold`: the walks and the edge decisions
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

auto_walk wE := run code jumps sk.stops cE.i (alS 4 cE.toCut2.S)
auto_walk wS := run code jumps sk.stops cS.i (alS 4 cS.toCut2.S)
auto_walk wC := run code jumps sk.stops cC.i (alS 4 cC.toCut2.S)

end

end X86.Auto.Pfx
