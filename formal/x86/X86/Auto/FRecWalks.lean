module

public import X86.Auto.FRecCuts
public import X86.Auto.Leaf
public import X86.Auto.LinkCall
public import X86.Auto.RulesHD
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the walks and every edge, decided

The walks from the head, the stop before the leaf's load, the carve, the three calls' returns. Each walk from a cut
at the loop carries the counter's bound (`withBound`, `Skel.bounds`). The calls go by `At2H.callOJ`: `th`
(writes the leaf's block), `path_fold` (writes the root's slot and the leaf's block, pushes onto the hints), `th`
over the roots (writes the output).
-/

namespace X86.Auto.FRecC

open X86 X86.Sym X86.Cfg X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

def bd (S : SState) : SState := S.withBound (.var 18) 24

auto_walk vE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk vH := run code jumps sk.stops cH.i (bd cH.toCut2.S)
auto_walk vS := run code jumps sk.stops cS.i (bd cS.toCut2.S)
auto_walk vC := run code jumps sk.stops cC.i (bd cC.toCut2.S)
auto_walk vL := run code jumps sk.stops cL.i (bd cL.toCut2.S)
auto_walk vP := run code jumps sk.stops cP.i (bd cP.toCut2.S)
auto_walk vK := run code jumps sk.stops cK.i cK.toCut2.S

def elemX : Sym := leafX

theorem okE : nextOkHD [] cE cH vE.S0 = true := by decide +kernel
theorem okS : nextOkHD [] cH cS vH.S0 = true := by decide +kernel
theorem okC : carveOk cS cC 19 8 0 elemX = true := by decide +kernel
theorem okTh : callOkO [(20, .load 2 0 8)] 560 [] [] cC cL vC.S0 [(0, 0, 8), (0, 112, 128)] = true := by
  decide +kernel
theorem okPath : callOkO [] 560 [] [(0, 96, 30), (0, 104, 31)] cL cP vL.S0 [(0, 0, 8), (0, 96, 128)] = true := by
  decide +kernel
theorem okKey : callOkO [] 560 [] [] cP cK vP.S1 [(0, 0, 8), (1, 0, 16)] = true := by decide +kernel
theorem okBack : nextOkHD [] cP cH vP.S0 = true := by decide +kernel

end

end X86.Auto.FRecC
