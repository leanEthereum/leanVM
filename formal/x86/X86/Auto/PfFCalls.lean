module

public import X86.Auto.PfFCuts
public import X86.Auto.AlignJ
public import X86.Auto.Leaf
public import X86.Auto.RulesHD
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the entry, the back edge and the three calls, decided at the aligned frame

The walks to the calls (`PfFCuts`' skeleton, the frame 232 bytes, the callees' RSP 8 above its base) and the
call edges `At2H.mallocHL` and `At2H.callOJL` take (`AlignJ.lean`): `malloc`, `Hints::push` (writing the carved
block, region 4), `th` (writing the leaf's block, region 1); each with the frame's first 8 bytes dirty.
-/

namespace X86.Auto.PfFC

open X86 X86.Sym X86.Cfg X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

auto_walk vE := run code jumps sk.stops cE.i (alS 4 cE.toCut2.S)
auto_walk vT := run code jumps sk.stops cT.i (alS 4 cT.toCut2.S)
auto_walk vH := run code jumps sk.stops cH.i (alS 4 cH.toCut2.S)
auto_walk vB := run code jumps sk.stops cB.i (alS 4 cB.toCut2.S)
auto_walk vI := run code jumps sk.stops cI.i (alS 4 cI.toCut2.S)

theorem okE : nextOkHD named cE cH vE.S0 = true := by decide +kernel
theorem okBack : nextOkHD (Skel.idσ [21, 22, 23]) cT cH vT.S0 = true := by decide +kernel
theorem okMal : (callOk2H bornC [(.rax, 26)] [] cH cM vH.S0 (limOf vH.S0) [(0, 0, 8)] &&
    frameCallAt cH.toCut vH.S0 232 8) = true := by decide +kernel
theorem okPush : callOkOL [] 232 8 [] [] cB cP vB.S1 [(0, 0, 8), (4, 0, 32)] = true := by decide +kernel
theorem okTh : callOkOL [] 232 8 [] [] cI cT vI.S0 [(0, 0, 8), (1, 0, 16)] = true := by decide +kernel

end

end X86.Auto.PfFC
