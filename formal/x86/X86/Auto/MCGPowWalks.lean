module

public import X86.Auto.MCGPowCuts
public import X86.Auto.Pool
public meta import X86.Auto.MCGPowCuts
public meta import X86.Sym

/-!
# `map_collect` for `g_powers`: the walks and the edges, decided

From the entry (to `malloc`, or to `dispatch` for `n = 0`), from the block given back (the null check's trap, to
`dispatch`), back from `dispatch` (the length, the return).
-/

namespace X86.Auto.MCGPow

open X86 X86.Sym X86.Cfg X86.Code.F.Stable_parallel_map_collect_b9b798d7

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk wB := run code jumps sk.stops cB.i cB.toCut2.S
auto_walk wD := run code jumps sk.stops cD.i cD.toCut2.S
auto_walk wZ := run code jumps sk.stops cZ.i cZ.toCut2.S

theorem mallocOk : callOk2H named [(.rax, 19)] [] cE cA (relinE named cE.toCut cA.toCut wE.S1) (limOf wE.S1) [] =
    true := by decide +kernel
theorem mallocFc : frameCall cE.toCut (relinE named cE.toCut cA.toCut wE.S1) 32 = true := by decide +kernel
theorem zOk : nextOkH named cE cZ wE.S0 = true := by decide +kernel
theorem disp0Ok : callOkO [(19, .lit 8)] 32 [] [] cZ cD wZ.S0 [] = true := by decide +kernel
theorem disp1Ok : callOkO [] 32 [] [] cB cD wB.S1 [] = true := by decide +kernel
theorem retOk : retOkW 32 cD wD.S0 (.var 16) [1] = true := by decide +kernel
theorem lim0 : (cZ.dirty ++ limOf wZ.S0).all (fun q => decide (q.2.2 ≤ sizeAt cZ.toCut q.1)) = true := by
  decide +kernel
theorem lim1 : (cB.dirty ++ limOf wB.S1).all (fun q => decide (q.2.2 ≤ sizeAt cB.toCut q.1)) = true := by
  decide +kernel
theorem limD : (limOf wD.S0).all (fun q => decide (q.2.2 ≤ sizeAt cD.toCut q.1)) = true := by decide +kernel

end

end X86.Auto.MCGPow
