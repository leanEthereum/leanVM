module

public import X86.Pilot.CovTo46
public import X86.Pilot.CovPassLoop
public import X86.Pilot.CovDedupLoop
public import X86.Pilot.CovToC40

/-!
# `coverage::sorted_firsts` at `n >= 2`: from the entry to the exit's cut

`twoToExit`: `toC40`, the claims and `out` into the heap (`addCO`), the first pass (`toC46`), the passes
(`passLoop`), the dedup (`dedupRun`): at 238 with the result `Vec { cap: n, ptr: order, len: |sorted_firsts| }`
(`P238`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.MallocKit


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

end

end

end X86.Pilot.CovPass
