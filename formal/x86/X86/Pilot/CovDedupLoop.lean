module

public import X86.Pilot.CovDStep228

/-!
# `coverage::sorted_firsts`: the dedup's loops

Phase one (`phase1`, by `n - r`, its comparison `cmp1` by the bytes left), phase two (`phase2`, by `n - c`,
`cmp2`): from `free`'s return to the exit's cut (`dedupRun`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

end

end

end X86.Pilot.CovPass
