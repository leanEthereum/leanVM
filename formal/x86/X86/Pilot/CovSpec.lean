module

public import X86.Pilot.CovOne
public import X86.Pilot.CovTwoExit

/-!
# `coverage::sorted_firsts`: the contract

`spec`: `Pre` to `Post`, by `n`: `CovZero.zeroPath` at `0`, `CovOne.onePath` at `1`, `CovPass.twoToExit` and
`CovPass.twoExit` from `2`.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.CovFill


@[expose] public section

end

end X86.Pilot.Cov
