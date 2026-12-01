module

public import X86.Pilot.CovEntry
public import X86.Pilot.CovFill2

/-!
# `coverage::sorted_firsts`: from the entry to `c40`, `n` positive

`fillLoop`: the fill loop's turns (`fillTurn`) until the last one reaches `c40`, by the count `n - i`. `toC40`: the
entry (`toC16`, `toC21`) then the loop: the order `0, 1, ..., n - 1` and the new block of `8 n` bytes.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

end

end

end X86.Pilot.Cov
