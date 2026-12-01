module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: both runs read

`step101`: `src[i]` and `src[j]` read, each below `n` (the source a permutation: the bounds checks refuted); the
comparison starts at byte 0 of half 0 of their claims (122), whose bytes are distinct element regions (`src[i]` and
`src[j]` differ). Ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

/-- Claim `src[x]`'s address. -/
def claS (r : Nat) : Sym := .bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load r 0 8) (.lit 6))

/-- The edge's new byte regions. -/
def σ101 : List (Nat × Sym) := [(47, .bin .add .W64 (claS 1) (.lit 0)), (48, .bin .add .W64 (claS 2) (.lit 0))]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
