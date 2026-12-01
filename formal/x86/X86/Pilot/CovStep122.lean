module

public import X86.Pilot.CovCmpKit
public import X86.Pilot.CovCmpWalks

/-!
# `coverage::sorted_firsts`: a byte of the comparison

`step122`: the two claims' byte `p = 32 h + t` (R8 + R15, RCX + R15). Equal: the next byte (122), the next half
(122), or after all 64 the left run's head (90: `le_eq`). Differing: the left's below the right's takes the left run's
head (90), else the right's (136) (`le_diff`). The bounds checks refuted; ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

/-- The comparison's byte. -/
abbrev posOf (g : Nat → BitVec 64) : Nat := 32 * ((g 53).toNat - 1) + (g 52).toNat

/-- The next half's byte regions. -/
def σ122b : List (Nat × Sym) := [(47, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)),
  (48, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0))]

/-- The next byte's regions. -/
def σ122c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))),
  (48, .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1)))]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

end

end

end X86.Pilot.CovPass
