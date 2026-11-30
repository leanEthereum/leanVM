module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s column stores, each word's write decided

The walks from 150 (committed) and 216 (rows) again, as `NC7Facts1`'s `yK92` and `NC7Facts2`'s `yR14`, their writes
the 64 words of the column (`col64`), one range each.
-/

namespace X86.Pilot.NC7Facts4

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

/-- The column's 64 words, 64 bytes apart, in region 1. -/
def col64 : List (Nat × Nat × Nat) := (List.range 64).map fun i => (1, 64 * i, 64 * i + 8)

end

end X86.Pilot.NC7Facts4
