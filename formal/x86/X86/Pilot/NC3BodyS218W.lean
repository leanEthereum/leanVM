module

public import X86.Pilot.NC3BodyS218Defs
public meta import X86.Pilot.NC3BodyS218Defs
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `New_call_3`'s pack turn: the walks, decided

`pA` (218 to 241): `chi`'s lanes in YMM0 and YMM1, R10 and YMM2 to YMM7 changed, nothing written. `pB` (241 on): five
leaves (the next pack, run, step, row, `map_sums`) and five more where the inner loop's first test fails, which its
flag refutes (`flagC`); the store's 48 bytes, decided once on the first leaf's memory, are every leaf's.
-/

namespace X86.Pilot.NC3BodyS218W

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3BodyS218Defs

@[expose] public section

sym_walk pA := run code jumps [241] 218 SA0

end

end X86.Pilot.NC3BodyS218W
