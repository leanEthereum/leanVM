module

public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovExitWalks
public import X86.Pilot.CovZeroWalks
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovFill2Walks
public meta import X86.Pilot.CovExitWalks
public meta import X86.Pilot.CovZeroWalks

/-!
# `coverage::sorted_firsts`: the cuts and walks of `n = 1`

At 40 `out` joins the heap (`c40o`), the vector's block first (`c40p`); the walk calls `free` on it (`w40.S2`). Back at
171 (`c171o`: the order at ghost 18, `out`) the walk reaches the exit (`w171.S1`) with `Vec { cap: n, ptr: order,
len: n }`.
-/

namespace X86.Pilot.CovOne

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill X86.Pilot.CovExit X86.Pilot.CovZero

@[expose] public section

end

end X86.Pilot.CovOne
