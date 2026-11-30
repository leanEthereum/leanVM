module

public import X86.Pilot.CovEntryWalks
public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovExitWalks
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovEntryWalks
public meta import X86.Pilot.CovFill2Walks
public meta import X86.Pilot.CovExitWalks

/-!
# `coverage::sorted_firsts`: the cuts and walks of `n = 0`

At `n = 0` the entry jumps to 32 with the empty order `Vec { cap: 0, ptr: 8, len: 0 }` in R13, R12, RBP (`c32`, from
`w0z.S0`). Its walk calls `vec![0; 0]` (`w32.S0`); back at 40 (`c40z`, the vector's empty block the heap range at
ghost 22), `out` joins the heap (`c40zo`) and the walk reaches the exit (`w40z`, leaf `S0`) with the order's words.
-/

namespace X86.Pilot.CovZero

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill X86.Pilot.CovEntry X86.Pilot.CovExit

@[expose] public section

/-- `out`'s region at the exit. -/
def σX : List (Nat × Sym) := [(21, .var Reg64.rdi.idx)]

end

end X86.Pilot.CovZero
