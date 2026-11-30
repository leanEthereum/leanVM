module

public import X86.Cfg.Sim2HeapLib
public import X86.Pilot.CovFillWalks
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the entry's cuts and walks

The entry `c0` (frame region 0, 184 bytes up to the return address's end, no heap) walks to `__rust_alloc(8 n, 8)`
(leaf `w0.S1`) or, at `n = 0`, to the merge at 32 (`w0.S0`). Back from the call, `c16` holds the block as its heap
range (ghost 21, `8 n` bytes); its walk enters the fill loop `c21` (`w16.S1`) or traps on a null block.
-/

namespace X86.Pilot.CovEntry

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill

@[expose] public section

/-- The fill loop's first element, `order + 8 * 0`. -/
def σ16 : List (Nat × Sym) := [(20, .bin .add .W64 (.var 21) (.bin .mul .W64 (.lit 0) (.lit 8)))]

end

end X86.Pilot.CovEntry
