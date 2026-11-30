module

public import X86.Pilot.CovFillWalks
public import X86.Cfg.Sim2HeapLib
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the exit's cut and walk

Every path reaches the exit at 238 with the result's capacity in R13, its pointer in R12 and its length in RAX. The
cut `c238 hp ho` holds `out` (the entry's RDI, 24 bytes) as region 1, an element region of heap range `ho` of the heap
`hp` (its predecessor's, `out` among them). Its walk writes the three words and returns (`okX`).
-/

namespace X86.Pilot.CovExit

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill

@[expose] public section

end

end X86.Pilot.CovExit
