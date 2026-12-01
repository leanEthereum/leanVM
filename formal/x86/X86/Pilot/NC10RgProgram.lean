module

public import X86.Pilot.NC10Program
public import X86.Pilot.NC10RgSnap
public import X86.Pilot.NC10RgFromElem
public import X86.Pilot.DispatchAlloc

/-!
# `FillCtx::fill`'s pool task keeping the registry, in the program

`newCall10`'s contract with the registry's effect: every entry at a byte of the entry's data memory kept
(`DispatchAlloc.RegKept`, what `TaskOutA` asks), and `Alloc.RegInv` kept. A task head carries `Rg0` (the entry's
entries kept, and every entry one of the entry's); inside a task every entry is the entry's or `staged`'s.
-/

namespace X86.Pilot.NC10Rg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Pilot.NC10Model X86.Pilot.NC10TaskKit
  X86.Pilot.NC10RowModel X86.Pilot.NC10RowSteps

@[expose] public section

section
variable [AllocModel]

variable [XHostV]

end

end

end X86.Pilot.NC10Rg

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
