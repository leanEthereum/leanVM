module

public import X86.Pilot.TWPEntry
public meta import X86.Code.F.Table_write_pairs_5f5a922d
public meta import X86.Sym

/-!
# `write_pairs`: `malloc`'s return to the join

`w38` passes the null trap (`malloc` returned a block) and stores the capacity `blocks` (`step38`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.TWP
