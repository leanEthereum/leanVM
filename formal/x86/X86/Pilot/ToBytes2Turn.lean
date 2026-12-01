module

public import X86.Pilot.ToBytes2Loop

/-!
# `AggregateClaims::to_bytes`: a turn of either loop

From the head `h` at pair `i`: the key copied into the frame and appended (`spec_extend` from the frame), the message
appended (`spec_extend` from the slice), then the head at `i + 1` or the cut `e` after the last pair.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.ToBytes2
