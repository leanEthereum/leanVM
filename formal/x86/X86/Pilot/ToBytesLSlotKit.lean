module

public import X86.Pilot.ToBytesLFreeKit

/-!
# `write_phase`'s levels: writes into `nodes`

`lslot`: through a change at the frame's scratch bytes `[32, 64)` and at bytes of `nodes` (`col`'s and `cmp`'s
walks), `Mid`, `nodes`' ownership and `distinct` survive, and every byte of `nodes` the change misses is kept.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel]

end

end

end X86.Pilot.ToBytes
