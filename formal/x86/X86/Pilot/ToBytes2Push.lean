module

public import X86.Pilot.ToBytes2Ret

/-!
# `AggregateClaims::to_bytes`: the pushes

`push96`: `1` written at the vector's end, its length one more, the root appended (`spec_extend` from the scratch),
the return. `p112`: `0` written at the end, its length one more, `out` written, the return.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

end

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.ToBytes2
