module

public import X86.Pilot.TWPTail

/-!
# `write_pairs`: the contract

The entry and `malloc` (`entry`, `step38`), the closure and `dispatch` (`step45`), the setup (`step61`), the XOR loop
(`Sym.loop` over the slots left, `turn`, its last turn freeing the slots), the reduction and the return (`tail`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.Code.F.Table_write_pairs_5f5a922d

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.TWP
