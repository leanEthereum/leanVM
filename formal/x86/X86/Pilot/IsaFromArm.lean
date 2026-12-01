module

public import X86.Pilot.IsaFromArmKit

/-!
# `Program::from`: an arm

From the instruction loop's head at `pc` (`AtH`): the dispatch through `.LJTI86_0` on the tag `t` (the table's words
from the loaded image, `jt_img`), arm `t`'s walk `wA t` to the `g_pow` loop's head at exponent 0 (`AtG`): the
exponents, the words, the next instruction and the row in the frame (`Steps.arm`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code X86.Code.F.From_3aa22174

@[expose] public section

section
variable [XHostV]

variable [AllocModel]

end

end

end X86.Pilot.IsaFrom
