module

public import X86.Pilot.NC7Steps10
public import X86.Pilot.NC7Steps12

/-!
# `New_call_7`: the committed inputs' loops

The row turns (`kturns`, over `64 - i`), a block (`kblock`), the blocks (`kblocks`, over `8 - w`) and the lanes
(`klanes`, over `25 - l`): from the lane head 111 to the inputs' end 238.
-/

namespace X86.Pilot.NC7Steps13

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps9
  X86.Pilot.NC7Steps10 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12

@[expose] public section

variable [XHostV] [AllocModel]

end

end X86.Pilot.NC7Steps13
