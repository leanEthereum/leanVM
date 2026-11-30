module

public import X86.Cfg.SpecWKit
public import X86.Pilot.NC7Walks
public import X86.Pilot.NC7Facts1
public import X86.Pilot.NC7Facts2
public import X86.Pilot.NC7Facts3
public import X86.Pilot.NC7Facts4
public import X86.Pilot.NC7Leaves
public import X86.Pilot.NC7Steps1
public import X86.Pilot.NC7Walks2
public import X86.Pilot.NC7Steps5
public import X86.Pilot.NC7Turns

/-!
# The Keccak permutation's pool task: each walk's writes

Every walk the task's steps run writes the frame (region 0) and at most one other range: a slot, a lane of the state
or `u` block.
-/

@[expose] public section

namespace X86.Pilot.NC7Walks

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_d2ffa4e2

theorem wE_w : allWithin (run code jumps [58, 593] 0 SE) [(0, 48, 41712)] = true := by decide +kernel
end X86.Pilot.NC7Walks

namespace X86.Pilot.NC7Facts1

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Facts1

namespace X86.Pilot.NC7Facts2

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Facts2

namespace X86.Pilot.NC7Facts3

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

theorem yF2_w : allWithin (run code jumps [] 42 SF) [(0, 0, 8)] = true := by decide +kernel
theorem yG_w : allWithin (run code jumps [58, 593] 44 SO) [(0, 0, 41712), (1, 0, 24)] = true := by decide +kernel
end X86.Pilot.NC7Facts3

namespace X86.Pilot.NC7Facts4

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Facts4

namespace X86.Pilot.NC7Leaves

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Leaves

namespace X86.Pilot.NC7Steps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1

end X86.Pilot.NC7Steps1

namespace X86.Pilot.NC7Walks2

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Walks2

namespace X86.Pilot.NC7Steps5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4

end X86.Pilot.NC7Steps5

namespace X86.Pilot.NC7Turns

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

end X86.Pilot.NC7Turns

end
