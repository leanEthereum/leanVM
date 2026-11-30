module

public import X86.Pilot.ExecScalarsSetupBKeep

/-!
# `cpu::execute::execute_scalars`: the structures built by 142 through later changes

`built_keep`: `Built` (the `GPow`, the `Mem`, `next` and its zero words) through a change whose bytes are the entry's
data memory outside the three headers, the registry, bytes that were not data memory, or bytes of the owned blocks
`L` past `next`'s, keeping every live registry entry; the blocks' list unchanged.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

end

end X86.Pilot.ExecScalarsSetup
