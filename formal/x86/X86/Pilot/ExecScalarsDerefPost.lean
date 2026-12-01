module

public import X86.Pilot.ExecScalarsDerefDefs
public import X86.Pilot.ExecScalarsDerefWalks
public import X86.Pilot.ExecScalarsXorOk

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm after the mode's write

`d9`: `wD9` from 851, the three cells at frame offset 64, table 3, then `bump_access_counts` by `BumpSpec`, to `XOR`'s
cut after the bumps (`XD`) on the state with the `GPow` the mode's. `derefOk`: the arm from `DerefPreOk`,
`DerefModeOk` and `d9`, `x5` to the row.
-/

namespace X86.Pilot.ExecScalarsDerefPost

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsXorStep4
open X86.Pilot.ExecScalarsXorOk X86.Pilot.ExecScalarsJumpDefs X86.Pilot.ExecScalarsDerefDefs
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsDerefPost
