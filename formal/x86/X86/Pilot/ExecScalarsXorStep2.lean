module

public import X86.Pilot.ExecScalarsXorStep1

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's second read

`wX2` from the first read's return: its word saved in RBP:R13, then `Mem::read(fp + b)` by `ReadSpec`.
-/

namespace X86.Pilot.ExecScalarsXorStep2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsXorStep2
