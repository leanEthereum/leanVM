module

public import X86.Pilot.IsaFromEntry2
public import X86.Pilot.IsaFromArm
public import X86.Pilot.IsaFromLast

/-!
# `Program::from`: the contract

`ivStep`: an IV turn, after the last word the hash, `free` and the return (`Steps.iv`). `steps`: the five steps from
the callees' contracts; `spec`: the contract (`spec_of_steps`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From_3aa22174

@[expose] public section

/-- `g_pow`'s contract value (`GPow.gpowM`) is `gpD` over the machine's memory at its exponent: the stacked bytecode's
`g_pow` is the contract's. -/
theorem gpowM_gpD [XHostV] (d : MachineData) : GPow.gpowM d = gpD d.dmem (GPow.eOf d) := rfl

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.IsaFrom
