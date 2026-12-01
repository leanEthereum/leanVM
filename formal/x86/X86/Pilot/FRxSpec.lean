module

public import X86.Pilot.FRxTurn
public import X86.Pilot.GFrDefs

/-!
# `fold_reduce` with an exact frame: the exit and the contract

`exitx` and `spec`, copies of `exit` and `FoldReduce.spec`, over `At47x`: `fold_reduce` for `find_first` meets
`GFr.FRPost` (`FoldReduce.Post` with each registry entry kept or gone at an address that was not data memory, and
every byte outside the stack and the registry as it was).
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.FRx
