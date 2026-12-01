module

public import X86.Pilot.FRxEntry

/-!
# `fold_reduce` with an exact frame: `dispatch` and the loop's first head

`toHeadx`, a copy of `toHead` carrying the frame `Fx`: `wB`'s writes in the stack, `dispatch`'s in the buffer or the
stack (`dX`).
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.FRx
