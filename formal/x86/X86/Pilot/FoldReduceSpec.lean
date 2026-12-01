module

public import X86.Pilot.FoldReduceTurn

/-!
# `fold_reduce` for `find_first`: the exit and the contract

`wE` returns `(R15, R12)` as `(RAX, RDX)` and pops (`exit`); the entry, `dispatch`, the combine loop (`Sym.loop`
over the slots left) and the exit compose to the contract (`spec`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

theorem cs_cases {q : Reg64} (hq : calleeSaved q = true)
    (hn : q ∉ ([(Reg64.rbx, 80), (.r12, 88), (.r14, 96), (.r15, 104)] : List (Reg64 × Nat)).map Prod.fst) :
    q = .rbp ∨ q = .r13 := by
  cases q <;> simp_all [calleeSaved]

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.FoldReduce
