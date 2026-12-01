module

public import X86.Pilot.FoldReduceLoop

/-!
# `fold_reduce`: a turn of the combine loop

`wL` from the head at slot `j`: the tag set or clear, back to the head at `j + 1` or, after the last slot, `free`.
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

theorem orS_eval [Labels] (E : Env) : orS.eval E = E.regs .r15 ||| E.load 0 0 8 := by
  simp only [orS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem nxS_eval [Labels] (E : Env) : nxS.eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rax) := by
  simp only [nxS, Sym.eval]

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.FoldReduce
