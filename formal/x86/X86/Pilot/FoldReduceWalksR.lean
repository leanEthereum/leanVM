module

public import X86.Pilot.FoldReduceWalks
public meta import X86.Code.F.Stable_parallel_fold_reduce
public meta import X86.Sym
public meta import X86.Pilot.FoldReduceWalks

/-!
# `fold_reduce`'s walks keep R13

The walks of `FoldReduceWalks` run again here (`vA`, `vB`, `vC`, `vL`), their leaves equal to the originals', so that
the states' facts the originals' checks leave out (R13 untouched) are decided in this module.
-/

namespace X86.Pilot.FoldReduceWalks

open X86 X86.Sym X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

sym_walk vA := run code jumps [] 0 SA
sym_walk vB := run code jumps [36] 17 S17
sym_walk vC := run code jumps [36] 33 S33
sym_walk vL := run code jumps [36] 36 S36

theorem wA_r13 : keeps wA.S0 [.r13] = true := by
  have e := wA.symm.trans vA
  injection e with e
  injection e with e
  injection e with _ e
  rw [e]
  decide +kernel

theorem wB_r13 : keeps wB.S1 [.r13] = true := by
  have e := wB.symm.trans vB
  injection e with e
  injection e with _ e
  injection e with e
  injection e with _ e
  rw [e]
  decide +kernel

theorem wC_r13 : keeps wC.S0 [.r13] = true := by
  have e := wC.symm.trans vC
  injection e with e
  injection e with e
  injection e with _ e
  rw [e]
  decide +kernel

theorem wL_r13 : keeps wL.S0 [.r13] = true ∧ keeps wL.S1 [.r13] = true ∧ keeps wL.S2 [.r13] = true ∧
    keeps wL.S3 [.r13] = true := by
  have e := wL.symm.trans vL
  injection e with e
  injection e with e0 e
  injection e with e1 e
  injection e with e2 e
  injection e with e3 _
  injection e0 with _ e0
  injection e1 with _ e1
  injection e2 with _ e2
  injection e3 with _ e3
  rw [e0, e1, e2, e3]
  decide +kernel

end

end X86.Pilot.FoldReduceWalks
