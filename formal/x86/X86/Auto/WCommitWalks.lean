module

public import X86.Auto.WCommitCuts
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.WCommitCuts
public meta import X86.Sym

/-!
# `commit`: the walks and the call's decision
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Code.F.Whir_commit_5f76cc46

@[expose] public section

auto_walk wE := run code jumps sk.stops 0 cE.toCut2.S
auto_walk wA := run code jumps sk.stops cA.i cA.toCut2.S

/-- The call to `commit_words`: its return address (frame offset 0) and the caller's `ProverData`. -/
theorem callOk : callOkO [] 32 [] [] cE cA wE.S4 [(0, 0, 8), (1, 0, 64)] = true := by decide +kernel
theorem retOk : retOkW 32 cA wA.S0 (.var 16) [1] = true := by decide +kernel

end

end X86.Auto.WCommit
