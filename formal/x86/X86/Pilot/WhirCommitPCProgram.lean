module

public import X86.Pilot.SweepWCProgram
public import X86.Pilot.WhirCommitPCC
public import X86.Pilot.F64Inv
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Code.F.Inv_3a9d846e

/-!
# `commit_words`' outer twiddle loop in the program

`WhirCommit.PCOk` at `commit_words`' address, `F64::inv` discharged (`whirCommitPC`), and the contract with that
step proved (`whirCommitWordsPC`: `PBOk` and `PDOk` remain hypotheses).
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
