module

public import X86.Pilot.Program
public import X86.Pilot.WhirCommitA1
public import X86.Pilot.WhirCommitSpec
public import X86.Pilot.WhirCommitWalks
public import X86.Sym
public import X86.Pilot.Permute
public import X86.Pilot.HasherUpdate
public import X86.Pilot.WhirCommitRest
public import X86.Code.F.Whir_commit_words_41efdcb8

/-!
# Sweep WC in the program

`stable_pcs::whir::commit_words` (`Whir_commit_words`) by `WhirCommit.spec`: `memcpy` and `keccak256::keccak_f`
discharged. The steps after the hasher is built (`WhirCommit.PBOk`, `PCOk`, `PDOk`) remain hypotheses.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
