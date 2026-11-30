module

public import X86.Pilot.Program
public import X86.Pilot.WhirCommitMain
public import X86.Code.F.Whir_commit_words

/-!
# Sweep WC in the program

`stable_pcs::whir::commit_words` (`Whir_commit_words`) by `WhirCommit.spec`: `memcpy` and `keccak256::keccak_f`
discharged. The steps after the hasher is built (`WhirCommit.PBOk`, `PCOk`, `PDOk`) remain hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, the steps past the hasher as
hypotheses. -/
theorem whirCommitWords [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {SX : Nat} (hSX : 296 ≤ SX)
    (hb : WhirCommit.PBOk SX X86.Code.F.Whir_commit_words.offset)
    (hc : WhirCommit.PCOk SX X86.Code.F.Whir_commit_words.offset)
    (hd : WhirCommit.PDOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  WhirCommit.spec (X86.Code.F.Whir_commit_words.placed h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
      (keccak256KeccakF h)) hSX hb hc hd

end

end X86.Pilot
