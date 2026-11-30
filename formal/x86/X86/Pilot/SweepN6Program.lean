module

public import X86.Pilot.Program
public import X86.Pilot.SOCS0Step
public import X86.Pilot.SOCS35
public import X86.Code.F.Stack_open_commit
public import X86.Code.F.Whir_commit_words
public import X86.Code.Placed

/-!
# `stack_open::commit` in the program

`Stack_open_commit` by `SOCCuts.spec_of`: its entry to `commit_words`' return (`SOCS0.s0`) and on to
`hash_to_scalars`' return (`SOCS35.s35`) proved, `hash_to_scalars` discharged by its program theorem;
`commit_words`' contract with the registry kept (`SOCS0.CWPost`) a hypothesis (`WhirCommit.Post` does not state the
registry's other entries kept, and `PDOk` is not proved yet); the steps after `hash_to_scalars`' return
(`SOCCuts.Rest`) not yet proved.
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_pcs::stack_open::commit`**: its contract at its address in the program, for `K` bytes of stack below its
frame, given `commit_words`' contract with the registry kept and the steps after `hash_to_scalars`' return. -/
theorem stackOpenCommit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {K SX : Nat} (hK : SX + 1128 ≤ K)
    (hcw : Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (SOCS0.CWPost SX))
    (hrest : SOCCuts.Rest K X86.Code.F.Stack_open_commit.offset) :
    Spec (Host.addrOf X86.Code.F.Stack_open_commit.offset) (SOCModel.Pre K) (SOCModel.Post K) :=
  SOCCuts.spec_of (hrest.steps (SOCS0.s0 (X86.Code.F.Stack_open_commit.placed h) hK
    (Spec.at_entry (X86.Code.F.Whir_commit_words.placed h) X86.Code.F.Whir_commit_words.entry_at hcw))
    (SOCS35.s35 (X86.Code.F.Stack_open_commit.placed h) hK
      (Spec.at_entry (X86.Code.F.Merkle_hash_to_scalars.placed h) X86.Code.F.Merkle_hash_to_scalars.entry_at
        (hashToScalars h))))

end

end X86.Pilot
