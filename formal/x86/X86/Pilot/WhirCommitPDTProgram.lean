module

public import X86.Pilot.WhirCommitPDProgram
public import X86.Pilot.WhirCommitA1
public import X86.Pilot.WhirCommitSpec
public import X86.Pilot.Permute
public import X86.Pilot.HasherUpdate
public import X86.Pilot.WhirCommitRest
public import X86.Pilot.WhirCommitPDSDefs
public import X86.Pilot.WhirCommitPDMDefs
public import X86.Pilot.WhirCommitPDMTA
public import X86.Pilot.WhirCommitPDMFam
public import X86.Pilot.WhirCommitPDMHash
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public import X86.Pilot.WhirCommitPDMTG
public import X86.Spec.Kit
public import X86.Pilot.WhirCommitWalks
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Pilot.GrowNNOne
public import X86.Pilot.WdcRgKit
public import X86.Pilot.WhirCommitPDMTDefs
public import X86.Pilot.SweepWCProgram
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.New_call_de135192
public import X86.Code.F.Grow_one_b99442c3
public import X86.Code.F.Vec_from_elem_global_e0acb8c1
public import X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

/-!
# `commit_words`' Merkle loop in the program

`merkleTaskR`: the pool task of `MerkleTree::from_leaves` (`New_call_24`) under `NC24.R.PreR`, `hash_many`'s contract
discharged. `whirCommitMT`: `WhirCommit.MTurnOk` (a turn of the tree's loop) at `commit_words`' address, `grow_one` and
the task discharged; `dispatch`'s contract (now `DispatchSpecI D`, proved, from an `Amb` in the precondition), the
task's and the zero state's labels 32-bit immediates, and `from_elem::<[u8; 32]>` returning a block that ends below
`2^64` (`FEPostT`; `FromElemB32`'s contract gives the rest) hypotheses. `whirCommitWordsPDT`: the contract with `TopOk`
and `BlkOk` left; `whirCommitWordsPDTRg`: the same with `PostRg` (the registry's entries at the entry's data bytes and
`RegInv` kept).
-/

namespace X86.Pilot

open X86

@[expose] public section

/-- The pool task of `MerkleTree::from_leaves` under `PreR` (its range's parents only), in the program. -/
theorem merkleTaskR [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_de135192.offset) NC24.R.PreR NC24.Post :=
  NC24.R.spec (X86.Code.F.New_call_de135192.placed h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.entry_at (hashMany h))

end

end X86.Pilot
