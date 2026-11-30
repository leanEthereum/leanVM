module

public import X86.Pilot.WhirCommitPBProgram
public import X86.Pilot.WhirCommitPDKit
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Pilot.WhirCommitPDFam
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public import X86.Pilot.WhirCommitPDSDefs
public import X86.Pilot.WhirCommitPDWalks
public import X86.Sym.Div
public import X86.Pilot.WhirCommitPDMDefs
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Pilot.WhirCommitWalks
public import X86.Code.F.New_call_9b5348ec

/-!
# `commit_words` past `encode`'s division, in the program

`WhirCommit.WOk` (`D206` to `A272`, the codeword's items written) at `commit_words`' address (`whirCommitW`):
`__rust_alloc` and `written`'s task (`New_call_30`, `writtenTask`) discharged, `dispatch`'s contract a hypothesis (now
`DispatchSpecI D`, proved, from an `Amb` in the precondition), the task's 65672 bytes of stack below `dispatch`'s frames
within the callees' stack `SX`, the task's label a 32-bit immediate. `whirCommitWordsPD`: the contract with `RestAOk`
(`A272` to the return) the one step left. `whirCommitWordsPDS`: `transform`'s entry (the division, the asserts, the
search for `split`) proved too, `TopOk` (`top_layers`) and `RestLOk` (the blocks, the tree, the return) left.
`whirCommitWordsPDM`: the return proved too (`MExitOk`), `TopOk`, `BlkOk` (the blocks to the tree's first head) and
`MTurnOk` (a turn of the tree's loop) left.
-/

namespace X86.Pilot

open X86

@[expose] public section

end

end X86.Pilot
