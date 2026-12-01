module

public import X86.Pilot.Program
public import X86.Pilot.NC4BodyStage3

/-!
# `skip::sums`' pool task in the program
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `skip::sums` (`New_call_4`): its contract at its address in the program, `Layer::state`'s,
`memset`'s, `embed_run`'s, `block`'s and `memcpy`'s contracts discharged. -/
theorem skipSumsTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_abe710e4.offset) (fun m => NC4Model.Pre m ∧ NC4BodyStage3.BPF m)
      (NC4Model.Post NC4BodyModel6.cF) :=
  NC4BodyStage3.spec (X86.Code.F.New_call_abe710e4.placed h)
    (Spec.at_entry (X86.Code.F.State_81c6c04b.placed h) X86.Code.F.State_81c6c04b.entry_at (layerState h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Kernels_embed_run_82bfd8a1.placed h) X86.Code.F.Kernels_embed_run_82bfd8a1.entry_at (embedRun h))
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (memcpy h)

end

end X86.Pilot
