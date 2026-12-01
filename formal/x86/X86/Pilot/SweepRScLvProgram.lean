module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.RScLvSpec
public import X86.Code.Placed

/-!
# `replay_sumcheck` with the registry kept, in the program

`verifier::transcript::replay_sumcheck` (`Transcript_replay_sumcheck`) by `ReplayScLv.specLv`: `replaySumcheckRV`'s
contract, and with no challenges every entry of the registry as at the entry, which a caller holding live blocks across
the call needs. `skip_scalars`, `Sponge::sample` and `grow_one` (`GrowNN.growOne_12`) discharged, libc's allocator
succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::transcript::replay_sumcheck` at its address in the program: `ReplaySc.Post`, and with no challenges
(`vOf m = 0`) every entry of the registry as it was, libc's allocator succeeding. -/
theorem replaySumcheckLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck_d20929a6.offset) ReplaySc.Pre ReplayScLv.PostLv :=
  ReplayScLv.specLv (X86.Code.F.Transcript_replay_sumcheck_d20929a6.placed h)
    (Spec.at_entry (X86.Code.F.Skip_scalars_b37c0158.placed h) X86.Code.F.Skip_scalars_b37c0158.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc))

/-- `replaySumcheckLv`'s postcondition unfolded, as a caller states it. -/
theorem replaySumcheckLv' [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck_d20929a6.offset) ReplaySc.Pre fun m m' =>
      ReplaySc.Post m m' ∧ (ReplaySc.vOf m = 0 → ∀ q, AllocModel.live m'.dmem q = AllocModel.live m.dmem q) :=
  replaySumcheckLv h hlibc

end

end X86.Pilot
