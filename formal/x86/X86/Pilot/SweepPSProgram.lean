module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.ReplaySc
public import X86.Code.F.Transcript_replay_sumcheck
public import X86.Pilot.DigH
public import X86.Code.F.Hints_digit_hints

/-!
# Sweep PS in the program

`transcript::replay_sumcheck` (`Transcript_replay_sumcheck`) by `ReplaySc.spec`, `skip_scalars`', `Sponge::sample`'s
and `grow_one`'s (16-byte elements) contracts discharged, libc's allocator succeeding; `hints::digit_hints`
(`Hints_digit_hints`) by `DigH.spec`, `field::g_pow`'s and `grow_one`'s contracts discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::transcript::replay_sumcheck`: its contract at its address in the program, libc's allocator
succeeding. -/
theorem transcriptReplaySumcheck [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck.offset) ReplaySc.Pre ReplaySc.Post :=
  ReplaySc.spec (X86.Code.F.Transcript_replay_sumcheck.placed h)
    (Spec.at_entry (X86.Code.F.Skip_scalars.placed h) X86.Code.F.Skip_scalars.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))

/-- `aggregation::hints::digit_hints`: its contract at its address in the program, libc's allocator succeeding. -/
theorem hintsDigitHints [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hints_digit_hints.offset) DigH.Pre DigH.Post :=
  DigH.spec (X86.Code.F.Hints_digit_hints.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
