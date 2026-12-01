module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.RVKc
public import X86.Code.Placed

/-!
# Sweep RV in the program

`verifier::keccak::replay_keccak` (`Keccak_replay_keccak`) by `RVKc.spec`; on the way, the contracts it chains:
`grind_check` with the transcript's pointer, opening offset and `checked` kept (`RVGrind.spec2`), `skip_samples` with
the ground word cleared (`RVSkipS.spec2`), and `transcript::replay_sumcheck` (`ReplaySc.spec`), libc's allocator
succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::transcript::Transcript::grind_check`, with the proof record's pointer, the opening offset and `checked`
kept and the transcript kept at zero bits: its contract at its address in the program. -/
theorem grindCheck2 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_check_b736ba0a.offset) GrindCheck.Pre RVGrind.Post2 := by
  have hab := Spec.at_entry (X86.Code.F.Absorb_c562d808.placed h) X86.Code.F.Absorb_c562d808.entry_at (spongeAbsorb h)
  have hdx := Spec.at_entry (X86.Code.F.Duplex_e347ad61.placed h) X86.Code.F.Duplex_e347ad61.entry_at (duplex h)
  exact RVGrind.spec2 (X86.Code.F.Grind_check_b736ba0a.placed h) hab hdx

/-- `verifier::transcript::Transcript::skip_samples`, with the ground word cleared after a sample: its contract at its
address in the program. -/
theorem skipSamples2 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_samples_42bcc216.offset) SkipSamples.Pre RVSkipS.Post2 := by
  have hs := Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h)
  exact RVSkipS.spec2 (X86.Code.F.Skip_samples_42bcc216.placed h) hs

/-- `verifier::transcript::replay_sumcheck`: its contract at its address in the program, `skip_scalars`',
`Sponge::sample`'s and `grow_one`'s discharged, libc's allocator succeeding. -/
theorem replaySumcheckRV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck_d20929a6.offset) ReplaySc.Pre ReplaySc.Post :=
  ReplaySc.spec (X86.Code.F.Transcript_replay_sumcheck_d20929a6.placed h)
    (Spec.at_entry (X86.Code.F.Skip_scalars_b37c0158.placed h) X86.Code.F.Skip_scalars_b37c0158.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc))

/-- `verifier::keccak::replay_keccak`, the Keccak reduction's transcript replayed: its contract at its address in the
program (the result word and, on `Ok`, the sponge and the stream offset the Rust replay's on the transcript's model),
every callee discharged, libc's allocator succeeding. -/
theorem replayKeccak [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak_72c08093.offset) RVKc.Pre RVKc.Post :=
  RVKc.spec (X86.Code.F.Keccak_replay_keccak_72c08093.placed h)
    (Spec.at_entry (X86.Code.F.Grind_check_b736ba0a.placed h) X86.Code.F.Grind_check_b736ba0a.entry_at (grindCheck2 h))
    (Spec.at_entry (X86.Code.F.Skip_samples_42bcc216.placed h) X86.Code.F.Skip_samples_42bcc216.entry_at (skipSamples2 h))
    (Spec.at_entry (X86.Code.F.Next_scalar_de082897.placed h) X86.Code.F.Next_scalar_de082897.entry_at (nextScalar h))
    (Spec.at_entry (X86.Code.F.Skip_scalars_b37c0158.placed h) X86.Code.F.Skip_scalars_b37c0158.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck_d20929a6.placed h) X86.Code.F.Transcript_replay_sumcheck_d20929a6.entry_at
      (replaySumcheckRV h hlibc))

end

end X86.Pilot
