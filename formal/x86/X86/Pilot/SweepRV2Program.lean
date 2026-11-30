module

public import X86.Pilot.SweepRVProgram
public import X86.Pilot.SweepRScLvProgram
public import X86.Pilot.SweepWsqGProgram
public import X86.Pilot.SweepWdcApProgram
public import X86.Pilot.RV2

/-!
# Sweep RV2 in the program

`verifier::whir::replay_whir` (`Whir_replay_whir`) by `RV2.spec`, every callee discharged: `derive_config` with its
registry kept and its blocks apart (`whirDeriveConfigAp`), `sample_queries` with the ground word cleared
(`whirSampleQueriesG`), `replay_sumcheck` with its registry kept (`replaySumcheckLv'`), `grind_check`, `skip_samples`,
`next_scalar`, `skip_scalars`, `Sponge::sample`, `merkle_paths`, the configuration's drop glue and libc's `free`.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::whir::replay_whir`, a WHIR opening's transcript replayed: its contract at its address in the program
(the result word and, on `Ok`, the sponge and the stream and opening offsets the Rust replay's on the transcript's
model), every callee discharged, libc's allocator succeeding. -/
theorem replayWhir [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_replay_whir.offset) RV2.Pre RV2.Post :=
  RV2.spec (X86.Code.F.Whir_replay_whir.placed h)
    { dc := Spec.at_entry (X86.Code.F.Whir_derive_config.placed h) X86.Code.F.Whir_derive_config.entry_at
        (whirDeriveConfigAp h hlibc)
      ss := Spec.at_entry (X86.Code.F.Skip_scalars.placed h) X86.Code.F.Skip_scalars.entry_at (skipScalars h)
      gr := Spec.at_entry (X86.Code.F.Grind_check.placed h) X86.Code.F.Grind_check.entry_at (grindCheck2 h)
      sk := Spec.at_entry (X86.Code.F.Skip_samples.placed h) X86.Code.F.Skip_samples.entry_at (skipSamples2 h)
      ns := Spec.at_entry (X86.Code.F.Next_scalar.placed h) X86.Code.F.Next_scalar.entry_at (nextScalar h)
      sq := Spec.at_entry (X86.Code.F.Whir_sample_queries.placed h) X86.Code.F.Whir_sample_queries.entry_at
        (whirSampleQueriesG h hlibc)
      sm := Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h)
      mp := Spec.at_entry (X86.Code.F.Merkle_paths.placed h) X86.Code.F.Merkle_paths.entry_at (merklePaths h)
      rs := Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck.placed h)
        X86.Code.F.Transcript_replay_sumcheck.entry_at (replaySumcheckLv' h hlibc)
      free := hlibc.free
      dr := Spec.at_entry (X86.Code.F.Ptr_drop_glue_20.placed h) X86.Code.F.Ptr_drop_glue_20.entry_at
        (dropVec2_22 h hlibc) }

end

end X86.Pilot
