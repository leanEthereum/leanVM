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
theorem replayWhir [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_replay_whir_ccdce52b.offset) RV2.Pre RV2.Post :=
  RV2.spec (X86.Code.F.Whir_replay_whir_ccdce52b.placed h)
    { dc := Spec.at_entry (X86.Code.F.Whir_derive_config_72b21fcd.placed h) X86.Code.F.Whir_derive_config_72b21fcd.entry_at
        (whirDeriveConfigAp h hlibc)
      ss := Spec.at_entry (X86.Code.F.Skip_scalars_b37c0158.placed h) X86.Code.F.Skip_scalars_b37c0158.entry_at (skipScalars h)
      gr := Spec.at_entry (X86.Code.F.Grind_check_b736ba0a.placed h) X86.Code.F.Grind_check_b736ba0a.entry_at (grindCheck2 h)
      sk := Spec.at_entry (X86.Code.F.Skip_samples_42bcc216.placed h) X86.Code.F.Skip_samples_42bcc216.entry_at (skipSamples2 h)
      ns := Spec.at_entry (X86.Code.F.Next_scalar_de082897.placed h) X86.Code.F.Next_scalar_de082897.entry_at (nextScalar h)
      sq := Spec.at_entry (X86.Code.F.Whir_sample_queries_4a2092a6.placed h) X86.Code.F.Whir_sample_queries_4a2092a6.entry_at
        (whirSampleQueriesG h hlibc)
      sm := Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h)
      mp := Spec.at_entry (X86.Code.F.Merkle_paths_ccc77754.placed h) X86.Code.F.Merkle_paths_ccc77754.entry_at (merklePaths h)
      rs := Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck_d20929a6.placed h)
        X86.Code.F.Transcript_replay_sumcheck_d20929a6.entry_at (replaySumcheckLv' h hlibc)
      free := hlibc.free
      dr := Spec.at_entry (X86.Code.F.Ptr_drop_glue_93b5a979.placed h) X86.Code.F.Ptr_drop_glue_93b5a979.entry_at
        (dropVec2_22 h hlibc) }

end

end X86.Pilot
