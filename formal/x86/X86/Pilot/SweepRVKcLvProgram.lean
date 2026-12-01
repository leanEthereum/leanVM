module

public import X86.Pilot.SweepRVProgram
public import X86.Pilot.SweepRScLvProgram
public import X86.Pilot.Tab20ImgProgram
public import X86.Pilot.RVKcLv

/-!
# `replay_keccak` with the registry kept, in the program

`verifier::keccak::replay_keccak` (`Keccak_replay_keccak`) by `RVKc.specS` / `RVKc.specLv`: `replayKeccak`'s contract,
and every registry entry kept, which a caller holding live blocks across the call needs. `replay_sumcheck` by
`replaySumcheckLv` (no challenges, the registry kept), the other callees as in `replayKeccak`, libc's allocator
succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::keccak::replay_keccak` at its address in the program: `RVKc.Post`, and every registry entry as at the
entry (`RVKcLv.PostS`), libc's allocator succeeding. -/
theorem replayKeccakS [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak_72c08093.offset) RVKc.Pre RVKcLv.PostS :=
  RVKc.specS (X86.Code.F.Keccak_replay_keccak_72c08093.placed h)
    (Spec.at_entry (X86.Code.F.Grind_check_b736ba0a.placed h) X86.Code.F.Grind_check_b736ba0a.entry_at (grindCheck2 h))
    (Spec.at_entry (X86.Code.F.Skip_samples_42bcc216.placed h) X86.Code.F.Skip_samples_42bcc216.entry_at (skipSamples2 h))
    (Spec.at_entry (X86.Code.F.Next_scalar_de082897.placed h) X86.Code.F.Next_scalar_de082897.entry_at (nextScalar h))
    (Spec.at_entry (X86.Code.F.Skip_scalars_b37c0158.placed h) X86.Code.F.Skip_scalars_b37c0158.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck_d20929a6.placed h) X86.Code.F.Transcript_replay_sumcheck_d20929a6.entry_at
      (replaySumcheckLv h hlibc))

/-- `verifier::keccak::replay_keccak` at its address in the program, for a caller holding blocks: `RVKc.Post`, every
registry entry at an address of data memory at the entry as it was, and `Alloc.RegInv` kept (`RVKcLv.PostLv`). -/
theorem replayKeccakLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak_72c08093.offset) RVKc.Pre RVKcLv.PostLv :=
  (replayKeccakS h hlibc).post fun _ _ _ hq => RVKcLv.postLv_of hq

/-- `replayKeccakLv`, its tables from the loaded image (`RVKc.PreImg`). -/
theorem replayKeccakLvImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak_72c08093.offset) RVKc.PreImg RVKcLv.PostLv :=
  (replayKeccakLv h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot
