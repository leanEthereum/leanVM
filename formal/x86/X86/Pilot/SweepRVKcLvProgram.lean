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
theorem replayKeccakS [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak.offset) RVKc.Pre RVKcLv.PostS :=
  RVKc.specS (X86.Code.F.Keccak_replay_keccak.placed h)
    (Spec.at_entry (X86.Code.F.Grind_check.placed h) X86.Code.F.Grind_check.entry_at (grindCheck2 h))
    (Spec.at_entry (X86.Code.F.Skip_samples.placed h) X86.Code.F.Skip_samples.entry_at (skipSamples2 h))
    (Spec.at_entry (X86.Code.F.Next_scalar.placed h) X86.Code.F.Next_scalar.entry_at (nextScalar h))
    (Spec.at_entry (X86.Code.F.Skip_scalars.placed h) X86.Code.F.Skip_scalars.entry_at (skipScalars h))
    (Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h))
    (Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck.placed h) X86.Code.F.Transcript_replay_sumcheck.entry_at
      (replaySumcheckLv h hlibc))

/-- `verifier::keccak::replay_keccak` at its address in the program, for a caller holding blocks: `RVKc.Post`, every
registry entry at an address of data memory at the entry as it was, and `Alloc.RegInv` kept (`RVKcLv.PostLv`). -/
theorem replayKeccakLv [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak.offset) RVKc.Pre RVKcLv.PostLv :=
  (replayKeccakS h hlibc).post fun _ _ _ hq => RVKcLv.postLv_of hq

/-- `replayKeccakLv`, its tables from the loaded image (`RVKc.PreImg`). -/
theorem replayKeccakLvImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak.offset) RVKc.PreImg RVKcLv.PostLv :=
  (replayKeccakLv h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot
