module

public import X86.Pilot.SweepST2Program
public import X86.Pilot.STHLvPk3

/-!
# Sweep ST with liveness, in the program

`Hints::push` with `STHLv.Post` (`HPush.Post`, the new hints' blocks live, the registry elsewhere kept) at its address
(`hintsPushHLv`) and at its label (`hintsPushLv`, `STHLv.PH`); `Hints::push_packed` on the streams
(`NewCall0XPacked.PPk`) from `hintsPushPacked`, its precondition by `STHLv.packedPre`, its postcondition by
`STHLv.packedPost` over `hintsPushHLv`'s.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Hints::push` with liveness**: `STHLv.Post` (a window of at least 328 bytes, a nonempty registry) at its address
in the program, libc's allocator succeeding. -/
theorem hintsPushHLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Push_e369d0fd.offset) (ADCallees.HPush.Pre K hs) (STHLv.Post K hs) :=
  (hintsPushHPre h hlibc hsz hK hs).post fun _ _ hm hp => STHLv.post_of hsz hK hm hp

/-- **`Hints::push` on the streams with liveness**, at its label. -/
theorem hintsPushLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) : STHLv.PH K := fun hs =>
  Spec.at_entry (X86.Code.F.Push_e369d0fd.placed h) X86.Code.F.Push_e369d0fd.entry_at (hintsPushHLv h hlibc hsz hK hs)

/-- **`Hints::push_packed` on the streams** (`NewCall0XPacked.PPk`), libc's allocator succeeding. -/
theorem hintsPushPackedPk [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) : NewCall0XPacked.PPk := fun hs =>
  Spec.at_entry (X86.Code.F.Push_packed_e3db89c8.placed h) X86.Code.F.Push_packed_e3db89c8.entry_at
    (((hintsPushPacked h hlibc).pre fun _ hm => STHLv.packedPre hsz hm).post fun _ _ hm hp => by
      obtain ⟨m1, p, mP, hk, hpf, hsame, hcs, hdf⟩ := hp
      exact STHLv.packedPost hsz hm hk (STHLv.post_of hsz (Nat.le_refl _) (STHLv.pre1 hsz hm hk) hpf) hsame hcs hdf)

end

end X86.Pilot
