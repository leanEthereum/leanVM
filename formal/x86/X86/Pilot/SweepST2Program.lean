module

public import X86.Pilot.Program
public import X86.Pilot.SweepSTProgram
public import X86.Pilot.STPackedRun
public import X86.Code.F.Push_packed_e3db89c8
public import X86.Pilot.STCountEntry
public import X86.Code.F.Push_count_d778356d
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Pilot.STHPre3
public import X86.Pilot.STHPost5
public import X86.Cfg.Rec

/-!
# Sweep ST, part 2, in the program

`Hints::push_packed` (`Push_packed`) by `STPacked.spec`, `malloc`'s and `Hints::push`'s contracts discharged;
`Hints::push_count` (`Push_count`) by `STCount.spec`, with `g_pow`'s (`fieldGPow`) too; `Hints::push` from
`ADCallees.HPush.Pre` (`STHPush.pre_of`), its register-level postcondition; `Hints::push`'s contract in
`ADCallees.HPush`'s terms (`STHPush.post_of`).
-/

namespace X86.Pilot

@[expose] public section

/-- `Hints::push_packed`: its contract at its address in the program, libc's allocator succeeding. -/
theorem hintsPushPacked [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Push_packed_e3db89c8.offset) STPacked.Pre STPacked.Post :=
  STPacked.spec (X86.Code.F.Push_packed_e3db89c8.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Push_e369d0fd.placed h) X86.Code.F.Push_e369d0fd.entry_at (hintsPush h hlibc))

/-- `Hints::push_count`: its contract at its address in the program, libc's allocator succeeding. -/
theorem hintsPushCount [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Push_count_d778356d.offset) STCount.Pre STCount.Post :=
  STCount.spec (X86.Code.F.Push_count_d778356d.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))
    (Spec.at_entry (X86.Code.F.Push_e369d0fd.placed h) X86.Code.F.Push_e369d0fd.entry_at (hintsPush h hlibc))

/-- `Hints::push` from `HPush.Pre` (a window of at least 328 bytes, a nonempty registry), with its register-level
postcondition: what remains of `HPush`'s contract is the postcondition's bridge. -/
theorem hintsPushHPre [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Push_e369d0fd.offset) (ADCallees.HPush.Pre K hs) STPush.PostF :=
  (hintsPush h hlibc).pre fun _ hm => STHPush.pre_of hsz hK hm

/-- **`Hints::push`**: `ADCallees.HPush`'s contract (a window of at least 328 bytes, a nonempty registry) at its address
in the program, libc's allocator succeeding. -/
theorem hintsPushH [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Push_e369d0fd.offset) (ADCallees.HPush.Pre K hs) (ADCallees.HPush.Post K hs) :=
  (hintsPushHPre h hlibc hsz hK hs).post fun _ _ hm hp => STHPush.post_of hsz hK hm hp

end

end X86.Pilot
