module

public import X86.Auto.HintsPackedV
public import X86.Pilot.SweepSTLvProgram

/-!
# `Hints::push` and `Hints::push_packed` as views in the program (X86/Auto)

`Push_e369d0fd` by `Auto.HintsPush.specV` of `hintsPushHLv`: the hints as views (`HintsV`), the entry's block moved
into them (`HintsEff`); at its address (`hintsPushV`) and at its label (`hintsPushVL`, what `At2H.callV`/`callOJ`
take). `Push_packed_e3db89c8` by `Auto.HintsPacked.specV` of `hintsPushPackedPk` (`hintsPushPackedV`, at its label).
The classic contracts are kept for their users.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Hints::push`**, its contract as views (a window of at least 328 bytes, a nonempty registry), libc's allocator
succeeding. -/
theorem hintsPushV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Push_e369d0fd.offset) (X86.Auto.HintsPush.PreV K hs)
      (X86.Auto.HintsPush.PostV K hs) :=
  X86.Auto.HintsPush.specV (hintsPushHLv h hlibc hsz hK hs)

/-- **`Hints::push`** as views, at its label. -/
theorem hintsPushVL [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 328 ≤ K) (hs : List ADCallees.Strm) :
    Spec (Labels.label X86.Code.F.Push_e369d0fd.sym) (X86.Auto.HintsPush.PreV K hs)
      (X86.Auto.HintsPush.PostV K hs) :=
  Spec.at_entry (X86.Code.F.Push_e369d0fd.placed h) X86.Code.F.Push_e369d0fd.entry_at (hintsPushV h hlibc hsz hK hs)

/-- **`Hints::push_packed`** as views, at its label, libc's allocator succeeding. -/
theorem hintsPushPackedV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) (hs : List ADCallees.Strm) :
    Spec (Labels.label X86.Code.F.Push_packed_e3db89c8.sym) (X86.Auto.HintsPacked.PreV hs)
      (X86.Auto.HintsPacked.PostV hs) :=
  X86.Auto.HintsPacked.specV (hintsPushPackedPk h hlibc hsz hs)

end

end X86.Pilot
