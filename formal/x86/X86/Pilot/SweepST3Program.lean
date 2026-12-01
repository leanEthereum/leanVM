module

public import X86.Pilot.Program
public import X86.Pilot.SweepSTProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.STESpec
public import X86.Code.F.Extend_1a6ad599
public import X86.Code.F.Stream_8ace1ff9
public import X86.Code.F.Grow_amortized_85c4b444

/-!
# Sweep ST, part 3, in the program

`Hints::extend` (`Extend`) by `STE.spec`: `Hints::stream`'s (`hintsStream`), `grow_amortized`'s (the verifier's copy,
`GrowNN.growAmortized3`) and `memcpy`'s contracts discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Hints::extend`**: its contract (`STE.Pre` to `STE.Post`: `self` holds `hExt hs os`, `other` its streams emptied)
at its address in the program, for a window of at least 344 bytes and a nonempty registry, libc's allocator
succeeding. -/
theorem hintsExtend [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) {K : Nat} (hK : 344 ≤ K) (o : BitVec 64) (hs os : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Extend_1a6ad599.offset) (STE.Pre K o hs os) (STE.Post K o hs os) :=
  STE.spec hsz hK (X86.Code.F.Extend_1a6ad599.placed h)
    (Spec.at_entry (X86.Code.F.Stream_8ace1ff9.placed h) X86.Code.F.Stream_8ace1ff9.entry_at (hintsStream h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))
    (memcpy h)

end

end X86.Pilot
