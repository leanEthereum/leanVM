module

public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SpecExtendLv

/-!
# `spec_extend` from a slice with the registry kept, in the program

`Vec<u8>`'s `lean_xmss` copy (`Spec_extend`) by `SpecExtend.specLv`: `PostLv` keeps the registry's entry at the old
pointer when the old capacity is zero, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<u8> as SpecExtend<&u8, slice::Iter<u8>>>::spec_extend` (`lean_xmss`'s copy): `specExtend` with every entry
of the registry kept but the new buffer's and an allocated old buffer's. -/
theorem specExtendLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_0f894c1a.offset) SpecExtend.Pre SpecExtend.PostLv :=
  SpecExtend.specLv (X86.Code.F.Spec_extend_0f894c1a.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_64a997ee.placed h) X86.Code.F.Grow_amortized_64a997ee.entry_at
      (GrowNN.growAmortized h hlibc))
    (memcpy h)

end

end X86.Pilot
