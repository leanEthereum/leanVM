module

public import X86.Pilot.SweepJProgram
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.TB2Lv

/-!
# `AggregateClaims::to_bytes` with the registry kept, in the program

`To_bytes_2` by `ToBytes2.specLv`: `spec_extend` by `specExtendLv`, `grow_one` by `GrowNN.growOne_4`, libc's allocator
succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `claims::AggregateClaims::to_bytes`: `toBytes2`, and every entry of the registry at a byte of data memory at the
entry kept. -/
theorem toBytes2Lv [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.To_bytes_2.offset) ToBytes2.Pre
      (fun m m' => ToBytes2.Post m m' ∧
        ∀ q, (m.dmem.get? q).isSome → AllocModel.live m'.dmem q = AllocModel.live m.dmem q) :=
  ToBytes2.specLv (X86.Code.F.To_bytes_2.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend.placed h) X86.Code.F.Spec_extend.entry_at (specExtendLv h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_4.placed h) X86.Code.F.Grow_one_4.entry_at (GrowNN.growOne_4 h hlibc))

end

end X86.Pilot
