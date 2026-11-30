module

public import X86.Pilot.SweepFTProgram
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.ToBytesAssembly
public import X86.Code.F.To_bytes

/-!
# Sweep TB in the program

`AggregateProof::to_bytes` (`To_bytes`): `toBytesOfParts`, its
contract at its address from the entry step and the phase's steps (`ToBytes.spec_of_parts`), both `spec_extend`
copies discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::proof::AggregateProof::to_bytes`: its contract at its address in the program from the entry step
and the phase's steps, libc's allocator succeeding. -/
theorem toBytesOfParts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hentry : ∀ m, ToBytes.Pre m → Eventually (stepX) (fun st => ToBytes.A28 X86.Code.F.To_bytes.offset m 0 st ∨
      ToBytes.A38 X86.Code.F.To_bytes.offset m st) ⟨m, Host.addrOf X86.Code.F.To_bytes.offset⟩)
    (hph : ToBytes.PSteps X86.Code.F.To_bytes.offset) :
    Spec (Host.addrOf X86.Code.F.To_bytes.offset) ToBytes.Pre ToBytes.Post :=
  ToBytes.spec_of_parts (X86.Code.F.To_bytes.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend.placed h) X86.Code.F.Spec_extend.entry_at (specExtendLv h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_3.placed h) X86.Code.F.Spec_extend_3.entry_at (specExtend3Lv h hlibc))
    hentry hph

end

end X86.Pilot
