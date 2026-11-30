module

public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SpecExtendLv
public import X86.Pilot.Program
public import X86.Pilot.IsaFromSpec
public import X86.Code.F.From
public import X86.Code.F.Vec_from_elem_global_4
public import X86.Code.F.Program_g_pow
public import X86.Code.F.Hash_keccak_hash

/-!
# Sweep FT in the program

`Spec_extend_3` (`Vec<u8>`'s `verifier` copy, which `Program::from` and `Proof::to_bytes` call) by
`SpecExtend.specLv` through `πSE3`: `PostLv`, the registry kept but for allocated buffers, libc's allocator
succeeding. `impl From<CompiledProgram> for Program` (`From`) by `IsaFrom.spec`: `vec![0u64; n]`, `g_pow`,
`Spec_extend_3` and `keccak_hash` discharged, libc's allocator succeeding, no live block ending at the top of the
address space (`Sd.TopOk`, as `statement_digest` assumes it).
-/

namespace X86.Pilot

@[expose] public section

/-- `Spec_extend_3`, the copy calling `Grow_amortized_2`: `specExtendLv`'s contract at its address in the program,
libc's allocator succeeding. -/
theorem specExtend3Lv [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_3.offset) SpecExtend.Pre SpecExtend.PostLv := by
  have hp := Placed.relabel πSE3 (F := X86.Code.F.Spec_extend.code) (X86.Code.F.Spec_extend_3.placed h)
    (by decide +kernel)
  have hga : Spec (Labels.label (πSE3.g SpecExtend.gaL)) GrowAmortized.PreNN GrowAmortized.PostNN := by
    rw [πSE3_ga]
    exact Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
      (GrowNN.growAmortized3 h hlibc)
  have hga' := Spec.to_relabel_label πSE3 hga
  have hmc := Spec.to_label πSE3 (by decide +kernel) (memcpy h)
  exact Spec.of_relabel πSE3 (letI := XHost.relabel πSE3; SpecExtend.specLv hp hga' hmc)

/-- `impl From<CompiledProgram> for Program` (`isa`): its contract at its address in the program, `vec![0u64; n]`,
`g_pow`, `Spec_extend_3` and `keccak_hash` discharged, libc's allocator succeeding, no live block ending at the top
of the address space. -/
theorem isaFrom [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk) :
    Spec (Host.addrOf X86.Code.F.From.offset) IsaFrom.Pre IsaFrom.Post :=
  IsaFrom.spec (X86.Code.F.From.placed h) hlibc htop
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_4.placed h) X86.Code.F.Vec_from_elem_global_4.entry_at
      (fromElemU64 h hlibc))
    (Spec.at_entry (X86.Code.F.Program_g_pow.placed h) X86.Code.F.Program_g_pow.entry_at (gPow h))
    (Spec.at_entry (X86.Code.F.Spec_extend_3.placed h) X86.Code.F.Spec_extend_3.entry_at (specExtend3Lv h hlibc))
    (Spec.at_entry (X86.Code.F.Hash_keccak_hash.placed h) X86.Code.F.Hash_keccak_hash.entry_at (keccakHash h))

end

end X86.Pilot
