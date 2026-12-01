module

public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SpecExtendLv
public import X86.Pilot.Program
public import X86.Pilot.IsaFromSpec
public import X86.Code.F.From_3aa22174
public import X86.Code.F.Vec_from_elem_global_cd222801
public import X86.Code.F.Program_g_pow_e150fc98
public import X86.Code.F.Hash_keccak_hash_82f82e2e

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
theorem specExtend3Lv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_4e26b190.offset) SpecExtend.Pre SpecExtend.PostLv := by
  have hp := Placed.relabel πSE3 (F := X86.Code.F.Spec_extend_0f894c1a.code) (X86.Code.F.Spec_extend_4e26b190.placed h)
    (by decide +kernel)
  have hga : Spec (Labels.label (πSE3.g SpecExtend.gaL)) GrowAmortized.PreNN GrowAmortized.PostNN := by
    rw [πSE3_ga]
    exact Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc)
  have hga' := Spec.to_relabel_label πSE3 hga
  have hmc := Spec.to_label πSE3 (by decide +kernel) (memcpy h)
  exact Spec.of_relabel πSE3 (letI := XHostV.relabel πSE3 (by decide +kernel); SpecExtend.specLv hp hga' hmc)

end

end X86.Pilot
