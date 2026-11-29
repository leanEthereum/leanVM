module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SpecExtend
public import X86.Pilot.SpecExtend2
public import X86.Cfg.CopySwap
public import X86.Code.F.Spec_extend
public import X86.Code.F.Spec_extend_3

/-!
# `spec_extend` from a slice in the program

`Vec<u8>`'s two copies at their addresses: `Spec_extend` (`lean_xmss`, calling `Grow_amortized`) by
`SpecExtend.spec`; `Spec_extend_3` (calling `Grow_amortized_3`) by the copy transfer, its labels renamed onto
`Spec_extend`'s. `Vec<F128>`'s (`Spec_extend_2`, calling `Reserve_2`) by `SpecExtend2.spec`. The growth path's
contracts from allocators that succeed (`GrowNN`) and `memcpy`'s discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<u8> as SpecExtend<&u8, slice::Iter<u8>>>::spec_extend` (`lean_xmss`'s copy): its contract at its address
in the program, libc's allocator succeeding. -/
theorem specExtend [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend.offset) SpecExtend.Pre SpecExtend.Post :=
  SpecExtend.spec (X86.Code.F.Spec_extend.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized.placed h) X86.Code.F.Grow_amortized.entry_at
      (GrowNN.growAmortized h hmal hpm hrl hfree))
    (memcpy h)

/-- `Spec_extend_3`'s labels onto `Spec_extend`'s. -/
abbrev πSE3 : LabelPerm := .swaps [
  (X86.Code.F.Spec_extend_3.sym, X86.Code.F.Spec_extend.sym), (".LSpec_extend_3_1", ".LSpec_extend_1"),
  (".LSpec_extend_3_5", ".LSpec_extend_5"), (".LSpec_extend_3_4", ".LSpec_extend_4"),
  (X86.Code.F.Grow_amortized_3.sym, X86.Code.F.Grow_amortized.sym), (".LSpec_extend_3_6", ".LSpec_extend_6")]

theorem πSE3_ga : πSE3.g SpecExtend.gaL = X86.Code.F.Grow_amortized_3.sym := by decide +kernel

/-- `Spec_extend_3`, the copy calling `Grow_amortized_3`: `Spec_extend`'s contract at its address in the program,
libc's allocator succeeding. -/
theorem specExtend3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_3.offset) SpecExtend.Pre SpecExtend.Post := by
  have hp := Placed.relabel πSE3 (F := X86.Code.F.Spec_extend.code) (X86.Code.F.Spec_extend_3.placed h)
    (by decide +kernel)
  have hga : Spec (Labels.label (πSE3.g SpecExtend.gaL)) GrowAmortized.PreNN GrowAmortized.PostNN := by
    rw [πSE3_ga]
    exact Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree)
  have hga' := Spec.to_relabel_label πSE3 hga
  have hmc := Spec.to_label πSE3 (by decide +kernel) (memcpy h)
  exact Spec.of_relabel πSE3 (letI := Host.relabel πSE3; SpecExtend.spec hp hga' hmc)

/-- `<Vec<F128> as SpecExtend<&F128, slice::Iter<F128>>>::spec_extend` (`stable_lean_vm_core`'s copy): its contract
at its address in the program, libc's allocator succeeding. -/
theorem specExtend2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_2.offset) SpecExtend2.Pre SpecExtend2.Post :=
  SpecExtend2.spec (X86.Code.F.Spec_extend_2.placed h)
    (Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at
      (GrowNN.reserve_2 h hmal hpm hrl hfree))
    (memcpy h)

end

end X86.Pilot
