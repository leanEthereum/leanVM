module

public import X86.Pilot.SweepReadDProgram
public import X86.Pilot.ExecScalarsReadEff

/-!
# `Mem::read`'s contract in the model's terms, in the program

`ExecScalarsRead.ReadSpec` (a call from `execute_scalars`' loop: the model's `MemW.read`, the effect `MemEff`) from
`memReadD` at `Read_2`'s entry, by `pre_of` and `post_of`.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Mem::read` in the model's terms** in the program, libc's allocator succeeding. -/
theorem readSpec [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ExecScalarsRead.ReadSpec :=
  Spec.post (Spec.pre (Spec.at_entry (X86.Code.F.Read_e7b57311.placed h) X86.Code.F.Read_e7b57311.entry_at (memReadD h hlibc))
    fun _ hm => ExecScalarsRead.pre_of hm) fun _ _ hm hq => ExecScalarsRead.post_of hm hq

end

end X86.Pilot
