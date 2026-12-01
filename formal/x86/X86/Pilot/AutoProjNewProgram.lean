module

public import X86.Auto.ProjNewSpec
public import X86.Pilot.FromElemRgProgram
public import X86.Pilot.Memset
public import X86.Code.Placed

/-!
# `<stable_pcs::stack_open::basis::Projection>::new` in the program (X86/Auto)

`New_354f5ef1` by `Auto.ProjNew.spec`: its contract as views (`PreV`/`PostV`), from `from_elem`'s contract with the
registry kept (`fromElemF128Rg`), `memset`'s and libc's allocator.
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- **`Projection::new`**, its contract as views. -/
theorem projNewV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_354f5ef1.offset) X86.Auto.ProjNew.PreV X86.Auto.ProjNew.PostV := by
  have hp := X86.Code.F.Memset.placed h
  have hs := Memset.spec hp
  rw [← Nat.add_zero X86.Code.F.Memset.offset, ← hp.label X86.Code.F.Memset.entry_at] at hs
  exact X86.Auto.ProjNew.spec (X86.Code.F.New_354f5ef1.placed h) hlibc (fromElemF128Rg h hlibc) hs

end

end X86.Pilot
