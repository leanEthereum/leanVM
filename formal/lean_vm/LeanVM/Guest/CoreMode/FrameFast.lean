/-
  LeanVM.Guest.CoreMode.FrameFast

  The frame walk's checks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy

/-!
# The frame walk's checks, for the kernel

The frame modules decide `FK.frameOkK` and `FK.frameWinK` on their copies (`kernel_copy`, `LeanVM.Guest.KernelCopy`):
the projection functions as projections, the `casesOn`s and matchers as their recursors, the result beta-reduced.
Each check's copy is equal to it (`frameOkK.kc_eq`, `frameWinK.kc_eq`).
-/

namespace LeanVM.Guest.CoreMode.FK

@[expose] public section

kernel_copy frameOkK frameWinK within LeanVM.Guest.CoreMode replace Check.setF.kc_eq

end

end LeanVM.Guest.CoreMode.FK
