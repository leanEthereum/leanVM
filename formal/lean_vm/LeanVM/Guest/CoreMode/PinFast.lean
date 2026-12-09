/-
  LeanVM.Guest.CoreMode.PinFast

  The pinned pairing pass as the kernel evaluates it in fewer steps (`kernel_copy`), equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.PairPinDefs
public import LeanVM.Guest.CoreMode.FrameFast
meta import LeanVM.Guest.KernelCopy

/-!
# The pinned pairing pass, for the kernel

The windows of the pinned pass decide `pairGoP` on its copy (`pairGoP.kc`, `pairGoP.kc_eq`), which reads the
pairing's step on its own copy (`FrameFast.lean`).
-/

namespace LeanVM.Guest.CoreMode.FK

@[expose] public section

kernel_copy pairGoP
    within LeanVM.Guest.CoreMode
  lift_lambdas 8

end

end LeanVM.Guest.CoreMode.FK
