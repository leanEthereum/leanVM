/-
  LeanVM.Guest.CoreMode.FrameFast

  The frame walk's and the pairing's checks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CoreMode.PairDefs
public import LeanVM.Guest.CheckFast
public import LeanVM.Guest.ListK
meta import LeanVM.Guest.KernelCopy

/-!
# The frame walk's and the pairing's checks, for the kernel

The frame modules decide `FK.frameOkK` and `FK.frameWinK`, and the pairing modules the pairing's pass `pairGoK`, on
their copies (`kernel_copy`, `LeanVM.Guest.KernelCopy`): the projection functions as projections, the `casesOn`s and
matchers as their recursors, the result beta-reduced. Each check's copy is equal to it (`frameOkK.kc_eq`, …). One
`kernel_copy` makes them all, so that the helpers they share are copied once.
-/

namespace LeanVM.Guest.CoreMode.FK

@[expose] public section

kernel_copy frameOkK frameWinK pairGoK within LeanVM.Guest.CoreMode
  replace Check.setF.kc_eq ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq

end

end LeanVM.Guest.CoreMode.FK
