/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.Last

  The placed-write check of `main_loop2`'s last block, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- The check of `main_loop2`'s last block. -/
theorem x_last : ∀ p ∈ chkL noPins noPins [] (xT 30) (xNF 30) [] xLast, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
