/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.Loop3

  `main_loop3`'s placed-write analysis and check, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

set_option maxRecDepth 100000 in
/-- `main_loop3`'s bad values are in `lBadIdx`. -/
theorem lBad_sub : ∀ p ∈ lBad, p.2 = false ∧ p.1 ∈ lBadIdx.map V.n := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
