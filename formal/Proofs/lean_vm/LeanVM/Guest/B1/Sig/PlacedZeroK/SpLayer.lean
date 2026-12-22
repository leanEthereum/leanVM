/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.SpLayer

  `sp_layer`'s placed-write analysis and check, and its callers, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs
public import LeanVM.Guest.Memory.SizeTotal

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

set_option maxRecDepth 100000 in
/-- `sp_layer`'s bad values are in `spBadIdx`. -/
theorem spBad_sub : ∀ p ∈ spBad, p.2 = false ∧ p.1 ∈ spBadIdx.map V.n := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every function but `main_loop4` calls no `sp_layer`, by the recursors (`Memory.calleeOkLR`). -/
theorem spCallers_check : (coreProgram.all fun fn ↦ fn.id == fn_idx% «main_loop4» ||
    Memory.calleeOkLR (fun g ↦ !Nat.beq g (fn_idx% «sp_layer»)) fn.body) = true := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
