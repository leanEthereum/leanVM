/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.SpPins

  The argument positions `sp_layer` pins, by the kernel.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core

@[expose] public section

/-- `sp_layer` pins its argument `4`, the slot its first hash reads as a `KECCAK` value slot. -/
theorem spPins_eq : spPins = [4] := by decide +kernel

end

end LeanVM.Guest.B1.Sig.PlacedZero
