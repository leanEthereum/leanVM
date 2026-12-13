/-
  Zkvm.Parameters.CleanField

  Clean's field interface for `K`, over Clean's modular circuit interface.
-/

module

public import Common.FieldBits
public import Clean.Utils.FiniteField
public import Spec.Common.Field
public import Common.FieldLaws

@[expose] public section

/-!
# Clean's field interface for `K`

`instFiniteFieldK` supplies
Clean's `FiniteField K`, the interface every Clean circuit, table, and channel is generic over,
with `val x = x.toBitVec.toNat`, `fromNat = K.ofBits`, and `size = 2^64`. Clean's core
never consumes `val` or `size`; only its witness-IR
bridge does, and for a 64-bit field its `UInt64` truncation is the identity.

Clean's `FiniteField.toField` is an instance, so
`ZkvmTests/Parameters/Whir.lean` guards that instance search for `Field K` still
lands on `instFieldK`.

Clean's current source uses Lean's module system, as does this bridge. The field carrier stays
separate in `Common.FieldBits` for the Semantics layer.
-/

namespace LeanVM.Parameters

open Common.Parameters

/-- Clean's `FiniteField K`: `val` is the word's value and `fromNat` its inverse below `2^64`. -/
instance instFiniteFieldK : FiniteField K where
  val x := x.toBitVec.toNat
  fromNat := K.ofBits
  size := 2 ^ 64
  val_lt x := x.toBitVec.isLt
  val_injective := fun _ _ h ↦ K.toBitVec_injective (BitVec.eq_of_toNat_eq h)
  val_fromNat n hn := by simp [Nat.mod_eq_of_lt hn]
  val_zero := rfl
  val_one := rfl

end LeanVM.Parameters
